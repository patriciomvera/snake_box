import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 6936741474914936373286) (lf 57349)) (node (lf 2214797329) (lf 109961364242456) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 630578720997998600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 1062963874087403600) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268778629) (lf 112161126023192) (lf 1098971775352143914) (lf 10268778629)) (node (lf 133602945163411) (lf 7896134290838605381660) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855819) (lf 1062954524816015372) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131196) (lf 6567707497755597504520) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161436819) (lf 13691125827) (lf 8707800052675719594040) (lf 14161436819)) (node (lf 67623924883483) (lf 963882482657837110) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047274567) (lf 936853737262678058) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 1062924286098604040) (lf 3440913) (lf 3440913))) (node (node (lf 6107389979) (lf 117661166649360) (lf 1098992666073071696) (lf 6107389979)) (node (lf 118210990497927) (lf 1135020369217814606) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211047) (lf 1004411581171810364) (lf 7584211047) (lf 7584211047)) (node (lf 3227975) (lf 6789149498030877360148) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3277173) (lf 8560118003799113007142) (lf 1204363)) (node (lf 1324114369164140550) (lf 963853890657894424) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 50033618214931) (lf 1004413776705437704) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955257345633878072) (lf 1098993765584724050) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11476885643) (lf 981874339434151964) (lf 9002857882564526833714) (lf 11476885643)) (node (lf 958521) (lf 109963645501486) (lf 958521) (lf 958521)) (node (lf 1567320846489067548) (lf 860290892853379092) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105567) (lf 6936741458422261956616) (lf 2105567) (lf 2105567))) (node (node (lf 1677910035) (lf 138549404860512) (lf 7674737350748855124028) (lf 1677910035)) (node (lf 35738222026781) (lf 1135017069743407162) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 1004403883919212594) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473695) (lf 666609716838957068) (lf 3473695) (lf 3473695))) (node (node (lf 51129505521677) (lf 117655261069328) (lf 51129505521677) (lf 51129505521677)) (node (lf 1044949476249747592) (lf 963883583645859918) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1990771) (lf 936857586962661446) (lf 1990771) (lf 1990771)) (node (lf 3211601) (lf 8707628896098669903892) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1220741) (lf 3383707) (lf 936839987864404006) (lf 1220741)) (node (lf 32438747488267) (lf 927827290380156956) (lf 32438747488267) (lf 32438747488267)) (node (lf 16443400341) (lf 1062924286098661384) (lf 16443400341) (lf 16443400341)) (node (lf 8389615675) (lf 127558314950748) (lf 8389615675) (lf 8389615675))) (node (node (lf 918820095354028164) (lf 1116992774085738550) (lf 1044932977064902706) (lf 918820095354028164)) (node (lf 101717107957911) (lf 13422559278) (lf 101717107957911) (lf 101717107957911)) (node (lf 827459) (lf 122605479329812) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 6936804508817045258248) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 1134990677302771728) (lf 103360267747388) (lf 14429905047)) (node (lf 532543) (lf 119860458373184) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 1044940128856637490) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 9002812825677532119052) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228684) (lf 9297861658262689251352) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 129206509461643) (lf 136353133035616) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315699) (lf 1098987168514957382) (lf 16846315699) (lf 16846315699)) (node (lf 3211609) (lf 828743701471100948) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355835527) (lf 89620398407696) (lf 9002812842170206535722) (lf 13355835527)) (node (lf 129754989936780) (lf 1134992876326354972) (lf 129754989936780) (lf 129754989936780)) (node (lf 9076798001593970114710) (lf 1004411577950584844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 5460866824533992112136) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10035389081661512728588) (lf 119857706909760) (lf 891813887195267128) (lf 10035389081661512728588)) (node (lf 4362543129) (lf 119854284357678) (lf 4362543129) (lf 4362543129)) (node (lf 1089999768121016482) (lf 1004406082137194534) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3285391) (lf 8560136001704948105224) (lf 3285391) (lf 3285391))) (node (node (lf 88520954912905) (lf 119852807602192) (lf 1098987168514900038) (lf 88520954912905)) (node (lf 1876169) (lf 138546787385408) (lf 1876169) (lf 1876169)) (node (lf 68727060930667) (lf 1004417078461595704) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391803) (lf 7674737324360576057356) (lf 3391803) (lf 3391803))) (node (node (lf 1826977) (lf 9150404799263056248856) (lf 1826977) (lf 1826977)) (node (lf 1062963875027697804) (lf 1117010363385905238) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135043461982863588) (lf 1062960569982378058) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3440993) (lf 9002920916466635718676) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 90119) (lf 3260781) (lf 7305712385186817523750) (lf 90119)) (node (lf 6509830161) (lf 981896879154085912) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434513) (lf 1004384089891045384) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528440295513) (lf 1098992666073096272) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1138699) (lf 89620399128600) (lf 7674674294856513683506) (lf 1138699)) (node (lf 1089971177395601554) (lf 963856088607408156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126021967331868826) (lf 1099000914021089292) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609204256956) (lf 7674512142180183867400) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1946329107) (lf 113260637192270) (lf 8560235107285029503032) (lf 1946329107)) (node (lf 103916399648939) (lf 1135019268498227254) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 105014769680426) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 1098953083654471688) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 136352864600080) (lf 1044950569250947154) (lf 14698127515)) (node (lf 1035945575865450695) (lf 1117010368754810966) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040943823) (lf 105015977639996) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 7674593213570546450452) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 3424633) (lf 7748479278952925855782) (lf 1089541)) (node (lf 1515687) (lf 981868289167409176) (lf 1515687) (lf 1515687)) (node (lf 12470512451469747699730) (lf 945830694914506760) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956283625) (lf 14966030424) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1155085) (lf 1134996726765027356) (lf 8560199075189475590194) (lf 1155085)) (node (lf 11363716799950966112276) (lf 13690732590) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 778327) (lf 1004411578487455764) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 9002776794681489833992) (lf 2056415) (lf 2056415))) (node (node (lf 3691175955) (lf 702645106632753168) (lf 7674755365147364638780) (lf 3691175955)) (node (lf 68723570860061) (lf 1117004870257147962) (lf 68723570860061) (lf 68723570860061)) (node (lf 1621357445551800420) (lf 891810589130145842) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195173) (lf 6567788564747913576460) (lf 3195173) (lf 3195173))) (node (node (lf 51131384569869) (lf 7516979216) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519692063694914) (lf 1117005970976735310) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986896979) (lf 108864469663814) (lf 7986896979) (lf 7986896979)) (node (lf 3342673) (lf 7305712375291212873748) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 9002947947960004640806) (lf 2617319431)) (node (lf 12550758539) (lf 918834390011133980) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587207) (lf 860268902083624972) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 134153237332060) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 927843788759089210) (lf 9003074055346641010738) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 113263388508206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 1044916484390510612) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 7748461248061741924360) (lf 8657969249) (lf 8657969249))) (node (node (lf 48929945346057) (lf 109961631989776) (lf 1044938474623041596) (lf 48929945346057)) (node (lf 1564859) (lf 138552156323904) (lf 1564859) (lf 1564859)) (node (lf 8255266859) (lf 1062972119552196658) (lf 8255266859) (lf 8255266859)) (node (lf 3457327) (lf 7674674273965792755724) (lf 3457327) (lf 3457327))) (node (node (lf 270359) (lf 112160386957336) (lf 270359) (lf 270359)) (node (lf 1053955576194228362) (lf 1135043459230433400) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 68727597867109) (lf 1004417079669555274) (lf 68727597867109) (lf 68727597867109)) (node (lf 3359067) (lf 7305757411287486660628) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 10939269136) (lf 8707691958588081111082) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 981894680399265820) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526963769369) (lf 936825694683004940) (lf 66526963769369) (lf 66526963769369)) (node (lf 68726792364093) (lf 6936606350433440595976) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 138549404860480) (lf 9002902921859335503928) (lf 3422724115)) (node (lf 11511308769138242404376) (lf 136347495825454) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 860261) (lf 1004418176765280294) (lf 860261) (lf 860261)) (node (lf 3178761) (lf 909801897425715208) (lf 3178761) (lf 3178761))) (node (node (lf 6789122479188201341064) (lf 1116992771199516688) (lf 1044946171204403274) (lf 6789122479188201341064)) (node (lf 125358017413252) (lf 113263389507662) (lf 125358017413252) (lf 125358017413252)) (node (lf 1639371844329750628) (lf 122607895248952) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522875) (lf 8560226075896518934540) (lf 3522875) (lf 3522875))) (node (node (lf 1826971) (lf 112160387104792) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929432590) (lf 119854284406874) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 945870283775557712) (lf 8121147447) (lf 8121147447)) (node (lf 3539297) (lf 9002947938064399990804) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 9518817189505810874372) (lf 3375473) (lf 8560090982201348735014) (lf 9518817189505810874372)) (node (lf 1368227) (lf 1135019266484961304) (lf 1368227) (lf 1368227)) (node (lf 114912858317001) (lf 1004400582565707784) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528305946681) (lf 115455097012306) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5033287691) (lf 819744752848519196) (lf 8707691962986127622194) (lf 5033287691)) (node (lf 3825623061) (lf 85769423945756) (lf 3825623061) (lf 3825623061)) (node (lf 53332555816989) (lf 765693306889125908) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 8559955857719852957704) (lf 1007727) (lf 1007727))) (node (node (lf 10268876947) (lf 1117010366271782998) (lf 1062950674377670712) (lf 10268876947)) (node (lf 138001260109995) (lf 1135007169977778230) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 1044957720505810986) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 6567707499954620760076) (lf 3490073) (lf 3490073))) (node (node (lf 14698111115) (lf 119860458373136) (lf 1062977062656868440) (lf 14698111115)) (node (lf 1035945575865442438) (lf 1117012567778066522) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129856946257) (lf 1044940129527726140) (lf 62129856946257) (lf 62129856946257)) (node (lf 3293515) (lf 8560036929110215540756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 8707709970787567370278) (lf 1409392645)) (node (lf 15637880999) (lf 1134990677303361560) (lf 15637880999) (lf 15637880999)) (node (lf 16309215443) (lf 122604674023432) (lf 16309215443) (lf 16309215443)) (node (lf 9445854497302812360888) (lf 129755190755416) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1206980094371930122) (lf 837769597188259894) (lf 936846585202606130) (lf 1206980094371930122)) (node (lf 30239992635415) (lf 6442975278) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 936853735786283028) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 7453286321284087955464) (lf 2023615) (lf 2023615))) (node (node (lf 10268893331) (lf 109961363521552) (lf 7748569363040101335100) (lf 10268893331)) (node (lf 8389107741) (lf 117661166649408) (lf 8389107741) (lf 8389107741)) (node (lf 136904835915977) (lf 936853737799548978) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 747674509863337996) (lf 3326245) (lf 3326245))) (node (node (lf 86322065875085) (lf 702645107840745496) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 117661435297878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 122608834805830) (lf 7718199347) (lf 7718199347)) (node (lf 3277139) (lf 8707664924895688933396) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617434119) (lf 100066497421366) (lf 1098969576328888358) (lf 2617434119)) (node (lf 1400973) (lf 918836589034422300) (lf 1400973) (lf 1400973)) (node (lf 103367511432038939215151126) (lf 860280996711710732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 1062977062656868447) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 102265521045562) (lf 7748479288848530505784) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 13691125806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1062972117538930708) (lf 1990885) (lf 1990885)) (node (lf 17249042680) (lf 8707691939896383438856) (lf 17249042680) (lf 17249042680))) (node (node (lf 31338296188937) (lf 85768349646864) (lf 9003056046445689634876) (lf 31338296188937)) (node (lf 96718788228421268288241696) (lf 981902372551442496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 1099000916571226162) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 8560117989505461846028) (lf 3424565) (lf 3424565))) (node (node (lf 778267) (lf 83570400280600) (lf 778267) (lf 778267)) (node (lf 130306155323595) (lf 9298122896727891165262) (lf 130306155323595) (lf 130306155323595)) (node (lf 13724936103172250681444) (lf 111057050468426) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3178845) (lf 846758099712180244) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9739988966106397196292) (lf 117658683621392) (lf 846770194608521258) (lf 9739988966106397196292)) (node (lf 3691405331) (lf 1135017067730141212) (lf 3691405331) (lf 3691405331)) (node (lf 1549304248956297240) (lf 76972190007308) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 114852675792889672121417788) (lf 7748263089678137262088) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 13423108208) (lf 909828285973217336) (lf 10134659219)) (node (lf 16711622809) (lf 100062001102902) (lf 16711622809) (lf 16711622809)) (node (lf 15906709733) (lf 1062940778773078054) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 936823495189987336) (lf 3293449) (lf 3293449))) (node (node (lf 828750302635278472) (lf 13690732560) (lf 945870277131780176) (lf 828750302635278472)) (node (lf 12027664488512300269574) (lf 13691846768) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639757) (lf 1044936275599810616) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408193) (lf 1098955282677694476) (lf 3408193) (lf 3408193))) (node (node (lf 1564815) (lf 83570400428056) (lf 1564815) (lf 1564815)) (node (lf 131405666967751) (lf 9298276025712291807322) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 114355585351760) (lf 7986667575) (lf 7986667575)) (node (lf 3260771) (lf 1062930883168370708) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 7453313359374526644262) (lf 1335429)) (node (lf 1368103) (lf 927825093638864920) (lf 1368103) (lf 1368103)) (node (lf 14027440328) (lf 891817738707189768) (lf 14027440328) (lf 14027440328)) (node (lf 113643749955258445950943288) (lf 1044957723190165586) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403029131) (lf 112161126055964) (lf 846774592386596914) (lf 10403029131)) (node (lf 958515) (lf 100062001020974) (lf 958515) (lf 958515)) (node (lf 1567305453124927516) (lf 1004400583371014164) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 115457138689183988937637950) (lf 6789149491433807593480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268876933) (lf 1117012565295038554) (lf 1098979471933538360) (lf 10268876933)) (node (lf 9224227824150619963546) (lf 102261024358458) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781927) (lf 1098983323848310826) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 7453151215494289850380) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 138552156323856) (lf 1099008059235991644) (lf 15944730714125)) (node (lf 128107132035271) (lf 138551887888480) (lf 128107132035271) (lf 128107132035271)) (node (lf 13577312605488510992464) (lf 1098981670956818492) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3457359) (lf 6936741465019331723284) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 909818390100131878) (lf 10000343173)) (node (lf 1908873) (lf 819740897712652316) (lf 1908873) (lf 1908873)) (node (lf 16309182611) (lf 1044940126038065160) (lf 16309182611) (lf 16309182611)) (node (lf 1153058410180968632) (lf 134148203995224) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 112710479093899) (lf 963870386754863158) (lf 9002956961756329164850) (lf 112710479093899)) (node (lf 93696104730989123407855654) (lf 13691846702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106390194929471084095471648) (lf 945837291984273428) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 801715506637062152) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 981868287690473488) (lf 8707800054874742849596) (lf 12282159251)) (node (lf 139100906021021) (lf 136352864600128) (lf 139100906021021) (lf 139100906021021)) (node (lf 16712016101) (lf 105015306551346) (lf 16712016101) (lf 16712016101)) (node (lf 3309863) (lf 7674647252368028483596) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 7895909108658213191704) (lf 103914386137229) (lf 103914386137229)) (node (lf 129207314784459) (lf 119860458553434) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662547) (lf 1062958376529264710) (lf 16443662547) (lf 16443662547)) (node (lf 3424599) (lf 7453313349478921994260) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 119857706909763) (lf 6936777505910978658346) (lf 10134560903)) (node (lf 1548429) (lf 112160655540252) (lf 1548429) (lf 1548429)) (node (lf 1108007568553951430) (lf 1004403881369075724) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 1099005867393450088) (lf 16846250171) (lf 16846250171))) (node (node (lf 9346855575561) (lf 13691543616) (lf 8707709980683172020280) (lf 9346855575561)) (node (lf 8120639543) (lf 117654187327534) (lf 8120639543) (lf 8120639543)) (node (lf 1892515) (lf 1004396186532397094) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 7674692286165279014920) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210772) (lf 13422149648) (lf 9002947965552190685254) (lf 84628054252200188107210772)) (node (lf 614467) (lf 119853210615872) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 1004411580903374904) (lf 16846250155) (lf 16846250155)) (node (lf 3506487) (lf 846753701665669132) (lf 3506487) (lf 3506487))) (node (node (lf 1319067) (lf 900819991233216536) (lf 1319067) (lf 1319067)) (node (lf 130305886871693) (lf 981902372954128470) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028069) (lf 1044946177043005514) (lf 139104933028069) (lf 139104933028069)) (node (lf 3342685) (lf 9002857866071852417044) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1188963496839159812) (lf 136350381572112) (lf 8560226092389193351210) (lf 1188963496839159812)) (node (lf 63225878470707) (lf 112160655802396) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033349713947) (lf 122604942491660) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224719085) (lf 8707493781512778776584) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013723795) (lf 117661435715670) (lf 7748569360841078079544) (lf 12013723795)) (node (lf 67624059232299) (lf 109963377377334) (lf 67624059232299) (lf 67624059232299)) (node (lf 1941733) (lf 1099000915765919782) (lf 1941733) (lf 1941733)) (node (lf 3244301) (lf 9002947931467330224136) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 7516717072) (lf 1062963868517204048) (lf 3959660571)) (node (lf 118211393167559) (lf 981897981886939214) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484325) (lf 1062972119954849848) (lf 16980484325) (lf 16980484325)) (node (lf 3522881) (lf 9003056020057410568204) (lf 3522881) (lf 3522881))) (node (node (lf 2214830105) (lf 927851484602286104) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125297862) (lf 114362027860048) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 122609505894480) (lf 16712130743) (lf 16712130743)) (node (lf 3211625) (lf 1098959680724238356) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 9002776811174164250662) (lf 90117)) (node (lf 4362346521) (lf 1117002668952191000) (lf 4362346521) (lf 4362346521)) (node (lf 1712209) (lf 1004379691844468744) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 1062963868517261392) (lf 16577650871) (lf 16577650871))) (node (node (lf 13490004101) (lf 112160387129368) (lf 9003056036550084984874) (lf 13490004101)) (node (lf 133603213598867) (lf 8043708243428550230044) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 1062926485121916940) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 6789068426640514777096) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7748434236364146507923) (lf 136353133387896) (lf 9002947957855609290808) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 981896881167351862) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047274535) (lf 936842187357421610) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 1098953083654438920) (lf 3457297) (lf 3457297))) (node (node (lf 10537361555) (lf 119860189937680) (lf 8707908152260916215888) (lf 10537361555)) (node (lf 127008023109831) (lf 981902379933450326) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 936853738470637628) (lf 7584211023) (lf 7584211023)) (node (lf 3260743) (lf 6936723450620822208532) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 3342709) (lf 8707691956389057855526) (lf 1335435)) (node (lf 12282290311) (lf 9150548914451132366872) (lf 12282290311) (lf 12282290311)) (node (lf 63227757748243) (lf 936853734980976648) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905775554793) (lf 1099000918718709842) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624369291) (lf 89620667432988) (lf 7674737345251296985138) (lf 13624369291)) (node (lf 499733) (lf 112162668757038) (lf 499733) (lf 499733)) (node (lf 1826911) (lf 1004406080929234964) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 7674611221371986198536) (lf 2105535) (lf 2105535))) (node (node (lf 1677910023) (lf 136350381572208) (lf 891816086218522684) (lf 1677910023)) (node (lf 68723839311931) (lf 963882482926272570) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 860290894866645042) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 8559955859918876213260) (lf 3490079) (lf 3490079))) (node (node (lf 33537050976269) (lf 1117010363385823248) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 981897982155374670) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 936857580520210502) (lf 8255348851) (lf 8255348851)) (node (lf 3244369) (lf 9002776801278559600660) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 3408255) (lf 936839988132839462) (lf 1105927)) (node (lf 58827831894059) (lf 963856087935991836) (lf 58827831894059) (lf 58827831894059)) (node (lf 2007189) (lf 1098983321566609416) (lf 2007189) (lf 2007189)) (node (lf 8255332443) (lf 129755190755420) (lf 8255332443) (lf 8255332443))) (node (node (lf 1171471) (lf 1135007172595253302) (lf 1098976173398655026) (lf 1171471)) (node (lf 135802102669491) (lf 13422690350) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 81370236551188) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 7305739390291907379208) (lf 8658034801) (lf 8658034801))) (node (node (lf 7896026202252887867526) (lf 85764994203664) (lf 1044938474623008828) (lf 7896026202252887867526)) (node (lf 516155) (lf 13690994752) (lf 516155) (lf 516155)) (node (lf 8255283307) (lf 1044957721042681906) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 6936804511016068513804) (lf 3309867) (lf 3309867))) (node (node (lf 846763051944411276) (lf 819738698689396760) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 129207314768011) (lf 138552156323936) (lf 129207314768011) (lf 129207314768011)) (node (lf 16309182643) (lf 1099000917913403462) (lf 16309182643) (lf 16309182643)) (node (lf 3227993) (lf 8560117993903508357140) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11208417415) (lf 89620666875920) (lf 6936804527508742930474) (lf 11208417415)) (node (lf 25841409253391) (lf 112163609083932) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526963769431) (lf 909832137485139980) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366109) (lf 6124949611188743929864) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035389081661512728584) (lf 10939531328) (lf 891813887463702584) (lf 10035389081661512728584)) (node (lf 8120705081) (lf 1117012562409111598) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 1004411579695415334) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8707709954294892953608) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349909) (lf 7516569616) (lf 1098987168514932806) (lf 101715631349909)) (node (lf 1646725) (lf 136347495825472) (lf 1646725) (lf 1646725)) (node (lf 68727060930661) (lf 1004418177973239864) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440955) (lf 891789697939456012) (lf 3440955) (lf 3440955))) (node (node (lf 1269911) (lf 918836588765986840) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 1135024762163822678) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 1098989372571549770) (lf 2023543) (lf 2023543)) (node (lf 3473761) (lf 936830092259754004) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155655) (lf 3309933) (lf 7453286337776762372134) (lf 155655)) (node (lf 6510092321) (lf 112160387366936) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192721) (lf 1004393985495842824) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926621122665) (lf 1099000918584492112) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1812045835) (lf 1116982327987077144) (lf 828760193877082162) (lf 1812045835)) (node (lf 1089973376418857106) (lf 963856089681149980) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1126021967331803290) (lf 860278798225293332) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056887) (lf 7748299118475156291592) (lf 1056887) (lf 1056887))) (node (node (lf 1946361877) (lf 113260637323342) (lf 8707809059874974351416) (lf 1946361877)) (node (lf 103916399648923) (lf 963870382258569270) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040927463) (lf 122606955757610) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 9003056017858387312648) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 138551887888400) (lf 9003074072938827055186) (lf 12550627475)) (node (lf 963883583378350214) (lf 1135024767264325718) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040911055) (lf 122608163684412) (lf 16040911055) (lf 16040911055)) (node (lf 3195211) (lf 7748380189865518874644) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 3449251) (lf 846767995316830246) (lf 872488965)) (node (lf 1368201) (lf 9298140881439586730008) (lf 1368201) (lf 1368201)) (node (lf 12470512453668770955282) (lf 1004418174752014344) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283577) (lf 127556167467096) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944059559947) (lf 4496818222) (lf 9002920932959310135346) (lf 15944059559947)) (node (lf 1499191) (lf 113254932676654) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 909832138022010900) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 6789203534629336137736) (lf 2056383) (lf 2056383))) (node (node (lf 3691175943) (lf 83565970915344) (lf 909830484728037436) (lf 3691175943)) (node (lf 4362575901) (lf 1135019268766662714) (lf 4362575901) (lf 4362575901)) (node (lf 1621361843598311524) (lf 1004411580500721714) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227941) (lf 6789149493632830849036) (lf 3227941) (lf 3227941))) (node (node (lf 85835946946058649289785356) (lf 136347495694352) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175256455500754599946) (lf 1135020369486250062) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896947) (lf 108858027212870) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 7674647256766074994708) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 1044926379995103270) (lf 4764803079)) (node (lf 15772115115) (lf 819740900531290140) (lf 15772115115) (lf 15772115115)) (node (lf 65426915254343) (lf 666609717040283660) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599027) (lf 134148203995228) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 963872585778118714) (lf 7305757431078695960632) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 117661435084846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13060808272824844976194) (lf 1044957719029415956) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8657969217) (lf 828737104132898824) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 112160655245328) (lf 1062952873400959036) (lf 31337759285257)) (node (lf 1564855) (lf 963883575726948416) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 1098976173398417458) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 7748461250260765179916) (lf 3506479) (lf 3506479))) (node (node (lf 270351) (lf 927825091356901400) (lf 270351) (lf 270351)) (node (lf 1053962173263995018) (lf 8043744299713359953998) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8389599349) (lf 945866978798223434) (lf 8389599349) (lf 8389599349)) (node (lf 3391835) (lf 7453331363877431509012) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 13423108112) (lf 9002839863767970807850) (lf 1122313)) (node (lf 11142328850567594819598) (lf 109961632546844) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956297302) (lf 945832893937762316) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 114852675792889672658419804) (lf 7305541231908302716936) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570207763) (lf 113263120769102) (lf 7674755362948341383224) (lf 5570207763)) (node (lf 12416639129) (lf 837769590544482358) (lf 12416639129) (lf 12416639129)) (node (lf 7852630117) (lf 122606687289382) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 8560199052099731406856) (lf 3211529) (lf 3211529))) (node (node (lf 720660063086346376) (lf 102258876825616) (lf 8707908148962381332554) (lf 720660063086346376)) (node (lf 1630279) (lf 117661436018774) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868458) (lf 101161244287032) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277117) (lf 9002947933666353479692) (lf 3277117) (lf 3277117))) (node (node (lf 1237135) (lf 963853888912883736) (lf 1237135) (lf 1237135)) (node (lf 114912858300615) (lf 1117012562409160794) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896983) (lf 945870277333106768) (lf 7986896983) (lf 7986896983)) (node (lf 3162467) (lf 8560235087493820203028) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 8707664934791293583398) (lf 1106053)) (node (lf 1400995) (lf 7896134288639582126104) (lf 1400995) (lf 1400995)) (node (lf 114912791199944) (lf 860288693024784392) (lf 114912791199944) (lf 114912791199944)) (node (lf 70926621024345) (lf 122609640112210) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 2885902347) (lf 837759151358033948) (lf 9002839868166017318962) (lf 2885902347)) (node (lf 7852204083) (lf 1134992876326617116) (lf 7852204083) (lf 7852204083)) (node (lf 68725718605853) (lf 1004396185324437524) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 8707529810309797806088) (lf 974959) (lf 974959))) (node (node (lf 10537312403) (lf 1135024764781297750) (lf 1098979471933505592) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 1116992771199991862) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911047) (lf 1062954526829281322) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 6789068428839538032652) (lf 3391773) (lf 3391773))) (node (node (lf 14698373275) (lf 13690994704) (lf 1099005860212703320) (lf 14698373275)) (node (lf 14027399367) (lf 1135026966287581274) (lf 14027399367) (lf 14027399367)) (node (lf 70926084186217) (lf 1044938474623066172) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342667) (lf 8707610881700160389140) (lf 3342667) (lf 3342667)))) (node (node (node (lf 106501) (lf 3219847) (lf 9002857875967457067046) (lf 106501)) (node (lf 15637733513) (lf 1116976278525575192) (lf 15637733513) (lf 15637733513)) (node (lf 14430134419) (lf 105012488011784) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284664) (lf 129749620613208) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1206980094170578948) (lf 100066497396790) (lf 8560226096787239862322) (lf 1206980094170578948)) (node (lf 65424633258023) (lf 7516717102) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555800657) (lf 936830092729516052) (lf 53332555800657) (lf 53332555800657)) (node (lf 1958111) (lf 7674647250169005228040) (lf 1958111) (lf 1958111))) (node (node (lf 10268893319) (lf 112160386777104) (lf 936852082492309564) (lf 10268893319)) (node (lf 11658900736126696767516) (lf 119860189937728) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16712016103) (lf 936846585403932722) (lf 16712016103) (lf 16712016103)) (node (lf 3162407) (lf 9002758782482003574796) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 702645109048705048) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410416455883) (lf 1117010369023246422) (lf 120410416455883) (lf 120410416455883)) (node (lf 111830139851395719213236274) (lf 1044943978019749958) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3293523) (lf 9002812830075578630164) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4764917767) (lf 10939293760) (lf 9003056034351061729318) (lf 4764917767)) (node (lf 1941675) (lf 837755299040804892) (lf 1941675) (lf 1941675)) (node (lf 103367511432038939215052822) (lf 765688908842614796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 1062977070374420584) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706443) (lf 1116994973108994106) (lf 846777890921480248) (lf 13892706443)) (node (lf 1515577) (lf 136353133035566) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 1098983322371915796) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 9002839845076273135624) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233353) (lf 85769423388688) (lf 9003074060844199149628) (lf 48930482233353)) (node (lf 11806492703664705601568) (lf 117654187327552) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 860290895269298232) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 8707691942095406694412) (lf 3359031) (lf 3359031))) (node (node (lf 188431) (lf 1116976278525034520) (lf 188431) (lf 188431)) (node (lf 114912724082829) (lf 981897974907617358) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028083) (lf 122609103208522) (lf 139104933028083) (lf 139104933028083)) (node (lf 3244381) (lf 846758099980615700) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1188959098322862084) (lf 119857706909712) (lf 8560136020396645777450) (lf 1188959098322862084)) (node (lf 7717969971) (lf 927853683893977116) (lf 7717969971) (lf 7717969971)) (node (lf 51133398278219) (lf 122604942458892) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 630578720528236552) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10403094675) (lf 136352864952440) (lf 8560199078488010473528) (lf 10403094675)) (node (lf 136351858475160) (lf 100063074844726) (lf 136351858475160) (lf 136351858475160)) (node (lf 16443580645) (lf 1062972118746890278) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 936823495458422792) (lf 3326217) (lf 3326217))) (node (node (lf 828750302635262088) (lf 113254932676624) (lf 9002956978249003581520) (lf 828750302635262088)) (node (lf 12027736546106338197510) (lf 136353133691000) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484331) (lf 1044957721445335096) (lf 16980484331) (lf 16980484331)) (node (lf 3440961) (lf 1044912086343974924) (lf 3440961) (lf 3440961))) (node (node (lf 1826959) (lf 1116976278525181976) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 136347495825504) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130803) (lf 122609505861712) (lf 16712130803) (lf 16712130803)) (node (lf 3309923) (lf 1098959680724205588) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 7674674288259443916838) (lf 1138823)) (node (lf 30239724199943) (lf 9298086838244058185752) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027423944) (lf 891787499385962504) (lf 14027423944) (lf 14027423944)) (node (lf 113643749955258445950812216) (lf 1062964968028889170) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624254603) (lf 112160655564828) (lf 846774592655032370) (lf 13624254603)) (node (lf 7852154901) (lf 1116992771199516718) (lf 7852154901) (lf 7852154901)) (node (lf 12839492374438441861148) (lf 860288693830090772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 6936723444023752441864) (lf 2105595) (lf 2105595))) (node (node (lf 10537312389) (lf 1135026963804553306) (lf 8707908139066776682552) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 1135009369000771642) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 1098971775352168490) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 7674512144379207122956) (lf 3359007) (lf 3359007))) (node (node (lf 51129237069837) (lf 963883575726948368) (lf 9003074085033454960744) (lf 51129237069837)) (node (lf 15638077641) (lf 136352864600176) (lf 15638077641) (lf 15638077641)) (node (lf 13577380161132323242064) (lf 1099000917242314812) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3490127) (lf 765693306419363860) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122437) (lf 3441021) (lf 8560199068592405823526) (lf 1122437)) (node (lf 15637880969) (lf 85766202310684) (lf 15637880969) (lf 15637880969)) (node (lf 1089990970954113170) (lf 1044909887320743944) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2056315) (lf 134155384815704) (lf 2056315) (lf 2056315))) (node (node (lf 10537246853) (lf 981884785264377910) (lf 1044932977064869938) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 113263120072750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471083827036192) (lf 1004418175557320724) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067577) (lf 8560090965708674318344) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 83569326358544) (lf 9002947960054632546364) (lf 14429642899)) (node (lf 16980091037) (lf 138551887888448) (lf 16980091037) (lf 16980091037)) (node (lf 15638241481) (lf 122607492595762) (lf 15638241481) (lf 15638241481)) (node (lf 3326247) (lf 801717705391882252) (lf 3326247) (lf 3326247))) (node (node (lf 6936696433977169445004) (lf 8043483061248158040088) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410282221707) (lf 1117012568046501978) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662515) (lf 1062958370959122502) (lf 16443662515) (lf 16443662515)) (node (lf 3490135) (lf 7674674278363839266836) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 10939531331) (lf 801734198066298922) (lf 11208302727)) (node (lf 1941693) (lf 963856087936139292) (lf 1941693) (lf 1941693)) (node (lf 999917328870719638) (lf 846753702135431180) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 1099008064269221996) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143082815497) (lf 13690757184) (lf 9002857885863061717048) (lf 18143082815497)) (node (lf 35737953558553) (lf 117655261069358) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990891) (lf 860285396503117862) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 7748479262460251439112) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252200188107210760) (lf 13690585104) (lf 945864779573641286) (lf 84628054252200188107210760)) (node (lf 680003) (lf 1135026961187029056) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 1004413779926663224) (lf 15772246187) (lf 15772246187)) (node (lf 3522871) (lf 846753701934104588) (lf 3522871) (lf 3522871))) (node (node (lf 1319063) (lf 918834389742698520) (lf 1319063) (lf 1319063)) (node (lf 15906513101) (lf 981902374027870294) (lf 15906513101) (lf 15906513101)) (node (lf 16980582645) (lf 1044946171204460618) (lf 16980582645) (lf 16980582645)) (node (lf 3318163) (lf 8560181044298291658772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778631) (lf 138549404860432) (lf 9002947950159027896362) (lf 10268778631)) (node (lf 63225878437907) (lf 112160655933468) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961290) (lf 1044940126306500620) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719037) (lf 9002641686692668473352) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161207443) (lf 119860458971226) (lf 936849883469054008) (lf 14161207443)) (node (lf 32439015923739) (lf 109963377508406) (lf 32439015923739) (lf 32439015923739)) (node (lf 2007269) (lf 860285396771553322) (lf 2007269) (lf 2007269)) (node (lf 3293453) (lf 945830694713180168) (lf 3293453) (lf 3293453))) (node (node (lf 6107144219) (lf 136347495432208) (lf 1098992666073038928) (lf 6107144219)) (node (lf 127007486189767) (lf 113263120220238) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676941) (lf 1098983324787834936) (lf 15906676941) (lf 15906676941)) (node (lf 3547567) (lf 9003074034455920082956) (lf 3547567) (lf 3547567))) (node (node (lf 2214830097) (lf 963880281621315608) (lf 2214830097) (lf 2214830097)) (node (lf 8191291231262545068174) (lf 122609640030271) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880279) (lf 1044949475577888848) (lf 16577880279) (lf 16577880279)) (node (lf 3228009) (lf 8707908119275567382548) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 6789203551122010554406) (lf 155653)) (node (lf 6509830169) (lf 1135017067461705752) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192783) (lf 860268901815189512) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150697582724241866934) (lf 1062972121565462608) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13490135177) (lf 963859940656201752) (lf 6936804531906789441586) (lf 13490135177)) (node (lf 837769598262853778) (lf 927827291588378652) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126021967331868874) (lf 1098983321835044876) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606910140) (lf 6936642379230459625480) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1220629) (lf 138552156643452) (lf 945857082723811384) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 112162400632886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986798663) (lf 1004417077522071594) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 1044909887320719368) (lf 3490065) (lf 3490065))) (node (node (lf 10537361547) (lf 13422559248) (lf 9003056057440805912656) (lf 10537361547)) (node (lf 118211393151111) (lf 117661166731350) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 936852082962071612) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 7305658332095684329492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 3252619) (lf 9002839861568947552294) (lf 1335443)) (node (lf 15503646887) (lf 9298122867041077215256) (lf 15503646887) (lf 15503646887)) (node (lf 12470512453668972421186) (lf 936823495659749384) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775554745) (lf 12818546776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624500363) (lf 89620667564060) (lf 891810588928819250) (lf 13624500363)) (node (lf 958525) (lf 102261024309294) (lf 958525) (lf 958525)) (node (lf 794719) (lf 891817739512496148) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 8560054936911655288840) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 138549404860528) (lf 891816086486958140) (lf 3691192343)) (node (lf 4094124061) (lf 981896881435787322) (lf 4094124061) (lf 4094124061)) (node (lf 13282196226605860044900) (lf 846774592856358962) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 8707529812508821061644) (lf 3522847) (lf 3522847))) (node (node (lf 51129237020685) (lf 119853210615824) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 113263388655694) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 945864779774967878) (lf 7852679251) (lf 7852679251)) (node (lf 3260753) (lf 6789203541226405904404) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 8560226090190170095654) (lf 1006706695)) (node (lf 1342130966160039946) (lf 981870486713909276) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16376283284) (lf 1098953083654496264) (lf 16376283284) (lf 16376283284)) (node (lf 8255332411) (lf 129749620613212) (lf 8255332411) (lf 8255332411))) (node (node (lf 1140973579) (lf 102265520652346) (lf 8707908135768241799218) (lf 1140973579)) (node (lf 100617327796375) (lf 136352864600110) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 122605479362580) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 7453313342881852227592) (lf 8658034785) (lf 8658034785))) (node (node (lf 1253401) (lf 837755296490422288) (lf 1062952873400926268) (lf 1253401)) (node (lf 516151) (lf 13691125824) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 1062954527366152242) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 7305739392490930634764) (lf 3326251) (lf 3326251))) (node (node (lf 846764701413179532) (lf 83567179055128) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1053962173398221003) (lf 136353133035632) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9224480056519836713138) (lf 936859785985917002) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277145) (lf 8707691946493453205524) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355901063) (lf 100066497314832) (lf 828755795830571050) (lf 13355901063)) (node (lf 61026049810471) (lf 927851484870721564) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287348761) (lf 909804096918732812) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366077) (lf 6567671468958578475016) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 10939662400) (lf 8560181064089500958776) (lf 1204243)) (node (lf 8120639513) (lf 136347495694382) (lf 8120639513) (lf 8120639513)) (node (lf 7315726437) (lf 1004413778718703654) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 9002857859474782650376) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 136347495284752) (lf 9003074066341757288518) (lf 101715094446217)) (node (lf 1876173) (lf 138546787516480) (lf 1876173) (lf 1876173)) (node (lf 13429788193594314408036) (lf 101160975851576) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473723) (lf 936825694213242892) (lf 3473723) (lf 3473723))) (node (node (lf 1269903) (lf 837753100017549336) (lf 1269903) (lf 1269903)) (node (lf 44535523139655) (lf 1117010363386036310) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147507) (lf 1098989367538212938) (lf 8121147507) (lf 8121147507)) (node (lf 3490145) (lf 936830092528189460) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548871) (lf 3342701) (lf 7674647266661679644710) (lf 548871)) (node (lf 10805813401) (lf 112160387498008) (lf 10805813401) (lf 10805813401)) (node (lf 1513271053890756686) (lf 860280996443275272) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 66528306077785) (lf 115455096979538) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2885787659) (lf 1134996726496591896) (lf 828760194145517618) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 981870487116922908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 747678908379611156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 666607517547266056) (lf 1056879) (lf 1056879))) (node (node (lf 10182728842672787832836) (lf 117658683703382) (lf 101161244491832) (lf 10182728842672787832836)) (node (lf 138001394393267) (lf 981884780768084022) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577798375) (lf 1044940128319766570) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 9003074032256896827400) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 113263388508176) (lf 127550328897624) (lf 14698111123)) (node (lf 1035941177416278150) (lf 119860189986906) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407344877774) (lf 105015977672764) (lf 131407344877774) (lf 131407344877774)) (node (lf 3244363) (lf 747678907909849108) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 846767995585265702) (lf 1409359877)) (node (lf 1908903) (lf 83570400690200) (lf 1908903) (lf 1908903)) (node (lf 102158438020456222074355730) (lf 105012487979016) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303956185273) (lf 127550328922200) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944059559941) (lf 13423108142) (lf 7748569357542543196210) (lf 15944059559941)) (node (lf 31339772796967) (lf 117653516058670) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 6936777487219280986120) (lf 2023663) (lf 2023663))) (node (node (lf 5838659591) (lf 819738698689216528) (lf 909830484996472892) (lf 5838659591)) (node (lf 8389140541) (lf 102262098362426) (lf 8389140541) (lf 8389140541)) (node (lf 1621361844068098150) (lf 909832140035276850) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3260709) (lf 6936723446222775697420) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663781805736280084) (lf 138546787385360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328513094792527882) (lf 981902380201885782) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332435) (lf 122608834773062) (lf 8255332435) (lf 8255332435)) (node (lf 3195219) (lf 801722103438393364) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2617368583) (lf 10939293712) (lf 1062940778773020710) (lf 2617368583)) (node (lf 1053944578863022218) (lf 837755296893321244) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106488855) (lf 1004384090159480844) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599019) (lf 134155384815708) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154239499) (lf 981886984287633466) (lf 7453331383668640809016) (lf 3154239499)) (node (lf 9076653869361651925142) (lf 119860458373166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 1062954525352886292) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 828737104401334280) (lf 8657838145) (lf 8657838145))) (node (node (lf 48929945329673) (lf 927827290380009488) (lf 1098981670956793916) (lf 48929945329673)) (node (lf 11806208975238779568160) (lf 113256140750912) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 1098983324385181746) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 828739303156154380) (lf 3522863) (lf 3522863))) (node (node (lf 221207) (lf 963853888912736280) (lf 221207) (lf 221207)) (node (lf 1053962173398212746) (lf 963883576398102606) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121131109) (lf 1004418179181199434) (lf 8121131109) (lf 8121131109)) (node (lf 3490139) (lf 7674692292762348781588) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13745036271623) (lf 13691543568) (lf 7305757423382114566186) (lf 13745036271623)) (node (lf 1466419) (lf 109961632677916) (lf 1466419) (lf 1466419)) (node (lf 1549291054346977304) (lf 1004418175020449804) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 114852675792889672658419772) (lf 7453115184498247565320) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570256915) (lf 119860190535770) (lf 7748542339243313807416) (lf 5570256915)) (node (lf 16711622839) (lf 109963377115190) (lf 16711622839) (lf 16711622839)) (node (lf 893029) (lf 122606687322150) (lf 893029) (lf 893029)) (node (lf 3227913) (lf 9002920909869565952008) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278484) (lf 112162668757008) (lf 9003056054142271029322) (lf 828750302635278484)) (node (lf 47834057990151) (lf 119860459274330) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441399517284) (lf 122607895281720) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3350935) (lf 76971988680716) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 981868287690801176) (lf 1564823) (lf 1564823)) (node (lf 131405666967755) (lf 1135026961187078234) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896951) (lf 1004418179583852624) (lf 7986896951) (lf 7986896951)) (node (lf 3195235) (lf 81370035191828) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 9002812839971183280166) (lf 1138821)) (node (lf 1466531) (lf 8043708241229526974488) (lf 1466531) (lf 1466531)) (node (lf 114912791199944) (lf 1004403881100640264) (lf 114912791199944) (lf 114912791199944)) (node (lf 70926621024313) (lf 1044950575089516626) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5033517067) (lf 89620667170844) (lf 7305757427780161077298) (lf 5033517067)) (node (lf 499763) (lf 1134992876326748188) (lf 499763) (lf 499763)) (node (lf 68725987057693) (lf 860285395295158292) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 9002677715489687502856) (lf 974943) (lf 974943))) (node (node (lf 86321931657349) (lf 119857706958938) (lf 1044936275599786040) (lf 86321931657349)) (node (lf 9224227824150620029098) (lf 109963645550650) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911015) (lf 1062942977796333610) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 6936642381429482881036) (lf 3473693) (lf 3473693))) (node (node (lf 8043618171440365453450) (lf 13691125776) (lf 1099008059235991640) (lf 8043618171440365453450)) (node (lf 15638012103) (lf 13422690400) (lf 15638012103) (lf 15638012103)) (node (lf 62129722695761) (lf 1044957721713770556) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359055) (lf 9002758786880050085908) (lf 3359055) (lf 3359055)))) (node (node (node (lf 172037) (lf 3375485) (lf 7674737338654227218470) (lf 172037)) (node (lf 1515657) (lf 1134990677303492632) (lf 1515657) (lf 1515657)) (node (lf 16309248211) (lf 74773166784520) (lf 16309248211) (lf 16309248211)) (node (lf 1121531563521933496) (lf 129757338239064) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1206980094371930116) (lf 109963377926198) (lf 9002947954557074407474) (lf 1206980094371930116)) (node (lf 65424633159703) (lf 136347495432238) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555800609) (lf 1004417076045676564) (lf 53332555800609) (lf 53332555800609)) (node (lf 1958079) (lf 7748434226463977652232) (lf 1958079) (lf 1958079))) (node (node (lf 12282175639) (lf 927825091356721168) (lf 936852082760745020) (lf 12282175639)) (node (lf 12685107357) (lf 13422559296) (lf 12685107357) (lf 12685107357)) (node (lf 15638257865) (lf 1004417078058942514) (lf 15638257865) (lf 15638257865)) (node (lf 3211559) (lf 6789203536828359393292) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 900805697581842456) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509478091) (lf 1135024767532761174) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577896691) (lf 1044943972181205062) (lf 16577896691) (lf 16577896691)) (node (lf 3342675) (lf 6936804515414115024916) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4765048839) (lf 13691543619) (lf 9003074048749571244070) (lf 4765048839)) (node (lf 15906349227) (lf 9297996768450533867548) (lf 15906349227) (lf 15906349227)) (node (lf 135804116164807) (lf 860285394758287372) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 1099005865245966440) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 1135009371618508858) (lf 846777891189915704) (lf 13892706439)) (node (lf 4362543159) (lf 138552156323886) (lf 4362543159) (lf 4362543159)) (node (lf 1925351) (lf 1098959680724262932) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 7305757404690416893960) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846089) (lf 1134992876326060048) (lf 909835982286176326) (lf 48932092846089)) (node (lf 11806492703664705568800) (lf 117655261069376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 846777891391242296) (lf 16040943787) (lf 16040943787)) (node (lf 3408183) (lf 9002839847275296391180) (lf 3408183) (lf 3408183))) (node (node (lf 778263) (lf 1134990677302951960) (lf 778263) (lf 778263)) (node (lf 15906480331) (lf 1117005965339394126) (lf 15906480331) (lf 15906480331)) (node (lf 16712114419) (lf 111057050501194) (lf 16712114419) (lf 16712114419)) (node (lf 3277149) (lf 8560136008302017871892) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188963496369373188) (lf 10939531280) (lf 9002857878166480322602) (lf 1188963496369373188)) (node (lf 7717937171) (lf 963882480913006620) (lf 7717937171) (lf 7717937171)) (node (lf 67626206978123) (lf 105012756447244) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245805) (lf 630578720796672008) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013707411) (lf 138551888207996) (lf 8707773031077955321912) (lf 12013707411)) (node (lf 1531963) (lf 1116992771199598646) (lf 1531963) (lf 1531963)) (node (lf 1908965) (lf 1098983323579875366) (lf 1908965) (lf 1908965)) (node (lf 3178765) (lf 8560226073697495678984) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 117653516058640) (lf 114355384025168) (lf 1269787)) (node (lf 12027736550504384708614) (lf 138552156946556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726093) (lf 1062954527768805432) (lf 15906726093) (lf 15906726093)) (node (lf 3473729) (lf 1098955282677727244) (lf 3473729) (lf 3473729))) (node (node (lf 8191210140627507527822) (lf 1134990677303099416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 138546787516512) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130791) (lf 114362027835472) (lf 16712130791) (lf 16712130791)) (node (lf 3342691) (lf 1044916484390486036) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 828753596807315494) (lf 1204359)) (node (lf 56628540203047) (lf 8043744270026546003992) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 1004411577682149384) (lf 1728595) (lf 1728595)) (node (lf 113643491687329514818043960) (lf 1062972121699680338) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11476787339) (lf 927831143905607708) (lf 8560136024794692288562) (lf 11476787339)) (node (lf 499769) (lf 1135007169977434158) (lf 499769) (lf 499769)) (node (lf 12839492374438441861148) (lf 828743701672427540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 7674593206973476683784) (lf 2105591) (lf 2105591))) (node (node (lf 702645114753925252) (lf 10939662432) (lf 9003056044246666379320) (lf 702645114753925252)) (node (lf 1548349) (lf 109963645943866) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 1099000916034355242) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 7748299120674179547148) (lf 3408159) (lf 3408159))) (node (node (lf 18143888187405) (lf 1117005965339246608) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027399305) (lf 138551887888496) (lf 14027399305) (lf 14027399305)) (node (lf 13577380161132323209296) (lf 909835989198389318) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3539279) (lf 765693306687799316) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 9002920926362240368678) (lf 10000375941)) (node (lf 127555698213000) (lf 109961632137244) (lf 127555698213000) (lf 127555698213000)) (node (lf 2007251) (lf 1044957718224109576) (lf 2007251) (lf 2007251)) (node (lf 8389615731) (lf 127556167467100) (lf 8389615731) (lf 8389615731))) (node (node (lf 112710479093893) (lf 100066497658934) (lf 1062947375842787378) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 117661166649390) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 105013293285396) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 8707664918298619166728) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 83570400100368) (lf 945859282015502396) (lf 12282159239)) (node (lf 138551150198940) (lf 113263388508224) (lf 138551150198940) (lf 138551150198940)) (node (lf 16712016073) (lf 105015306584114) (lf 16712016073) (lf 16712016073)) (node (lf 3162411) (lf 801717705660317708) (lf 3162411) (lf 3162411))) (node (node (lf 720662262378037388) (lf 702645111196188696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314800843) (lf 1135026966556016730) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 1062972120894373958) (lf 16577880243) (lf 16577880243)) (node (lf 3539287) (lf 7748461254658811691028) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355786375) (lf 10939662403) (lf 801734198334734378) (lf 13355786375)) (node (lf 1941645) (lf 981870486714056732) (lf 1941645) (lf 1941645)) (node (lf 1108007568553951382) (lf 891817738975625228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 1099008059235991647) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44531361882121) (lf 113260637044800) (lf 7453376419664914595896) (lf 44531361882121)) (node (lf 66524816023607) (lf 1117010363385823278) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 1004400584578973734) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 846751502642413576) (lf 3252619) (lf 3252619))) (node (node (lf 84122774184073) (lf 113254932529168) (lf 108857825886278) (lf 84122774184073)) (node (lf 1679561) (lf 7516979264) (lf 1679561) (lf 1679561)) (node (lf 9224444023324234301610) (lf 936849882932043832) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 8560136003903971360780) (lf 3277113) (lf 3277113))) (node (node (lf 1319055) (lf 819738701508034584) (lf 1319055) (lf 1319055)) (node (lf 14027432077) (lf 9150566962934502342742) (lf 14027432077) (lf 14027432077)) (node (lf 16712114405) (lf 1044957722653294666) (lf 16712114405) (lf 16712114405)) (node (lf 3375457) (lf 9002902902068126203924) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110511187370119) (lf 819744752580083736) (lf 1044928579018358826) (lf 110511187370119)) (node (lf 102816619585683) (lf 1117004868243882012) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 1044912086343999500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 6124985639985762959368) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013756563) (lf 13691543648) (lf 936849883737489464) (lf 12013756563)) (node (lf 67623924949035) (lf 1117002670965456950) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 891817740988891178) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 74772965425160) (lf 3326221) (lf 3326221))) (node (node (lf 3959644179) (lf 13691846672) (lf 1044949469739319376) (lf 3959644179)) (node (lf 113812943986823) (lf 113263120351310) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484301) (lf 1098979471933562936) (lf 16980484301) (lf 16980484301)) (node (lf 3162439) (lf 6272640663966070390804) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 981894680130830360) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125297806) (lf 129755190755423) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880247) (lf 1044949469739343952) (lf 16577880247) (lf 16577880247)) (node (lf 3260777) (lf 9003056024455457079316) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 548869) (lf 3244397) (lf 6936777503711955402790) (lf 548869)) (node (lf 4362346513) (lf 963882480644571160) (lf 4362346513) (lf 4362346513)) (node (lf 53331750412305) (lf 666607518017028104) (lf 53331750412305) (lf 53331750412305)) (node (lf 2039929) (lf 1098992671106433104) (lf 2039929) (lf 2039929))) (node (node (lf 900803497552822404) (lf 89620398997528) (lf 7305739413381651562546) (lf 900803497552822404)) (node (lf 1089973376620322978) (lf 927827292662120476) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999919527894007962) (lf 1098955282677751820) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1139548161054703804) (lf 7305577260705321746440) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1677893651) (lf 981897979403911246) (lf 945857082992246840) (lf 1677893651)) (node (lf 94905178124558541550600218) (lf 1117004869988712502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986798631) (lf 1004418177033715754) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 1062924286098636808) (lf 3522833) (lf 3522833))) (node (node (lf 12550643867) (lf 13422690320) (lf 9003074071839315427408) (lf 12550643867)) (node (lf 127007486173319) (lf 117661166862422) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449731119) (lf 1004417078730031164) (lf 7449731119) (lf 7449731119)) (node (lf 3342663) (lf 7453232284685629177876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 729663413244969092) (lf 3375481) (lf 7674692302657953431590) (lf 729663413244969092)) (node (lf 1035927981061849222) (lf 981868288093667352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470404365078690807826) (lf 945860934235734024) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775456441) (lf 6376095832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7453250302387237781643) (lf 1116982328255512604) (lf 9002902918560800620594) (lf 7453250302387237781643)) (node (lf 958485) (lf 13422297134) (lf 958485) (lf 958485)) (node (lf 778331) (lf 891794096455729172) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 8707628889501600137224) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 1135043456478969976) (lf 8560181066288524214332) (lf 5838675991)) (node (lf 8389107771) (lf 112162669068346) (lf 8389107771) (lf 8389107771)) (node (lf 13282196226605860044900) (lf 891817741525762098) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 9002677717688710758412) (lf 3178789) (lf 3178789))) (node (node (lf 51131384569877) (lf 1135026961187029008) (lf 51131384569877) (lf 51131384569877)) (node (lf 50033081278475) (lf 113263388786766) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679219) (lf 1004418178912763974) (lf 7852679219) (lf 7852679219)) (node (lf 3293521) (lf 6936777493816350752788) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1543577607) (lf 3473791) (lf 8707800042780114944038) (lf 1543577607)) (node (lf 1342130966965346314) (lf 85768349794332) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1761367) (lf 1099000913752653832) (lf 1761367) (lf 1761367)) (node (lf 8255266875) (lf 129757338239068) (lf 8255266875) (lf 8255266875))) (node (node (lf 1140973575) (lf 112162669617210) (lf 9003056040948131495986) (lf 1140973575)) (node (lf 135801968418983) (lf 138551887888430) (lf 135801968418983) (lf 135801968418983)) (node (lf 843843) (lf 1044940126843371540) (lf 843843) (lf 843843)) (node (lf 8658034753) (lf 7674674271766769500168) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759301641) (lf 85766202163216) (lf 1098981670956761148) (lf 31337759301641)) (node (lf 516143) (lf 136353133035584) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 1062947375842844722) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 7453313345080875483148) (lf 3359023) (lf 3359023))) (node (node (lf 270363) (lf 109961363701784) (lf 270363) (lf 270363)) (node (lf 981897982156300426) (lf 138552156323952) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007157) (lf 936859779543466058) (lf 2007157) (lf 2007157)) (node (lf 3293529) (lf 9002839851673342902292) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13356032135) (lf 102265520603152) (lf 8560118005998136262698) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 963880281889751068) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 66526426882073) (lf 936853735249412108) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329235005) (lf 6789032397843495747592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1543675923) (lf 136350381572160) (lf 8707755016679445807160) (lf 1543675923)) (node (lf 66524816023577) (lf 138546787385390) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852597349) (lf 1004417077253636134) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 7674737322161552801800) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349897) (lf 100059853537296) (lf 936859779073704010) (lf 101715631349897)) (node (lf 1679493) (lf 1135043453861691456) (lf 1679493) (lf 1679493)) (node (lf 13429788193594314408036) (lf 105015709204536) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 936825694481678348) (lf 3506491) (lf 3506491))) (node (node (lf 1564827) (lf 109961363849240) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929465358) (lf 9298276023513268551766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 1099000918181838922) (lf 8121147479) (lf 8121147479)) (node (lf 3514795) (lf 8560226080294565445652) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 801731999043043366) (lf 155659)) (node (lf 10805805208) (lf 1117004867975446552) (lf 10805805208) (lf 10805805208)) (node (lf 1513262256791076880) (lf 860285394489851912) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 66528306077753) (lf 122609640079442) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033271307) (lf 1134990677303123992) (lf 8560118010396182773810) (lf 5033271307)) (node (lf 466995) (lf 981870488190664732) (lf 466995) (lf 466995)) (node (lf 68725987057755) (lf 1004393986301149204) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 666607517815701512) (lf 1007735) (lf 1007735))) (node (node (lf 86321931657363) (lf 117658683834454) (lf 1044936275599753272) (lf 86321931657363)) (node (lf 102816351084699) (lf 1116992771199860790) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 1044928579018416170) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 6124985642184786214924) (lf 3424537) (lf 3424537))) (node (node (lf 12550627467) (lf 117661435084816) (lf 134148203970648) (lf 12550627467)) (node (lf 1035945575462789254) (lf 119860190117978) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129856946281) (lf 103360469106748) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260747) (lf 747678908178284564) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73733) (lf 3539321) (lf 8560136018197622521894) (lf 73733)) (node (lf 12416508041) (lf 1116976278525444120) (lf 12416508041) (lf 12416508041)) (node (lf 14698602707) (lf 74773166751752) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284712) (lf 127558314950744) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1206973497100812292) (lf 13691543598) (lf 936846584934170674) (lf 1206973497100812292)) (node (lf 31339772698647) (lf 119852807749678) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 7305712368694143107080) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 83567178874896) (lf 8560199080687033729084) (lf 5838921751)) (node (lf 68723839311901) (lf 13691846720) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621361844068098148) (lf 1004413779524010034) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3309861) (lf 7674593209172499939340) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280076) (lf 136347495825424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519691862294538) (lf 117661435166806) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332403) (lf 108864469696582) (lf 8255332403) (lf 8255332403)) (node (lf 3227987) (lf 8560090972305744085012) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4764852231) (lf 89620667195420) (lf 1098969576328855590) (lf 4764852231)) (node (lf 1548459) (lf 900822190524940316) (lf 1548459) (lf 1548459)) (node (lf 103366625961301253300994070) (lf 1004393985764278284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599003) (lf 1062977068226936936) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154239495) (lf 102265520914490) (lf 7674692312553558081592) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 13690994734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 1062930883168428052) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 8560117987306438590472) (lf 17249050873) (lf 17249050873))) (node (node (lf 48932092846101) (lf 981870486713761808) (lf 8707908141265799938108) (lf 48932092846101)) (node (lf 11806492703664705601592) (lf 113257214492736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 1098976173398679602) (lf 16846266603) (lf 16846266603)) (node (lf 3375413) (lf 828739303424589836) (lf 3375413) (lf 3375413))) (node (node (lf 221199) (lf 83569326538776) (lf 221199) (lf 221199)) (node (lf 14027432139) (lf 963883577471844430) (lf 14027432139) (lf 14027432139)) (node (lf 8389566565) (lf 111063492919370) (lf 8389566565) (lf 8389566565)) (node (lf 3539291) (lf 7748479269057321205780) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13745036271621) (lf 113260637044752) (lf 7674692304856976687146) (lf 13745036271621)) (node (lf 3959873587) (lf 1117002669220626460) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248486510616) (lf 105012756414476) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 114852675792889672658288700) (lf 7674476113383164837896) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 13423108192) (lf 909828285704781880) (lf 5570453523)) (node (lf 136901614297241) (lf 112162400370742) (lf 136901614297241) (lf 136901614297241)) (node (lf 958565) (lf 1044926379995160614) (lf 958565) (lf 958565)) (node (lf 3260681) (lf 7748569334452799012872) (lf 3260681) (lf 3260681))) (node (node (lf 828746454143238280) (lf 13422297104) (lf 945870276863344720) (lf 828746454143238280)) (node (lf 12027736550504854511682) (lf 13691846752) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868452) (lf 1044940129259290680) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3375425) (lf 1044912086343942156) (lf 3375425) (lf 3375425))) (node (node (lf 1826967) (lf 83569326686232) (lf 1826967) (lf 1826967)) (node (lf 114912858300559) (lf 1135026961187209306) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986798647) (lf 114362027802704) (lf 7986798647) (lf 7986798647)) (node (lf 3228003) (lf 1044916484390453268) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 6936804525309719674918) (lf 1204357)) (node (lf 19596607492) (lf 927825092565123096) (lf 19596607492) (lf 19596607492)) (node (lf 14027440332) (lf 860290892048072712) (lf 14027440332) (lf 14027440332)) (node (lf 66527500640313) (lf 1044950569250971730) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9597722763) (lf 109962102800412) (lf 7674692309255023198258) (lf 9597722763)) (node (lf 417813) (lf 100059853537326) (lf 417813) (lf 417813)) (node (lf 1567320846489067610) (lf 801722103908155412) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 909407) (lf 6567788562548890320904) (lf 909407) (lf 909407))) (node (node (lf 10537345173) (lf 119857707090010) (lf 1062950674377703480) (lf 10537345173)) (node (lf 9224227824150620029082) (lf 112162668806202) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781959) (lf 1062972119015325738) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 7305577262904345001996) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 136353133035536) (lf 1099005860212703324) (lf 1286173)) (node (lf 13490512009) (lf 136352864600160) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242088) (lf 1062952873400983612) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408207) (lf 6789167512429386874900) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9002902911963730853926) (lf 9463472261)) (node (lf 1908921) (lf 9298275989428408090648) (lf 1908921) (lf 1908921)) (node (lf 14698569875) (lf 122604674056200) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315186360) (lf 134153237332056) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537246859) (lf 112162401181750) (lf 8560235103986494619698) (lf 10537246859)) (node (lf 93694038668630720082395158) (lf 138546787123246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106390194929471084095537184) (lf 945860935041040404) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445859000902036996286) (lf 801715506368626696) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429659287) (lf 963853888912556048) (lf 8560226102284798001212) (lf 14429659287)) (node (lf 16980091067) (lf 13422690368) (lf 16980091067) (lf 16980091067)) (node (lf 136904835899593) (lf 1004418177570586674) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227943) (lf 6936777489418304241676) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638229) (lf 918820096091324440) (lf 103914654638229) (lf 103914654638229)) (node (lf 113813212455051) (lf 119860458422362) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846332147) (lf 1044957722384859206) (lf 16846332147) (lf 16846332147)) (node (lf 3359063) (lf 7305739396888977145876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597689991) (lf 113260637044803) (lf 6789203553321033809962) (lf 9597689991)) (node (lf 15906201741) (lf 109961632284700) (lf 15906201741) (lf 15906201741)) (node (lf 118211661586583) (lf 860288693293219852) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 1099005860212703327) (lf 16846250203) (lf 16846250203))) (node (node (lf 113259295359110) (lf 13423108160) (lf 8560136028093227171896) (lf 113259295359110)) (node (lf 3825655833) (lf 113257214492718) (lf 3825655833) (lf 3825655833)) (node (lf 1990887) (lf 1099000914557960212) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 7453331357280361742344) (lf 3195139) (lf 3195139))) (node (node (lf 84626873552489231146975240) (lf 4295344144) (lf 936857580318883910) (lf 84626873552489231146975240)) (node (lf 581699) (lf 1117010363385823296) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1004406083345154104) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 7674692288364302270476) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572614215221262) (lf 819738699360550936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758980237) (lf 1117005965339525198) (lf 13758980237) (lf 13758980237)) (node (lf 16980549875) (lf 122609103241290) (lf 16980549875) (lf 16980549875)) (node (lf 3293533) (lf 8707709960891962720276) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1188963496839159814) (lf 10939662352) (lf 936842186887659562) (lf 1188963496839159814)) (node (lf 32439284424723) (lf 981896879422521372) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398212635) (lf 76972190040076) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245757) (lf 8559919828922833928200) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161191059) (lf 138551887888451) (lf 9002920936257845018680) (lf 14161191059)) (node (lf 33539064422427) (lf 963880283634581558) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443613413) (lf 1098969576328912934) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 8707800026287440527368) (lf 3195149) (lf 3195149))) (node (node (lf 1946378259) (lf 6442975248) (lf 1044949469739286608) (lf 1946378259)) (node (lf 98531217821735768159698950) (lf 963883583377424462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590605) (lf 1062950674377728056) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506497) (lf 8707908114877520871436) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 112163609051160) (lf 1318945) (lf 1318945)) (node (lf 131405532717199) (lf 1135043453861691488) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130775) (lf 114355585384528) (lf 16712130775) (lf 16712130775)) (node (lf 3178857) (lf 1062930883168403476) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 828753597075750950) (lf 1335431)) (node (lf 1324114368627269638) (lf 963853889584152600) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 63228026216531) (lf 909832137216704520) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445145505848) (lf 1098993770618060882) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13624270987) (lf 963859940924637212) (lf 8707709977384637136946) (lf 13624270987)) (node (lf 466965) (lf 102258876825646) (lf 466965) (lf 466965)) (node (lf 1567320846287716380) (lf 1004403881905946644) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105583) (lf 6789167505832317108232) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 136350381572192) (lf 9003074058645175894072) (lf 1237015)) (node (lf 4362575931) (lf 1117002671233892410) (lf 4362575931) (lf 4362575931)) (node (lf 1908841) (lf 860288695843356722) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 666609716570521612) (lf 3440927) (lf 3440927))) (node (node (lf 33537319477269) (lf 117654187327504) (lf 33537319477269) (lf 33537319477269)) (node (lf 15638012041) (lf 1135043458961997944) (lf 15638012041) (lf 15638012041)) (node (lf 13577380161132188991568) (lf 1004413780866187334) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3178833) (lf 8560054943508725055508) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155205) (lf 3359103) (lf 7748569350945473429542) (lf 1155205)) (node (lf 1400875) (lf 112160655392796) (lf 1400875) (lf 1400875)) (node (lf 1728661) (lf 1062954524547579912) (lf 1728661) (lf 1728661)) (node (lf 8389615707) (lf 127550328922204) (lf 8389615707) (lf 8389615707))) (node (node (lf 13758603405) (lf 100066497790006) (lf 1098976173398622258) (lf 13758603405)) (node (lf 101717107957927) (lf 119860189937710) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 81370236518420) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 9002812823478508863496) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642887) (lf 1116976278524854288) (lf 8560235109484052758588) (lf 14429642887)) (node (lf 1564735) (lf 117661435084864) (lf 1564735) (lf 1564735)) (node (lf 1117020816129425608) (lf 122607492628530) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195179) (lf 8560090967907697573900) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413228692) (lf 9150287705672744402968) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 120410416439435) (lf 13691125856) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 1098987173548294214) (lf 16846315731) (lf 16846315731)) (node (lf 3178841) (lf 828743701202665492) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208351879) (lf 136350381572163) (lf 8560090984400371990570) (lf 11208351879)) (node (lf 15906349197) (lf 85768349941788) (lf 15906349197) (lf 15906349197)) (node (lf 1108007568553853078) (lf 891789698409218060) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 1099008066416705644) (lf 2072701) (lf 2072701))) (node (node (lf 10035172900632860393480) (lf 117658683621440) (lf 7674737348549831868472) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 119853210615854) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 1004403883113906214) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 846751502910849032) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462613) (lf 117653515911184) (lf 1062958370959065158) (lf 101715094462613)) (node (lf 15369609417) (lf 136347495694400) (lf 15369609417) (lf 15369609417)) (node (lf 1941613) (lf 936853738202202168) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 9002857861673805905932) (lf 3359035) (lf 3359035))) (node (node (lf 1564833) (lf 819738702581776408) (lf 1564833) (lf 1564833)) (node (lf 15906480269) (lf 117655261151318) (lf 15906480269) (lf 15906480269)) (node (lf 16980549861) (lf 1062960575552520266) (lf 16980549861) (lf 16980549861)) (node (lf 3408225) (lf 8560199058696801173524) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490004103) (lf 89620398735384) (lf 1098971775352111146) (lf 13490004103)) (node (lf 133603213631667) (lf 1135019266753396764) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 1044957718492545036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975724) (lf 6272559592575707807752) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161240211) (lf 13691543664) (lf 8560226100085774745656) (lf 14161240211)) (node (lf 67623924949019) (lf 1135017069474971702) (lf 67623924949019) (lf 67623924949019)) (node (lf 7449944167) (lf 1004411579963850794) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 1044909887320686600) (lf 3375377) (lf 3375377))) (node (node (lf 3959644171) (lf 113263120072720) (lf 1062963868517236816) (lf 3959644171)) (node (lf 127008023060679) (lf 1117005970708299854) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135037413930598604) (lf 1099000916973879352) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3211591) (lf 6567788569145960087572) (lf 3211591) (lf 3211591))) (node (node (lf 6509830173) (lf 109961364111384) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092566125265038) (lf 860264503768612872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781975) (lf 1044957723055947856) (lf 16577781975) (lf 16577781975)) (node (lf 3309929) (lf 9003074038853966594068) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p35603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd43a2c76d0e891466941820d03c606fa28ac5190a2a1ada941c20d02d12ca65a38a7d06422ca2940c501009649fe29580750ffe1bc63ed86f0a3e716743a3d1f30e8d49f6064826aa4f7141c2d582b30996088437387f486330d2418c52798692194418c52778d76172c337526da4da49ca93ac44908dd49ce0468246a4e3119c2328b96a4df151c0469259048e49b68f386f4a4d71a9434d8636a4d32ee45e3848f177d499e09b845ca3a70d642a591d324c149960ec81e302d5498e1a485b70b760c52930c095048d1d060ec81e302e11c2e3ed870a8e6f13dc33e85e08e1b1db4386465d89aa135c32e47038816082436484a50b0a0d1c06482f50fba1f8c42088170e361d1c41f8703102a497c13580e101c6166c2ce823f0a060124046802b0a8e139412387430e821f6c41286e30fde1cdc00884cb044204a42f681d70d3205d431d8318a4bf16141a380c904d149763608350a4b71294364840b097149660468732a47313ac91c5257a3ce1c9a316d2430d9e1ada313c4b1095e0e420b9c6270c5a1ada0b7c16f03b605ca92ac10108750aee1a282ba92030d044804281804e46fc14082cca4a7026c1e35251831206141e3524f881610144c6524d8ede492e4208746a4931f7c923c8390e2549162ce91f30f29490e326864b09c149062a9858ca47f026c1e4523d82f611fa91bc09b079548ce32984350911488e19d8686a44312941058901097248663bb87e58fce1f92480c20b06a9201e324818106091fe602083688efb176c34141c58b86040414441c3838607640e2473d899648dc2b646eb8a1201541ba46dd842e1b5603987290c7320cc375445788ae13d4887445788ae3b2c01786d521de138c27c9111042e1cac36e88070c7247f236cc14500e918e627c911109f6486488946358c721a7431a46d58e7a13ec88984e3099e1b541ab90e109f2444491083c907d643ec2ca89008dab1cf422b8ecb09f6444c27184cf09f2444491083c9042e1c9c36a877d0db2488c87d46d98b2a138c394872b0db21b743fc88070a52489e2618568a4430f3c88690fb0cc6165490dc2170ad6482e914872a8e7b115c765809b1e9a00ac052906509f6444c27184f92222151c10b872b0dba201c90d473380560374057445789f6444c26984d1099a359c913801b0042022491984c5099216942d391052116482c87780a5013641947a6803324421c9c36a87330e7a091c11582f5203a0a34155822100aa43841cb838f08ae1154167520ba416489a91dc25d1e9948ce91984f9222148e6332856ca467489c9059232a46f200c41887eaa46743bc919822b203948ce913809b1e9a00cc05290650a8e13ec04480212226138c26984d10a06085c39386d50e661cf43f5824709960bd4006822105560a3414c908aa44f13ec8899227246548d62a28568a467134c15382991f7e422c01c923181ea009a917c5470ad148b6106816ca44f489c0198f4d245a0964869522d89f648ae1529112a44f489c9105229904a201a913c01d0086017487084f922221c9c36a87eb0e66016c80e850106ae13ec88984e309a6134411082ab245241942a39227099548a627d9113054a093c86952278b4e0a2484552258e5e085a911c3e307d64384280804b06e548862718216a43f0a64889521d8c06050416652138132484a90dc56d2433198c886521784723b2a905c08924163efc27c91110a8a0d6427d911309c610fc88691050cc611cc8fe91cf075d482e27d920aa42b0f8c20a47898f1220c439352138036005404b8087242305840ae81f4a41f170432d828aa41b180c0a0845c8e13203c384520b854e444a904c0b3240f1e2441886f4a40b188c31486b6a40700fc1b452018e221f9c416456f8c9e12222b5c56f097e15aa8ffd1ff02c604728ffd1e903ea057c08e51fd8a8a15b28fdc55b014a0f228fcc3db07360da28f6c659062947a607980f103e91a2628191ed0a5647a439946878d0e1a6c34451d9a37a05c28dcc065004d1cee10a91b8800f001c00191d887fb12c41fe46e78dce1cea8fbc7390f0b1f6c3c251f58d32167441f91f3908220428f8c8310f1147be36a877ca3db0004281821ea3d71df48f4c8310fed479e418873ca3cb198c2b651db8efe1e2a8eac54723a91ec63fb881f23b51b8637087b0a3c7001c00091e18a020dca8efc52b23bb1b643fc51db8a5613142e8479189ea1e423bfc6d90efd47662a283aca3af1e3441287aea3ab200c2b651d3875a1b943a151d18ada473e3c488311005473635e859c8e6b20cc39a479187360f741b446e58dca1e4239fc73510661cfa8e5c8310e6547264128740a38f140c29551c58fc6470e40b8702a38304ec09f8026a37f04f409c8026a37b04cc0988026a377193c0c4848895eb0324071435386820d4a4f0c0f50511275e4f08af505ca0b644eb4af593c22bd416b89f293c30b8c16a82e113c146e607a85bb051146de0ed81e3038146d65078bc108ca2eca8d9c18503120f2a8d8c1dd03ca07028d7c2a5223146ae10884d704fe089a8d4d1ab235e46a28d1d1a3053a0a3c84b51af85420a3c85051ad8d461a6c1248318a3570a748d551a9a35246ae1528295212546a6842829921b5469e86b859521b146965b7840b12f9468e8448295219d4686175813502dd467e0178035006639828cec20b06a1) (ReplayFast.packedGroup 6 0x195418b85bd8b7a1ada9a5c58704d14d262959347a3ba1ca29a2c7770fca12ea9a1c6e50e454d0632c8318a67f10bc24486a508b92bd6064858515e94bde19792f6a67b0324070533b892a4ce635f84b8a6330cbc98c53378c820c1a99ac3530ce319c4999c8210ee14cc608a810f004d4cbe059852b23ba1bda996c11702dd4cae327932983124b9a967c20b259d4b16962859aa64f10bc93352a789764a9c0ad40bd817a046c0de52b58d924ad492d5325a3ba2012991c3a307cd4bbe32792eea643492c37f531f83d605a298ed1bf059d4c6e06883e8a63307f424a9312a62f196c246531582ee06b2989c40b259d4b362c192cca6230324986530f807a0302986c35325aa0382985c65503160a0c18d53098b0a4b64983d2c70b351c76923871ca60b175c33f5303830211fa980c1dd03d605aa97fc135059d4bf61d98486a5f74ad425c52f9a5aa0d4a97bc6c106a54bd628783f8a5e7062424552f187664bbe2178484a5db160c1f352eb8a360e3a974c17b092618fc23f52e78766122a972d20b0ad94b8e106811703794b861db80a6a5bf20642ce52dd87664b6e0c9865b09151a361bc83ff0b3f1ab422f45998b3e1a342cc52d983fa4b5e3658352a5ab1c143bb52d38d9a0d4a968c5770bbe19fa967c6cd06a6486425c52cd81960f9a965d1c301c54b2640a859ca58f1de440d52c5a58212ea388c7110eed4b0e25c92c18fca206295fc7950dfd4af62c3826a9097212c2ce52bb8c7e11f295cc00f01654ade0f58170a56b19c4959c8210fbd4ac692d92afa38a038a952c7450e4949f6013925d822205b291ec12702b1488637187dca3c3015c02c81f4a3a70044391519d83ae1fd257ac0e10b36212e383881a9093083495248478172009a422c37908bd210e06580e290831da43f448398202170c145470386921c0a140c34b050120de01786dc8f63139c3d8483389d64792418c341244120ae04a91d2904b0d1c93e4817868249723f3c4a724791f6e1ab91e08efb1b3c3be435586820d52134c34704d10ec61ac83b08f9b081c57a44b9894a12e21b7c35706dd0dd61ab8374857b0d1415e426b868e09aa1d6c35907590ae61a282b8856f0d1415b430386860c0a133c34704cd1dee1a0919c86a30d041a8434f86820d3a1a6c341069910a61ad842886e30d5c1b8437386ae0dca1bbc35706ed10961ad8424885b0d6c216442786b6109a23fc4a708fd0f9e25583e688f7129c23d471f8ef61c7a3bcc77b0ef11da63bd87688eb71dec3ad474d8ef61d32383c77b0e0d075e3f381d68e2f1f9c38b479b8fce1e6a3b6c7e70f991c163f387048e231f9c38847318eda1cc237ec76d0df91bce3b686f280231f6c00847d78fb61f5a3e3c7db0f8d1e9e3ed87a68df71f6c37d47b38fb61eca40ac81710291e6640b87988e93205c3a445b3905616ca3a8c82b0ea11ee641587b8904320e441b47cb90721f2a3b0c8390ec11fc642087f08dc7210437147c990821f223dbc8410f6d1e5642087948ebf21043af475390821d4a407c80f10411f5640787d48f8b203c3e2476b901e1daa3aec80f0eb91f4e41287d28f4720943d1478d904a1e3237cc8250df11f0641987c08f4320cc3d047eb90621faa369c8310da51eae41887aa8d33211c34c483f90961a6240ec8430d311fd642486988fe7211434c47f1907e1a622d9c81d0b65132e3f884ca8fdf1fbc26547ed8fda132a3f5c7eb09951c963fa84ca8e471fcc26541d78e46075a390c72103ad1c7e39281d68e371c7c0eb46e38e36075a008c6e300211b7e36f80108db71b6c00846d78dae0042369c6d300211c4e0ff84a509721f7c41c871302f206b441b86410cde1f74420875f05360c161a18304860f0d0c183447d894e11f2228c4a908a1113e254844e88a712a422943e989560fa21d5c35907550ebe1ac83ae87530d641d4442b86b610aa25bc4a5096d4a7e256929ea533082c94c529786924a5a2b7c4ad0add499e2579266a513084c944525b8412496a956c6cd120149862a59260a4ab170c92a520f842a483a403c343100d1bae1ab86eaa46712b491951f989ea47e28f6c34923d910062588400890b12b424249e1842a27821fdc4b107f50fe625883f887ff12c41ff42cb86960b2a167c34b059d0b461a582d086370d2418d431586920c52189c3490625089e1088226850b08541424289842a0a22230c4af08c1117e257845e88bb12bc22e42c986960b22166c34b05990a3610a828c850f0854143428b842a0a2a126c21304991166257845888b712bc22d448d895a1232244c4ad0911121e2568486891712b4245529b85de4a6a906c4af2419071610a81c4a43b0d2c90e4791807e1e42955c4f30bc14aa60ac92a78fc21c3e415870ea54b045c0b5471d8e3a075a951c4d70bc11eee3f387ba8eaf20ac3ab52a1830e06ea94fc1910add4a76033851b07214a6e1a585f9026a0b3294cc4a50d9a12da8d6c18f23594a3609b928c8e3307fc3f481ad0ef61c62945c20b25154a5e32883148977129425d5295869604d416452938fc220a641588289d1f4a4c74781a703523982747ce8f034639d2949ce851cd2069476f52918d3a1a9433f528f830a02dc0dd528d895e17fc1bf845ea517129436684b724320d4a944c55b09c10c5e1a48316a50f07640f18168a50b151c04684cb048a)) (q (ReplayFast.packedGroup 6 0xd24351834b290a2ecc31785d5050d32563588c8b28d607b422f8a07029a1ac4645946b03da117c503834b16020d2459186a3290a2ecc317844304de3252a42c6b1191651ac0f6845f08d22ebaa41c46917b152061ba947d885251be370878297d711945f54e1fa8d607b41a481df069605140b58443087e4ebca37947d1c3e38de71b82991a71387e01789bf1caa0a646a049bf809601d437491ef0a0226fc1ba84491c3d51fea35822d074151f6621947b8532303aa37cd27053236fa669c46708d2267a4d1c9a3127e11944d54c27984e05541148c9a984f012c28080750dd247bc1ba8449196e10f466989bf89ce183494049b99372053c1148c12937302a4a378c39185a077c0f6816b0d46079c35889b9184e10f40de8c430c5e26fa4dcc1df03ce11240de89b8a8f312ac06881d6a8ef1dfc36b49bf8c1a26fa496c92d05ba24baa3ac07528e718e43948216a8e30d241a58297050e349aa37c1a5186551b62778e54995732ac14b8d2c9893312414b8c54a8d70d2c715c51b00ce089a6b7cd6f28d638dc3078e2aa8d7185c3088e549adf359c6b7860d1af551a62a89236a7bf023c9ef80b2a8cf13d41cd87f8a8cb006c06054638e4e1cbc39591f10df648a41d680af081215a29b6d36d035951860aa8074a8bf023ca2ec72f0df602caa2dc50106dd516602e838ea8af02542a583aea8ab023c059545389662ebaa28c34b152e0b7c4e2544f86920d2c08085c3051951362a8857ea8970e7ca24c03b06d1511e914856ca88b336c057544389e20e7ca20c3df06d150fe32f857ea87b2d8c16f8af284cf161413381518e9a20fa0a3c33f028e0544a1f82df156a50f44bd543f867e0d2c54b8967287b032492f87490e4150ee2dd8286a85302340594cf58a8e49ca66dc6f90e55322ea148cdb052e322c14c8cf4a873181c17954378a0250d6025837499eb110c67a5433888618caa18c50f071d50be2d880ef085150b635186b10c6d50ae35186b10c6550a61a4834b050e4ebc2dd8c8b054e33d2a13c80f0e5950960cb833ca84716142cd540188ce5002a10c32d102d507e1a186410fe14ece0ee81e527655076193832d1629506e191812f0be209bc16a82bb102e1d4c3b754198d964c36103930ca82f1de441f497fa82e25fc5bd8409130925fe205840512fd505e4c38b7d080e2e522dec5c10b7950567dd82a72205504e27d9202a823078c246534f81a24d3a9d4c13702d546e6247863f0d7e07fc99d8331275103ee0fa80fb2371503e0c9865b0911503636785db0c65502e96a8354a81305e4a03c6410609501619b9278a8071afc24784b8a6d70824203936a857b17c409782bca803049c2f38450a7ff1d5c3b1481d8ec220729fec7310e494fee9598672a7f3123c5dd4be788d211945f34715902a1c529fbc40514d94fd69fa911b0c22466a9fac60d0c2e447a9f9d1491eba06947ea53f193fe4fbe9388b84a7db069c0d48f1e9383123c4e053eb8c7e4bea0adc20502b54fa69f38b8908d227ea9f3c46308ca280a9f2c5e70c3503fe23491b481f703fc07d81f4a7c710bc22c53e1942212544db52a78d8a081423492a6a7bf124c1d753dd84060cb436082e106a14ed61a4818703e92f5e0c3831897ab26245cd840916fd1f3e0c483b9091511fe31f86cd030211fc3e787c90ef21da441a877b100e0a4c33749af817a4ed4013499d933a2fcc4d7840717ad26764ce840b08122f524cec9ab080a2672970c0d325c14e8609793a0a7b7102c5cb53d9836e47a29ebd3af23514d8619c9360a5a7082c96953038c924c0a9eac9971782102c5e253d385aa25a29e8c20724be1b2c925876f06a94d8e3f89362a79f032c0fd840726764f368e280e08eb304bc2f881d70eb20aea9e5c1110232009a9b2d36501c14f26217845ca44312942328127244212ea9dfd3bf031a0a129e3c4f70bc14f160248220a77f07149df8286a78701248e953c1821607e40d653bf8b8212229dec6a5241e0b329ddc039010d4ee609c82c88f331e643f153b7859217f414553b58306044c0de53b3817e06ea9d8c26f100d4e9e09793a6a75f03d414253ad8282117a9d5c13708bd4ea6959866ea74f12a41a185f104de0aec3ad883ea5f71afc97d539fa73e4e9621793a38d4a1222423c1e3026604c497180bd108d4e862f882baa73f10bc243845d077647029cec3bb0322122a9cdd39b02e205bc08c91bca73701ec040927da37a49f29ccc01d02394e4e1d99392a72f1c7c3ce5395825e17c48ce52bfa57e038a9c9c69b0d3e122c9c8c1e507f94e3e387871a8e271254389538d826e21129c5c3430ebe1b8c182811f04da0b329c4c1e509154e1e1f483e70a024d0c1d75385885e48329c1c17d06094c56123804900221d0a084c10926294e0632c824b06314d361a4934ca6ff00e48f08026a6fb1c3c3b98354a5cf193c973537b86fa0fea9bcc13502d94dde2218686a6eb1104244444f88ca049c25d844f0f721f829b9c7cb0fbd4dc61a9936f835e4db638b8776a6d7032c0705369905611fa3dbc7b70fba12ea99bc179266d4d9e0c18185004d4cde1949336a6cb470c39047978f961e5a9b1c8110b354d860c39278a6bf08349aec11702d94d6e0c18113037d4d6611f8260a6af1a743528684a6ab1bf44065353849a09829a8c5fb0d6d4d3e2c383e6a69b) (ReplayFast.packedGroup 6 0x51c30ad44f1a61051e61684e9046236cc0a383dd07ae18541ab8501042e1c9c39587292452477436e8daf1b8a37d42a291fd0fd6198c2d88e07087a37a236ec231028e0f5c1ee83df1916377c70a46158462051c1eb83dd07be36cc61684e9191651ac6dc8da11b3a16ae2ca854505ff15a4133cd6f1019051e36e8db3185a13a46458349067e0d2c1158c510452085c393872f0e5247bc37891dd18ba0d5c2808daf17f2308c6af804b00ea16ac295852906ea051417382df0c0e179c30a9451028e2bac17f82669b5f1404631c5950a5131766d98c2d09d2322c1158c51042e1cbc37d86f128d6306462e8da10e660374004807298a31b746d98c2d09d208c4645946b079e085c62887270e5e1cac62e8d9d1b5e47c437d922918c5347e1d780b3092647f2628cc8b04561b746d98c2d09d2085c6288bff0e5648a439786fb0e4e47c411883cf1b6630b42748c33183e318e8fe854527bd31466d98c2d09d2085c39491dd0e5648a439786f10e4e47bc280835704620f3c36e833f0096523c295837508ce12a42d58e251b9e34248fe824f0cd2362236ec6dd1b6630b42748c8b28d636e4280822b187e012c68f821723de1cbc39483750de24774a47852b08ce38c236ec23107b6322c11582530dba0f546d98c2d09d251ac12d82170e4e1cbc8f786fb182e3174a518c67294a318a60bce1f2852314406e8c330352305a628cdf50352360a36ecdb3185a13a4645946b18a233f46068d010096037436e4ddf985a13a4645946b1b72380468f8ddf0a02012c1f291ef06e536ce019802f1b66322c1158bfe9b6708c464583df045600bc0198c2d0462322ca358bff183230fc1ee83d71846001c60f4c2d991608ac616823123e636cca5054b78e6252c26d9cc2d295e47cca5b8c8b28d636cc61c802f04620f741eb8dfb1bb20f94a5d8d0d012a52e41d654bb84a247caa5ccd6f0f2552de616823109da52861ef8e4ea3e730b461c8c7b23e6393ca5b84bf294152de61691f31c9e08c4a5b82531a1a152c1ea8dd8a94330b4645946b1b66012c11884bd07b60f546fd8dd907ca023ca508372a96f30b48f98e4f18f630e40178217185a322ca358db304621c9c8f883db07aa37ec6ec83e5296b023c1d651f3985a31ec61c802f09da52bc8f98dd9011e52cc393872f0e5647c437d9229075e02cc2b684931c7952ce27694b1805e085a8f9cc2d295e31ec2768c39005e32dc6868217011a1c9c397872b23ce1bec9148245015e1ccc2b4856d0b0a1af48f98824a95f151c2a28d0d196e3762003c3e5000e476c8f154ad98a232dc63154ab8a0214a2a54c0b326aa47f2a53c4e50a02165429493250ad152961f287daa9472ffc0258c5ca943476c1d6549f8e861beca14549d806a00bc602549b95da0b7c59c54998f0a1c8a952c54b254a498238dc7570e35525e26a857ea92b4774293549386920d2c07a828ca403049c9f2920102b15246a1187471049523e0258074a91b136c2f05439828a50e2a3fc04b029601d2a38c22b181d513e1a4834b1c6f0a1c14284d7003a089a70fc08d015d38561158c3e9bdf47742944da98e4a35be39882169a3f00bc280804b06961ba43fb80750a560514172860705e635d265bc349131b156c052824c8b5714040258547042e1c9c397872923de1fac37891dd0fb60dd42d885af0b5601d4294852b0b06500436187bb0fe908c61188361191608c427a84fb06961334113834909a200741468e3728d62632609d3470a5126e62a387ea931b1a8c358862f03da117c5b58b7308c62dba118cc8b28d607b43588231131a117c6168c130ff2480c1b4803b183230144dc8bfe982730b46458c13010a387a609cc8b185a1ac4a3581ed131a117c1188c130c0e3126a458baf01fe281a609c6b128d607b422f86a3182608bc31b91b4982708a461c86a306961ac431b8c130c2e32aa616c22d19152636118898d191526fe2a583ac931b08ac616423199161a8c1a586b100d608c44c68c490736387c4df8cb7197a08a431b8d67029627a44ed82dd141d32de0358e1f0d460d2c35884430c5e0bcc35186b10c5e0d2c6b38d6f1957283c580cb01160d26fe035898d18920e6c70f86a30d6226fc2218c278c5e522a4dfc06b131a31241cd8e1f28d600bc613944f195605344df814d0d461ac46d994710b7618bc6df860d141d26fea2783490696112470a943b137d32ae65b84491949309e017946b131a31241cd806b1c3e32ac68f8c27198d347e1a4834b029a27a44f189db1a3e350614b8d409a3f0d2c274928105c609bc30382f31a3d32ae65282971a4d31261a4834b0ff20da40098017044e135c1468c4903be01ac0f6816b13ee11945b74c49997a0a5c69c498d80d651ac0f683490d6a07c435181df06961ac41ff947f0ff2480c1b4816b0026005400b822709aa135c28883c9051a312465582290c6e522c6d4898d1bdd51fe035947ea917111c8da846308ce282aa43c4d5079152166fa81a5196132562398a7696030b6c16f8b46931b03741f2898c846301ac645946b03da077c1a586b108be2cfc5808c950a2208c411381710026281c1b482db0a7a359ca428bb2992b1ac4645946b03da117c1a58b01167e01ac70f8a07192a0b6c1148d66992b322c0358e1f290e3252a44c22709ae0a32a43c6b1191651ac0f6845f140e))) (q (q (ReplayFast.packedGroup 6 0x12b4258841318fe2f861eb92528827288c6ca80a904c2223c6138ccb022e365472984ed144634442a384130dea1bf48f3880d19ea15b417a94c8944712b425880a50ab60f32209c033103612c470f8be1187a03746ff83cf08260e4c5114be190362f8471754c98cbe0cf2a45c5bb051536561ea94c8984f0414447881b03de0784717816b17c311246db839716a9287640785d094371a843578c271c5d223e4478a1d143639042568a11137607840f480bf0379286e72084ad143a26ec0f081e91436223c515c2590379223e221888e943739042568a1d137607840f48d95038219a412e8e52911f390472c8be1111e198c12d8e52911f522c6658e41095a28744dd8be1037231fc72c8197103612c4515888f1436044c14c80331a8635cc70c842108e63774a69828b09ae136c1e68089003602943138d111b6e50a41b694d6a9a7390450e84ad13760cd45f0ce41143a396425689bb03c207a46ca81c10cce02fc5084a1d943a332c5f0948b854e39625f0ca1d1996206c14b8d431ae638645f08a23944636da5f0ce41143a332c14b8d431ae638642568be116aa37749a5c47313f935ce25784ad24a92f8640d85db06ba522c7174b55895e12b425883890716135400d83cc944711247174a1d943a390435486a1095a110c33f857d136e282c2488a08943b0cec50e86a90d42110c3414a1d8d521a843428d951c8207840f48ccb037e069c2be89b6937726ec50e8a27092a28aa50ec491092628c240dc4af095a206c6b98b55143a287c720848f144a2f842ed8a2297c31a8425786af0c62288e51182e313d52f6e258841697a303449a54b5583de078440d8b5502d92ed625784ad175a123c5da4bcb859e0a1a5aace4103de12bc0f084ad022e2d540b88bcb092202145c14bcb810a299a5aacd7303de1a8425781e10d5e18dc0b88be105b22c2c5a5c22b059d284e25784b11426287c2028a20951707fc540d2c10971296e25884af13022e142038b76934312bc4c784af0962266c2038ba0933712bc5d749018df21bb240dd4d3095e206c1698b55095e12b45ed84b1179e2f7c0f781e10d9a082c48087770e0a2684065840701c620c4035849102d6045c545481b85a612bc25894df0d92206c5a5820b12021ddc3ba87e5102a266c25684b1095e2f2c35486a10816496ca01859909222f442af8a8106761a1240dc6c905a612bc2c184050b3a206440d87050ef24ab44ba94d926d602a452d54df85a612bc2588bcd16a6267ca6ec6cb0b06081c20494dba5920d52a6cc6c90816496c960d2c10b39535e37c86da903b192440e93b0a9ab12bc25684b117b22f6c2028bca96a31b2c1a74a5b895e07a425692ad16a212449718a5aa9a712bc50f84b114260b4c4f589cd126e288436689010b0e1024964d2c90ee9534610586cd0c7e123c1969421299f4ccc33754cda8e601e29f7c607095e11a49f754cb901e1ff2630cc61253a313aa64c4ad0962531e2a883c4a98b01741c546738d7e19ca9fbc65b03260c6299ac6c10c7e4cd2975c06725d52706949861a937b4fdc53249bb937627044de4cd385d60b3a4d1ccd31345530e02a821e8ec31d8418254c185320a9c74054bf8e4e085aa5ec4c9085505ce2bf84d50a9e15340b98c50a97713b410b52258df64892a31c08f0a8a518aa5cd46f08495296306846aa947193c24254a189d2085aa49c551079152262ad83caa8e313946d7946ba68e085aa34c0dd0169514690a91f2a89f023c05740ed86b603b404586d2a7bf15149b8c5950ad1495e3318496a3e7023c1d651d18a023aa60258372875b15141d64e258a064f1270ac5010a5537a614b82a31d7e3b9414582f5061237147544ddf857e0a226e2c547042e495c9394db98146029418c4db3899e13341f5838d00360f226d0c08f0a8a47441d64d9d8492063c1894d458e6a1ca2650c297194134f6417861a9a634bdc371876e9a5b07f49b84d2781de16c42154d1fa8f21fd2689c14d00e920be3bc882e9a03203c4044cfd8d8e186c67dc82f0ef20d5265bc6c706a90e661cc853e9917472c10f4c5d89ae134429f4c55895210a2628c4f10a7d30b61a4834b28751b761a4834b275d185600b801d010d0f6600b8021018108c61ec9468828f1b740178615028e30b4274823107b60f741e78c511a8a31546968d3d0a8a023c10b87270e5e1cac8f886fb2452347a628d44f1915305e2a388328dbb322ca2786dc95d7023c23983ae8dbb051ca388c8a8c2b051c6458615185a13a462886dd005e085c393872f0e5247bc37891dd196d1b7636e81470462322c57580350066305ca2783df18a9305e0a38c8b0696351461f8ccd00b6524c26b822695d730b436e8aeb09d2322c10b872f0df638541188c8b07be08ac5ff825b182d31460a38c8b28d63142575c6dd185a13a4645946b15d600bc10b87270e5e1ca48f786f123ba317465b8db904a633f265bc501009614a4039840906e5317636e8e0104a63402575caeb028e322c1a4834b09aa136c113801d00b60a346074aeb8dba2bac645822b04a63032575c14719160d241a58d451a2630fc126805b0042522236ec14719162bac65b86dd18ba151ca278cfa98bb30b40a38c8b28d6529c6284aeb828e322ca358aeb18a3513c6934bf9a41615a2575c147185a322c36e94a70a8a513c69646dd9916) (ReplayFast.packedGroup 6 0x198c6624d4389f6350a940c4ad0962026c1e64c938a8a151c6578a231925350e6a1860b189a03fc256803f198a2f84657847325020f7465a859517d212cc6605281895e12b41b48bad176e33042598449196a0e4c6544be1895a12c45f04cbb895e12b42d285a71976495464c4bef896238746f68dcd1b4e16541f28b7c937313944dc471182b21c441a84a9597de2a524a6c951129a10144a94d178cc61742683c02b250134162a394a68c17182c07f84af095a52046828d0719a2381468b8e1d24aa352422082991cbd381625784b10a0614049a14d17895a12c427494831a2e15041e283cf1c0a53561ae897ea7fb008408e4d1786b6479c3f592730b62169417a8d491996397a683cd050c1603fc6838d1727f953260248836a7fb32ec1ad8c8f0a8e13a4a4187eb27fa16c464c5483806613a4a5f53fda4e232d41ad8c8f0a8e13a425684b123ce1fac67a85a105ea0a2c01083cf078d49c62a38267806613a41334d179a0e34142a3860b006603fc274843b079e099c65a4d079a0a345c5ed8d06a4374ff4a504d178c1634141e78d078a8e00cc07f84e91a0e099e133937097df2fbc2488bf49a0f00cc2748df904ce305c2218e0a9a0b182c51194811926288c07f84e9095a12c4682843b078e0f14683801b0a8213541ad862719fe140493887270fd616942218d1c9a0b288c0198d1701fe342ca4184e9079e34142ca921b095a124c24a8be8a90700cc27484ad096249c4397872b0df648a40598089078e0f342a08a2326e20f3c6824d6f89d235baa40cd950c15304e6098216a8a703d408e53e787ca286a9cbc44917114d0e6de929d19e549c601994a0a47b082c366835524324a623a2c35d16f9182e05481e103d21d143058cc5037a48f2647c4af0962140c2808c8f253a32a291eccd701fe1a843578cc10c5e18345f58c3106ba38be53e8491178130c65378491172d2fae2568c30976712b425883e516f1182e3a28beb1766182c21f86a10d5e18bc71784af247a39641ae91b51782045c2488a7ca47b12b45dd835d1cb138be2568e0f08e630c65dd835d1721182e5f58745176610fc07f84af095a394c93884e70c1a182c70784730b4a4d0c717939718622eb491e84ba986312b42588ba307ca36b46188b6ca47b12b49cb82d30fc21fa4387877927ce48f450453e7895a4e5c169811714ee06a41a88b40a72f06841028a77022e2822618c4ad29be0e4c6188df301ba2642717c47301fe12b4258835d16f24e5c6ff8dad0a06537c7178c310a8a38d41ed8df301ba260a9cbc50107ca38bc6f9854507b638d29a1c4ad299149c62568e3b1c4611cca6484af095a118c5c1835d1759394e729860f0c1a35a2729ce3b0c2e35fa5d9c0ff1bce394c5d9860d1ba5394e35086af0c5d2ece6e9843f1b9a394c5d98e59895e12b45c88b9717124f9c248811714dd2ece25783931b3e11245d94e539ba637242598b9706ba2f02720c4af0962140c2808ce5253a367a210d39707cd0db6210836d0da538be1ac934315d538661f28ba29bff12bc2588ceb253a36b26eec2991a55370e14c8cdc9b6f12bc2588cf9253a370a5f5c74501fe375c726808f1b6e03fc72684e70d421abc21f8e130c5e38a43068ca306b212bc25684b11bba11246d8929d29be33b461b80490a561fdc3ff86d30de210845f580749bbb12bc5c48bb386ba2eca6dbcca3000200140158c37087e537c7098e291b6216942249480994712bc25885030a022a0e676929d1b611d1605481e103d2110c6628caf037a1d14668843d198a02a40f081e9037a12b42588cbb08e6096c65181a915062a3453b8a8f080a0f6c65a47458e8a350e21e8cba8e8b151407f8aeb0f2647c43a288031a86324c27291fd0cd2093c6514d4381fe139467a91fd05ea197c334833d1945332e2dd8c7f81ea0a2a61ec1a90165309e01b8086882712bc5c28405170d03fe07f8413087a110c7208e191c5e332c0a68c3d29be36dc2248c2718fe0f5c1ee8ddd1bfe11cca6a4c7f984e0d7407f843d1c3238bc20984431996053461e94df1b6e112472084af03c207a463f81bd034a299a613c0ff087a386471784130886332c0a68c3d29be36dc2248e4109f612bca6994531bfd286e02a850906e503fe20981450d421abc717862f01fe286c1ae927081ff396471786af0d4218bc6138d431bba104c35484af01fe0f3c1ea8e411bfe394c33f84b30cc62f8a07fc145095e03fa6a1ce41095e12b42398d431c3148262398a688dbf1b8436f404f809e1b4a07fc0ff175d309e20986a1095e1abc2568e2f0c5e309c5f58bdc984f12bc256846729052fc602e8626911f48241d7481b8e1a0432209d4e31c32223c72c8c270abe104c6ee881b0d521a8435784ad1c5e18bc720867f08e6198c5f8846317d953962a284730751538e4478e59095e12b46a1d255087e350c14d8ccaa9bf12bc25894dea9c312cc1f28ba4984f309c447c88f103607bc25781e1096210f42218e191c5e05ac2248db729bf01741cb838a984f309c72054d3873a5122613ce591ca6309c1538cca984f104c6ee881b087e386423986a10d5e12b4717862f184e53265db8d1186ba2e32613c4ad08c612cc5dd83db1bfd104e2098e19184e10fc665443b895e12b425883c7078a008426d843a984f12bc25684131c32495414b8d428827)) (q (ReplayFast.packedGroup 6 0x2dc26dec2a3052a3eb26dbc34d249a20926cfcd9f218e0a9c7d74d9f85320a5c7fe4d81a8e601c26bcc5bd051535be1018158910b2214270492983fa081c10189289337118c4cd4d6d8fa61eba6a1c91108ca247a68ecae5019226aa67fc26f055133e62c484e099e7032420593cd24b520c6366883099d7032c204858307d1339e34f86a70cfd3076367862e9767160ca6c49bd83fe06b24d0c2dd05b628ba4cdc6c527c91ede3f4877925591ece1f28ba68e6f12b45c68a69092a2e4a209c6c5040a1edca00436d8f660d5c0f081e9095a12c428f843d08261cdc6398e0f0c1600c408281bd1c5206944cd8bcf192a374c1e38089016629dc539836d0de9266e28f860b1c520694256835d13360f3c9048dd2933726f46f94737887a268470984430f66112428f8c4d1342266c39b81ef095e07840b58c37029a0d744fd499b89f6110c4cd8c4d03de12bc0f08ce7095e12c45d08df9080a2ec24d0c7b3082612bc0f081e9134211245d98443037a2f3c5d78c0b895e12b42488bac979f12bc53a4bb3889212bc0f081e9179e2ecc5edc44303792f3e22484af095a0d745c1849117092ece1ae8a669343104c21e84fb03c207a428f8c6d0c16069408281bd13422ecc209851f087a31b439b860a976704140f781e102d630ac0a6835d1369268608281a503de07844d0816b183a30aa4d0d4d32892302c6f64413887a13ec3d984b10a3e2f845d9841308862f3c4d08dcd17b6534ca708dec97df123c5084bdb8a3e1ecc21e8bb308260daca098bdb0741268627d843d08862f3c6268be1095e12b42248bef29a626846758dc897df110c0f784af03c205ac6798bef184133ce25784ad19d711cc5d64bcf989a07bc25781e11c2611245e78ce7a9a605ac61b8bef829a281a5e7c9a11bf1104e5f084af09620f7c1ee84131bf2384c6eb8e470b2a0f942248bce8827339c1ae836b095e12c45f7844908e62ddc2098dc899cf12bc2568ce708920d745c14ce7895a38746f6859509662fa25d9c7b306d638a45f08dd3087a383c2398bb319ce33a65ed8df297672f846e9835d07ba2eca673c4ad09623862672c0eb01d234da671c5bb0bc1304614b8c1099bb11cca5e8aea937b12c41ae89bd14d52996539835d14c930760a689b6981712cc1ae8a788e6f0a9c14f873719f208bc6bf473798161ecc14b829f054604140f786a1095e0784357851f046a355c690816d0c6e35cc2dd87371ac611246b68c1d073a27ec9f78b88983b35e42578d61096616545ef4c0b853e35a41178cea98071e143974bf1805a51fa3d9c4af095a147c60e8c4d0f6633a492a844119ba0a646db47b38a3e307430587b31806302c01784e90c4e0d6c6718db70b4a339490d854125022fc46cf4ce5983a147c30587b3095e12c494e825d19c636dc2d2835b0a3e307430587b31806302c01784e90c4e33cc90d85410a8a4a046724ce3983a338628f8cd098c300bca504c1d895e12c414f8c61183a0a8c6a14c1d983a0a5c66e822919c613a431384b10b763384294852b0c0e1cdc679859519ce0e4c20c4ce19806302c66cc02f194735bc4004c03a9be34725f8c54b0a8a33fc12b8dbc8c4f147c27e85030a02189c6058bf1180631346518c6105423772651cbf11b01300e28185010c4e302c671829f045e3182313c5030a02189c66e851f052e0a646ee8c4c8c4f370c03585010a0607bc35081e10d5e147c3138c6102e218dc0aa861714060d7450746278a02140c6018627183b0a9c6db4627980616ec15185030a0235cc6748c0301d6370c0a6802d098e13f425784b11bfe4a743138c1d19463384021801d0dd21ecc369828b011a0c2466c4dff8452338a651c5030a0235cc67480eb1b86053401684c709fa12bc258929d0c4e30746708043003a1ba4369828b0612336404a8be11c81300e28085030a3e31346018ca31bbb110c6db4ca3805e38146e184bd098a183410b872d101e345c6514dc38a02140c6ff4cdd895e12c466e4d81845e338a6a1cd81253a338266ecd2b253a3372674c4af096233a494e8da69a3b08ac6714c1d8c4e010c03a4c0b895e12c460e929d1815318625784b11ab24a7466f4c0384be334407f85030a0236dc6e180ff095e12c494e85011bb91ece25784b118c1097e30580ff095e12c43d985030a02318407f87b30a0633442808db7189a095c12f86a903d20c649d782bf054a33823d9c0ff09d2313407a8d7319a2182c2568c031912388c01e82311bce350c67c91b5023a06e4726847304ae35cc711835b0d5207a468e83190a960a2c2d087eb0e461c9c3d98217000a10aa8dac4e9028a05946238e59805e0124a3a4d43895a08c46f38d731c460d6c01e80ff09d203d435481e904320afc12b8db713c24ebc68e83190b42152c0dc822f0fd6047462386e9028a00bca474c038452313430580ff1cb205140b2825d1805313e8e586e8980713a46278c73180618346a14e5984ba3344626860b01fe1a8425786af24fe18bc639860d1cb20d748da527f8c1631e26a1c02f009249fa5d9cdf3176636b266bc6f30f0d2f762248bdc99a3110c6264caf857e0a1a647c4f9007e5102626c60b189a323c12e8cd0991f182c6268c8f17c232ba647cd4301fe13a46478cb50c16313465dc4b119270f7420b4c8f9926323c66b8cbb06b21fbc91485950aca) (q (ReplayFast.packedGroup 6 0x12ec90c92d28b2f1b2c2cb55bf829a3ed2aded2c725ad56ee535846913694cde31f817b092611f2420d33b10824cdaadcc9a1161d56de3a88cfeab03188427049c18d8a2702a73c6c508c6539c4cd475b83c607ac05391bc8eab1d54940424d8d6a1acc2aa824d2b0202740fa4343868617a416c826f107e1d6c3b495b5a50256ce0e68304a56706249715277864e2c5a30ec5cb0c3a4f724b5d2b324ed1876417861c928f20bca78494580aa0882388c4670e211d864a28947065225aa25bc2e508d212da3aac7610ea92986192832714c11c363868800928b0c8c1978944ab63172c35d820705c65084ad7c82f27c956b61518fe8ab5743fc3069102ab5343ec8bd860f22ed569e2a6857e94bb123c52e4ab7956e0c9c54f55a59f6a0a5c84255a3841612eaad0c57909c1540e17289e6a7a74f4c4bd82e5125d4f4e17082e3127d2a6e16a8a9a92d325a4a81897a92d30b8c9e9496788162d12496c969125a0b9c16f896692d325ec49f82db12d1567e35f83e8aa7b1ab4a9e8cf895bb119456e559d88d2119c56c49a3828a268aacdc37d00d151960099464aaff3bc4abf90faa60b1a9c34f9304ab3300cc78f54bb806652eaacbc325162956567fa82972181564e12480a6ab030284ac0559184de2c12ac7c4911681563614a90b4ab17425c14c913a856f049415b4be58646293a510cbe52b162884516558b88d2119c5ef4a2188c62882ac4c5130721561e2dd8288ab0b1b143638b5caa47277c16e89f0a87b548ca1e5583886611724d9c20b03fe08144d9554b8952552aac0c555049955fe0a58fe2aafb4eb49f4557b89ea54faabcc01f0036004c11191bf00d14fc6353869f0bae1a025adca6109222d6a9f4d3e927e10a0609e828094ab0c7c195832d14a955de4f781f914bd1c460938710aaeb0b8c57e557388c62af2ab8c4631661554e5a28b43080a2cf29b7c1fd06564dbcaa955658d6a1a9c359869f2ac955be2a983c8aadb026404b81f4aad703f41858284aad301841c6556784de4e82ab2c515044d558e5cd8463170d55860a0953705a1557e307918eaabb084c10a88e129f22312aadd505116555660bd81d6aaaf1e6c3bb5555803e0e32aa9c1fd06560d42aa8c209080e12ea2c6c4d709b61632aa7c5e1235112de35f810b092a12da69ec2e727ba172c69e554d88621172aa5c5e7283d55260f1856eaa8f10f422c554586f21162aa1c43507661212aa0c03d023954161088215059512de0fc84b70fc21f7c38792472a0a0562a9fc50b0a7d1b5601786d518c154f61bc953299f3162c67c553b886a4822388c20302160cac388553988ba116409f838caa6f08542e184e0aa6b1a7c356853d0c6d011602280728d17470422f46218862499a30ec6210d161872a99c43108b154c60ff894686071904181461b9052208430d54e985ce53a230dc5cb0c35535ea6b80b2903b129c40e552f8d8a12eaa96c021003a035aa95c14105a14fee36285cb092a4cec19893faaa531a7c356862e903b0d1440e47198e3212e230dc66d0d1e186a339c8210ce5549e0858158aa4b01741fd54f5a9ea2e52a91c2e705b62c4a3bdc495065e1deaa90c1e305a1547e09292808daf18e436b44538bce114aa8ec6c90975546e2348b38a99b00bca66538fa71e0562a8cc6690cca44622d1c5a30fd5545e0178c6100961b52a8ac141059d322e6458726aa2700bc0198e788b5f16bc3f554c38a12530a807cf8d052e403a85dcfef052e42eaa7bc0fd29ed544619788168f971f2c3b8550f879e122aa86c033244a387aa85c033244a02c2a84ce93052e3af274bc2971d2d5306a608e95052e3afa75dcebb1d211e263c483aeaa0f00d410b4ebb852e3aeaa82c1cd03591c4e35f871297cb2fcc519846517c9540e16c8966aa0327c41728b62a9ff00ec04354fd80b21182a7dcbc508c62ec2a7cc19306352d3e5a7840716b927062e589c1097553de185828aa9eb11a45cd54f3840a11a42f481250d8a12ec3f0870f0eae20a494081590536186aa78c6bb0b96186aa77c6c5040a11a425d473f8c7e1fc210fc73f043d53b639c87850dd54d161059344a9c70054a7154eba3de0dd2a74c20329d14aa695484baa9d311a49a25299a3d204723bdd29924321dea9a2c6cd268a1dea05ac60f232902c605a80030161539e94984ba902720a440954bd8ea652f2a71c01b010d538602e838ca97b209c30d54a78306040a6c0c02f1b014a961ac92a4a403119c900475989521d6223fc32d08fd488610292209b6f081c6db5491806651c2a41c08d1879345e2758d1698c713946315469805651a29b8c4e526e14fae24793eaa9031614a48484783b6211a984c6cb26114c4610393108e270c9c3894e058a163812679c20919e5104e2318412a8f300cc10b4daf89ca36ba9efc4e527bd4cf61a39478a627081c99e4ddd84124c4a09ec13d1bb9334e09a8cd2a88700fca2154098652502297bc1fd25ed4cee0ff933a8ef71b343bd51bb895a46eaa3fc187063551ce2a38244a8970edc06983faa75b180c9d654418a16143435b540189ea512a9a1c4f524054a062f482ba87d312e43cc83e8a4ff10bc904521b971a260c2038b78a413062424451b59d860a7c7434e4180ca0e2a70cc1e303b606f21e6c553079938162a684f109c137fe03081f49bbb088c1674dc38816) (ReplayFast.packedGroup 6 0x47bc8f8945b2cae36ec6f082a70532333c6a3804101ea53dc8ff836107ea55a23d3c4ab094a165420687a10f4e20143ff85690ad6130c2e58524893b13e427a842d1ca2376c63e8365093a38fc6b68e17087e0d8466481a514c512767288e3f032e00cc25384a50cc612743ec86fd28520a94687824f1b25376e27a84f91ca2138c216923907ae38fc6ed8663075259be8f8880323f948e627a84f91ca2138c2169239032e38fc25384a50cc612743ea880904a215b42a38d0ea47300fc27a84f91ca210b425584a70182022404d8ddb0a8a0ec48f88803247209646c954a589521294a52566d8a8e4b92b35c4ab094a165420687a52cd31f5492b566784ba31c2b2bc4ab094e595a68ac2511a2959961538cceac8300dcb2056638b4a129c25484249adb129c25485a524ae35b42125257894e129492b56618136009ab2fd1ef06e159763709648aca712a4252814d08da5924b23c7ab0f7d35f6a3796488f531f143c1442d8f5235f4216829f19a9489e04b809b07f91ea63d49226875312ac25385450751489e11b8e57244e311425584a5081a103c2ca96528f531ea41148cf68f531ea4379842d19aa489c622802d009201d40a68e38a44f597cb2e879f23de1e9c3ff87a1100a00ec2168cd528b637041cb96471cba1654272852900760e5cb238e5d09ca489aa2dc4ab0952516ab2ed65d2cbf08ec72b565d894a12ac206803b085a335425485951cba591c1cb8dc10a020dbc3c3873109d2541ab2dc2591b3159663e2846cacaf023c1d55655a3ae5922b27c72d042d592625384a901d6109ab23c4ab094e129427c8c8f06d2321c1ea8e4b1bca06940478499075634468f887d0885b592472b8d111bca10b43cf84ab094a103cb23964f2ca7397406e965184ba321ab27ce391a22379425584a70a8a0ea43c786e1085a1f443df80410952129421f846d1c9638840a28499084e065c072811cac9334446f2842d0f7e1e7c39384ab0952129471c846b081a148c2ca8e5d04ba51e4643442d8956129c25491f10f560ea41d584c9001e10b421f8e2081ef03dc0135643a3de50da688c4a7094a10fcb21940f1a225912b23c2391889591625384a5176d590e21f8e212c923974b2383d7190e591425584a5081e103406e85952c863112b22c79f0f565912b23ce5d0082591c1b484f51cae59362ca8b70ac8f10fc72e964d0f5a591ab26c4ab095212943bf87a1081a165472b9401072a31146e0964b80960dc2b24ce4b094e12a427c855107aa10fc710943f084a349c2d08d4f042a1384b24940f2c8d592625384a9078a2eb41c185ff08b1591eb228e20a87f129c25287af0fa650fc24b5645894e12a421384251a4e03942d0828b1a9d590e11c8e56ac83026c060563f809201d2b1ed1e70126091c0be86d2ac7713e41ed8368ac73185c2975637803a088c14256358a8a0eba8fcc03b23f158ce0158072ac631e1cb17c73118c158b68e593c4ac571b2425c45678cca13ac2b355f381a257ca5b4c97d16de101c5b456298ba6176467c5627869617e435b5489814a522279ec2991e7956be2ff845e8b7f16f414341078bf61adc2df846080e3041c03845b58b6e16d435b5543840e1b1cad78354a57b194caa14d6981a24af26b3cd691ace07d28f5c7730eee1ee43f284532aa252ac8f587daac4b17d42f984e0ab4315ccad056238b0610242cd5617840e585ab10c5e708ce187ab0fc2ef25fd58762fb862eac3717dcb0cc379108a07ac1ff5617a816038a229c12708ce114ab09c5312c25583e364960e99f71b141718cfb1335585611c8634ac2714dc92156118d9e19fab07c209081612eab06c2e72559487e90f908a80f30b549d3407780f2000403b560b8a2e1adab01d4410a7d5076a0e9602ac1349940de5607840e5792b02c20706a5336ea5d8cdb2851580e59d831f164157ce2c3934f2be609aa0a8c4ab068e161c0a8826aac03502c07055ff826a05a297cc20725f2037aafec50f0a7d555626c95548eab045c0df4061871e01841fe41c98392071c3aa55b38ee61dbc3ab875f2b660aeaafdc5db0d0d57e611482d0abef176c60e55f597a24d3caf9c79b0e9557c61b680fea60f1b2c983834e95171b24545558589f20f6c2bf4b658d921afc5b24bf594be2d842498b5897d32fa45fa8493152155362fd954caa771b0cac2551f85be547aa99c5fb2a654c6e2c3931aaa2b194ca9d46218bf61882a7ec6032a291f3e32b87ce9bd300cc6f44421895610820b9c4f102e538be02e94fc9a872e545c7849114d92eee28984e0910f38bc5dd4885910a350c4454885910a221c233890c910b11a42318884aac3558490655ef86f24eb2af6c1e3091157ae3619200abd327a42328b3e961704940938b0aabcf4b0cae6d5cd16bd4b0e36492c30b35578eaf195ceabcb4b5caf1d2c72b8d26fe04a89bea53f4a7ca4955e180aa474aaefc4e9233557760248d80abaf0c84aeb4a818d922a02920c3f32481576e277950caaef24a4abb55d985ce282a964c6cb25924b62aebc1791a595756891913322864514a488f58aaef26ccabb55d38416080c4ff55b98416080c44349a1934256e417389dc937b05ec24889bcaba313a4a8655cf8d960d52ae6cb5308ce27baae5c45f27d1572616e82e713b5571e365859aab8b1b2496255c388d22cd2ae0c20b0d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec252822f0956118448484a9179a129c5e98d1586c638fa216c20d02d5103e217848687ef08bc25584a516f508be117939108060a6c2528b6f080608bc9c9822f094e12a4252840317b20a6c5c6422fa722129c25283f7081e4e441178403085a16e4694442da7220fdc25384a508c210b448a840319f20ffc0f58bb7076a2db6ad784e0885b129425383f7122a4e44117840308c210b468a83f90b7233e2230c4fb045d10b625283f7094e4e44207c37917190fde9c8840307ee10bc5b643f7a7220ecc20781e507ee4e94216440f87664e44201840f0d4e11841ff440f87664e442528403085e12240f1840f07fe0de45b75391894a12a42538bd9045e100c9c483b3087a2db29c4c4a9094a2eba91cc4f70afd38b63df84e1077a122a6bbc3791a51351e2db85b9241133be0c9865b062d159e41e877906a512062fb8844885b07c40f584a308061adc216846186f235da216c46109020fe21fad1d72cad0d7e27b8d4685371a7c34e9618845f48e41fa856706be12a42528403045e0a6c1bc837d121a10dc21a8363004e33e41df80d307f90a6e25484a5085e243421b843506c633e468783ff077e241a117c4a9094a100c91c83f506be0a6c2b3842d045e33bc1ca8d2906ba2eba677c4a9094a38b41d08c3b1c2e594c1bc837d06f6332448687bf00822db424483bf1c8908be25484a5072e0e7c7168db51c2e598c3d6877f0f821bac2358cef0c2208bc6b8523987ea159c1af84ab095212945e68909247210bc1b18e3f06fe4c5e3df8484a47312ac252890909522f341fa856706be10bc1b18e3f07020dfc3df8489014639160c680269c7f10bca9993e308b61a942ff81e3238213841e1848c87eb12ac25283f516f5365e1dc848487eb159c1fa842f1b2d08ee34f953f047618ca6cbc4a9094a2e121fac567095212941fa8d9707662eba6cbc40316da159a1fac567080634a41fa86ad0d4e0fcca08845c87eb100c1fa856703d60ff41d98d77894a2dba1fac4031a520e0c2b3835f094a117435285fb07ea0ff41de88ef09c10fd60f283f5091934a622d845903d61ab41ff46718ce20d422b3c4a7094a2e3425284a7122a12ac5e984a917b20d7c20185672a7a0ffc0f58bb72b5e211435685fb07f20ed42704d1587f20fec35681eb08c1343e1fc83fb0d4e4e225b6c485090e1a9c9c847c383264c5a3dfc6530cae13823dad46f06e11e9e39894ba8f4754fc29f850f07fd103e35683f308c10a6e216829b0b2a12ac25484a5081e35dc6b68e0d0c1a10343d1846a881f0a6c2ca840f085a183427394a50f8a1ff4297440f887e32fc153842c85370a6c21684a7094a103c3d383df07aa31c47138dd12cae1e3c37087d50932598c0d28e0d087e32fa207c29b081e10b4a5287bf0f8647c43d587d32cc6386c3cf8c8307ae37841d88d148f3f129c2528e45087e12640d28cce881f10b425384a507be0f54a5287bf0f8647c43d587d32cc6103cb2b8dd51b96126421f81a51959103e3cf8c6485371e9c2079667085a1ed41af9449072e00ec25584a7080652943df91ef1c7e516c21f8c5f194e0a6c69482150202170c5b68d0f1bb52db667c83f907fe026c483c0d5004d1ed61af842d0f6a52943df87ab2cc6241c2228c6b1c7e01043fc85671b1e2db41be837906f6365c27086532466121407980a3004d2db66ed923f090a121c35281e308b9241e21687b5294a1efc8f7945b0a3e0d7c201843f120e2db462f4907807e480c1d089070ace10dc21a842f1bb60df467c9227004d376e25584a9094a2f32483c4ab094e365c1bc842f120d365e25484a512191ed628f835f085a100c6388c2f24060e843da843f16d91ed670696632c5e1ed2207c7a7081e365c6ed4e3fa3de1eaca2d96631b49376e25384a5088a2edc25484a5085e2eba6cbc35f28920e5c216843f1aee59146c7943f2cc636947068cf1a8b61ea4a52440f8f4e0d7c21684ab094a33c421f8d772c8a363ca1f96631852383406e94a5081e1e8e3d187c29b1f153c2a884849aef389c70894a51a23591cb314cf199e22db625484a5088a2db46888bae9a8f15442704d118956129c1bc8d0f885e2e8a5b6c4a709522db2678c51f06be129c254840307421fe45b684448f4f38cc21684a9094a183423587bf0f56598c70d843f2cc91e7e1d8825318a50ec625584a7012a152c1d845678956129c25484a517b20de45e944e39b960ea43c796691c2112761d48d1124ad0d7e271842d093a1e7c3d3856706bd2ff601f80c08acf1654b358c610e561ca491491dd0a52130c12c85671b1d0d7e216849d17fa127421687a70b2a33c4252835f172933c624e842d0c1a1e9c2ca84f5095612a42018b7117622e9c5e295292c352ff63d3859517fa516c8f787f71b5d2ff62528c2f1b560e5c5ca47d98f8a1ff23d3c4f909a2138c719860d294a1f143fe82a7199e0a64150852b1a8e35dc28189e1057e33c23d2c4a7094a12623cfc4f909c61e7c3d285951906065c7229479094e129439787d709311e963cf819709f2138c25584a7094a10343d287d50f4e1264722479f8fb213e464184a709520d841b2879f0f56598c6358b6d96d610bc5b6479f8b2a12ac252879f08191f6627c84e30f4e12ac25282a11aee1f643cf840f01ba08d462047d989f20a846bb82a51b2e2ff426884cd0946) (ReplayFast.packedGroup 6 0x4bb43cb87e6ac5f04dc22d562b83c6076c0df5321a6d64c845e85621a91620e407e856ea6f30bbc9bc53b5841a4ed2b0fd103053a44ea950c3352541564e28b860328b154460c795928e3307fc2488718a5f712540ff92fa871b0f3c1c64673892a544419786730ee158662a6854f0d6d12de19884b6aac30dfc3019560abdb0a8414e9146ab6f15ec2ba84e0ab6b1a6c2e255598bf25032a46c4cf2919277e4ef82d72ab156be09d949eab0717dcac145d98d5a1a7c31b43c181a60f022e9c5d30bb2138205ac0b5232155a62058712aab30b544f84b1b86622c6a4efc9df05c22bcaa97c1b92a8154ae5a18463167d0f061e083fc9433101c50c54dd90724872a5cc137293f17dc22e548783fe124425c54618f92073c23e545d979a5872a21c2092a5d4ffe301952aa743527c67a537d864e09bc9d893ff27414dce0aa948ea6a30124a30442380960d6c8f786d3084650da9a3d4b9286d4c8e28d8229243a089a960d6590f05335e66b948e871b36cc1f5836900260054a43838ca5030e6c20d47b5809611243da8426a39f58c47d3c3e323a138c614c82a5054e3e9a6c4cd89052e0a8c8504d899fb20a547d943e7819607f41a084ab2b9e53743bb955907cd34e62fc961e87cf1dd440a87770f361c1436582072c46160c06584e507ce03842a280ab0ada473cb1a471b824a1c6ca8f4d0986424b620d7c179065206ba65ec1ff092258ac9b9847c98df32f46c48c6f1a7200cc9608d09011a517494094bb1c614b0665e824f1b114a0665e92809a7332f46c48d3904b638c269cccbd1b1234e4637c25918dd34e62768349197a36240cb833d1a72197c6e7c56d0f4e203269cc3490a8e1514684898d1b9d32f669c82a31979293652a8a61149934e61a4834b275e0a5469c52bf832e02ca940c25b1b114966b368216a3f31ddc3cd84090b06032c99180cb08121ddc3ba8705102a0384b1180a90abe0f828f5c26f2109393625793509c8f13442bf4e29881257920c6c18d086e121a709d43d146503de01c80f69bf30d14092871e8cd7077c0f6816a8b9317242b1866a9a5b1b040bd84931a59375e06592bf19d51a3e347830483930c9c0e44db184ba070269fc5851a171b24b07840b258133b646c8026998b22040134cbb85c60b845074c7984064df261bc55107952ff64f482d715dd2fe6299853909c12f86109826095071374269857e94b713341c74a2389aa133c29f4a138bf20b3240bc08502dd200667a91e70e4e52ea3d9c4ed17f252ea3a9c5030a511d3e10182071275056e234877310521ee438782e7041648643628453024e58844cd815b09ce012c8f547458a8e15b2386c08d0da508ce3a280ff09d208cc386874f1bf2165412e8e468e9f32ec1194745846612c43c88df90e9e36c43a28c37073e25fa3a7c4af09620e541c4474584662f846eb87911bf20f94258874f0e8a1eca3a7c23317c2375c3c88df907ca12c43a9874f06ba2dea3a7c2330f2237e43a7840b299208b4676475384661e446fc8be11bae0f94258924f17491d3e11987911bf207bc0f084ed09de391c7268c8f288610f42218395186e384c7148cc502d636c4224814d14251c3631385290fee20048f78731042e31840008035186e3314a6f843f1b62384c1ba84491c5110ee07a8197023908ce21d8c3718f212b425894df1b6208cc6eb8d951c8e52ec39491dd0e1a50041e280ff099e36bca698df88e1b31e41198dd71b2a391ca5d872b2452288c685854709da10ec61b83cf0ad237e42ca823901fd08ce21d8c3729be36c425784b1046613b427784e91c8e393407f91f9087a0e7c6fc8e131c520f942248b76846731e4047843b186e00cc10b870d04660a9c726470da9be36c42588cc50c1610fc1cf8e291c26112452d84191bf108ce39794df1b620d5c3a9870d0022015411995f0887731e45fe8e4d09de1d3c40b8dd70066085c39786fb0e4e288c68584ad09622a0c1e2843b078e15042678e13002a49641ad83691bf21fac1cd862701fd2a0e5118d0b079e543406e8df8902f2ff472684ef18f2023c1ac8a83006612c410b87270e5e1b4c37d870d0c1602bc06e88171bf12ff65fe8a83895e12c4024804b1505322e224943697fb31e46458dd71446342c046843d1c260d6c5fe4c8b98f20d640478bfd97fa1c343a94bfd806612c400886db0e5e1be463080af01ba37e407f881787361062119c23319d91d4e2218cc48e1b03ac074870c8e9f169c2d2870d9a7e35cc709461b8d820b8c40b87730c361dc227fc5a5085512fe27c944c848b0f5c5fe421f89fe12fc25e821f048913fe10b82b90e4e130c8f38244868713a463093471c290ae6645821683930b6413785e90c821aec2e587530e9e209c41a8cff0c3219b427281c90ec60c140e883430b1e13fc01a8c128393172c32086bb04de0b643a988350cda19bc2f488270c3213943a78cff006a56cc0e488170eae0ae4a8f92810a06075409483430b1e2d7424a810d0e1a14a20e4c2d904de07223a9c7530ebe56d2a99d5b70ec54866b0792192b9d4e46064936497a717dc22c4bcd8bba175427043898a1e0e22230c5b924cd0fde21795ed279108be230822f0956129c2528bd3121212a45e6939107ee0dfc3df8381085e0d8ca1fc4891c8b064472254118f7e12229d2c0372cc14e4625584a5045e)) (q (ReplayFast.packedGroup 6 0x84441e88b327fe5af417588df11ce21fc25485e7024e467241ec12d038e2394456886901920ac411b8235107a22541988913118a064c4708493256a238a489c2b110a622b41a38215039209bcb7188e71a4a1d9c17881d7024a21fa41ec6bd0562214c456821504260244b7288c504c20c9c137855f2dc63ab479b876501ba2054a1141c790d25a74100889510fe024417582f1118a22cc0e488e6825b22b41a3821504225b7c489812d10d2239446f80c90b0a1af4aa784a92cea22cc2f8812f038e0ac48ce82b38412238a158c63b0c7e1904aae41c78d7a22b42c28215042605d418988c50c8205e49d3889505ae5b94971887e825b244c19686c12dbe085410891a92a9e171cb3a8d55038e04b416a91eb069e355c3bb876f05620acc0fe82070406078c0f2886310ce4ed4430412d8d8222b41a3886510a222fc45c80c9040e58142c287770ede1dc40eb924b104204b492f8825202e20f404888b0a02f1d7c2c28641060a507c121866d0ac649ea0e3c211042a553cb3a8d552352171c489832d0d825b7c00f80230426071c0ba835306261dbc3b88821056622c432081790cda22442af8261017e5a6a159c21504260c4c8d486c1115a0d1c10882d523d6421480b90632b4a099415984410fe218ec31f84891199244eb6f88ad068e0854108821311d2249443d89132a9e032410384a92cea230c16a812f2b9e1dcc3bb875703ae559c0ba831311a95b7e10a821104264ffcb768d552dbe05d418996e71186235418f91eaadcf0854109821127fe5bb46aa96df02ea0c4c0e388ad0d820cb41a9876f2496553cb738865116222fc92f82fb0302421445d82e1085e52e443e56e7842a46a436088ad068e0094108821300320b54842901720c6569413282b308821fc4a5c96f30239355610a96e7065a34941478d54adcf129449056dfadda085410893ff115a0d1c10996df124a21ec46185850d96081c16a95cf0eee1dbcb7582b10fe20c7c31d831511a95b7eb76821504224ffc4568347065a5b7c0fe92f70eee1dc441091a92a9e171c2fb96bf0562219445d80c92792047c0eb42b1915a0d1c10a821104260b54842901720c60ac413181d6adbf5bb4196821523525bb410a821127fe22b41a396df10c62244b7380c9040e0b543bb81d7210a0ac480b56df8b8e1b0410a821127fe084c04896f10ede1dc43af88212de619b42af8261017e5b7c182826f116d5bce31d863f0c8249fc46656f1a5a6581443a56ed91d221a4472954f0bee5bb444a8091118a238c19396e52dde190495a56ef891e23848db93c8addb085410893ff1166009400c819706625bb409b887f023a0b5cad256ed866208548d493c908ba238422084932b4a426c1488fd2add71dbc9258777068e032410388252dd30ad40eb56e78d82581497b8862907b230cb73883d11215b9e44888b12d7e064c45d56e5817e2362b6dc3052db60c1ab71c8ad042a0844109826f20b2401c84e83051d5a090c10d8c61005e58f439351eb85aa47aaaa7c4df042a134caa756bd842a0844b5e4d85845e3612adcd5b911c6081443f56e1841a1d52b6fc893017e231aa90c2150422084c18a83130d4a548295ac8ad04264ad467996dd8abe02a413056db848649eab6cc5db0c69212e364858310964daab5dc2112d755b5e1a282150422084c84b906f204e0bec17ec2fd05620acc8ce56d5840e536ab69c8e310fe119446f56d18196585ab65d6cb10e95b3e205840912115b366ee92cf2d97101443756c9892a4b3a2cbc597258e2d42a3fc215042651fab63c2072b9d38a61038e28ad8b453414c909aad8708541098337252d22be12d867e915b22bc1ae88acad83100c1f0483d907a1de497b56bf892659dab5ec2ed2ce9024610a8213066a0242b5dc2f10a7a08f25f0c57d017e2f82b50c21505323e92347c68f0575064e0c996a0ad731b1cb0b4ba997822ea42028bc4a317110c21f918aac27176c352961318395ade10584050b06536ab5ad08f2126183484556b381364c3ab58cb9914d6124c5c64339867206fab57c5032d5b13a429545f58bea1472a67c6c1299e0d3ab55c32d14fd5aa624a8830ad4f093c18d55e18a125782b52cf57226a06947e656a383fe07f40fd8976ad430854109865b06355a7e21794b8ad3b07f40fd8868ad37009400c8ced11f2231c482941b116d03de0f580d301aa05c407b816ca9b71b2ca6d4af588162bd23dbc6cd0f6d5a662ce82190a3e08f2b4bc40108315a4e2c29692a55f032c20392af2aa15a563538682ad2708641354d31868205ec69856918bf20b3ab47c25117ad5a3635286828daf1b5c03a568b8406573ab44c40b0b351ede3db95a2a5530814954568784160b8ca7356858676420612e81c2a0bb417414c90809a3f082495745878b0e347ab41c65f0bc138a62c18e289a5b0cbc69656818802105ab3fc1e302d959f693a844901de16c4b23d647085159ee1788816acf31b2c2ce536da6da5812b3bc63f0d8219bab3ac5f9059502460c38312809f0244027567382ca021ab38c2a505463fcab35c2ed051159a69078484accf0bbc14442ff805e13b417f5261a3ce4982b32c6a50d3618ca4a2c509128959860649659841203829e6c0a901c13cf610493cd097138c6104840b258536267188d888e3b04941a2871d27811f9e79e8f748f2f) (q (ReplayFast.packedGroup 6 0x157c8e193cd04c1033e14a8f7e819b033c44a80cd042a084c0969297064a2312074d29510fd033e0668215042604b494b80cf063e224a067c32b019b072c09580cd11661b3409688ad042622fc45b857d04c202a4432840b2621033609582ad04ee0854109812d252e06ac44986db118a0854109812d252e22b4066826311a21b3410a8213025a4a5c463857d04c202a44138866819b0854109812d252e22b496982af0eee231c0e780c9019e033438b80e88db70854109812d252e22b42c288d08357085410881ab04de401a157d2d3249a09aa0d5c277115a0904121812b055a1294096865f068e08541328263043a06ac3a386cd25a61dbc15786db02f20c042be884f0fe2427c2f684ed0e790abe9698777042a22b410d82ad094a04b41a381d7024a04a41579085109a15f412e8f37046e08d4019909d1d5a318439388550da5213610a909f09da084c13080a90d9a08d47568d8105fe209e205930c8e8f0ab42528213025a21a447286c908165b5c46c857d07ba09820d5c8ad04c60994252834705f606ac17e42ad841607fc44a41ab8d9a1b24472412b839622f413b88ad042a084c0969297119e090445182ad02f2216c456834711c621d4b51891d1a120324a0c8777045e1c5c38281d70356037c092812b025200b436b42ad825a084c05482610afa23f20e5c1cb11c6228c47e821504224ffc48684a903fa084c0969297119e05e4456857d10ea032415687772c0a0d3436382d32cea247a156c12d115a0d1c10a821103ae047c15641cb842a084c0969297039605d432386db0afa098405492d30eee1c143a3889310c606049b588a125ce22723a3c175042a084c096929702f205ec43388cd26d64b9c46446db842a084c0969297118e05e444c4647918a05e444a41cb915a191c0648869115a191c0648863115a09dc32392d30eee1c5c13180cd019e03240e580e9115a032443640e984220854803812d0cbe084c2be8261206202a42a384ed035621342b680e9006a48a436d4647825a191c2be855f11b2226445688ff2612102c4364647ad7a129410a821127fe04b4456834726ae1a1c16882cb19a6171c08f82d32b721b8c3b7882725a6237c4cd88e6855b4d5c16842778e8e09dc47188a3115a21d448e925f249a342213bc747115a084c13b8869112a239406481fb0d92497c205874b24961c1440880e12dba508a13bc8ad0426082c13b8863114a03242c2925f08161d2c925870510220384b6e95c684ef04b445682150422084c190817920024164969876f24961d7c18386910c8e191413480c9019e0334426827720c621b4156857d10ca4d5c1654747842a084c0969297115a224c46788c503fe219c06488d10b0a497c205874b107a1f9438292d324b606a407042778426085482c8211200208dc11a90731d42140c274802f0e461fb4008873504ee4f1234bc5850d92497c3a39688838f1a5c24a81c68d2f228424788a2838f124c48a412d915a04b416981c711d2249443d85850d96081c1aa883d081624820e3c12d038e1a5c0fe82070406218c430809105d60bc44338865039221e234bc1c70d8204b4169821504260d5434b863b0d22190418a88d110ce20f4444c40b119d1a5e0e386c1025a0b4c1aa876f046e08d4456834709be134c34b82eb05e20cb42f088891a4a232c48988789a4b22b410882130b0a248c2e5907504ca40ca465c76f0d8222b41a388cb1246244e2f485cb1b321fc2465c76f0d8222b41a3883d045e1fc4b7585e90be2244c48848898ee220843b786c1115a351445f88c10b0a20f42e5866d0b2a454234bc1c70d8204b416983550ede22b446586971a8a22242c282d31aae0d52444c8891a4a22fa6abc8ad01921dbc3bb8347042a084441e822f08161fc40eb85e3023e0b4445e4d45915a0854108887710ca16149ff95212d7a21c4433954b10f11a5e0e386c1025a0b4c1aa88cb0eee1a5c6a28861109a1dbc3af87770e2e071c0968237046a0cb4b7188670326024443988631aab124c9e04d4586aa1dbc45683471a8a20f411796eb0fe1351645680c906aa1ddc1a38889024a075c252891c8d2f22b41a386970b0a21dc44480c9024a075a465c76f0ebe071c0968237046a22b410a821302ea0c4c465858511a221dc42e888906463494b7188be9a4b085410893ff2d7a243c49184672b61232e10a821302ea0c4c0e881cf0ee220843b7924b038e1b040968237046a22b41a3826b04d21fc42838d55119617c42f3832d11620bec75693c51a8a3492458c8b12d7a234a692c6c1005e085c19684ed0b9e19b2465c76f2496073c4568269042a084c0ba831310e2232c4878d25107935563b78215042605d4189875f04224ffc6ab884d10ce35544324d57842a08449ff876f115a0d1c36081d10fe2084c0ba83130ebe244c45f88d110ba355619196e292271dbc92581cf115a09a441e84090816244a692c32305f63ab484e80dd0b2a3cdc12e909e9227085410893ff042605d418988ef1212233c45e837906460bec2f490951d5a0d0c84e483d8eea20543bb8705115a084cae396dd2625071e09688ad068e0854109886911ca0ac42c286bd038e20f40e88175062623140bc88952dca09842af88e3081607049b192c5258608342f196ef2da520f609681c711ca1af4456858510d203241588347042a) (ReplayFast.packedGroup 6 0x161492f93210e96492c3f287051022521c07194230b3a00ac27294a88b370dac4568585068e085410894810b364d8c40c85e308964cf408f82b5856a0b4422f88b8893f082445680c90d9212942c2834726d64d9437f844d24961fc413582b50a59066e42d90950e3223749668109115a1b242c2819b0e96206492f94230b3a139442b419b915a237410480c90e0a038407186c90fca12e4b0784a5068e4b34675808f10ea11340eb819b093e1f448f8963528ae1a5a43ac0c90b0a21d4408924b24be09aca2b91db0dd521d62c294230b3a58d48ed943690b7216c434486f885e116a42dc71910f621bc08488ad212a1614066831d2d9a4b4c10595e50eee1dbc3ba879b249620549a78bd117c2139484f88630922215ea2b91f123a91c6684a81090d9212944568585019a0c741a3871910de21a4b6695c125a6082caf2848f0cc21ddc3b788730fe21e6c2f1931b06d6112c9f188708e33425408486c9115a1614066831d0192082442b87190b36571457a93eb10322044382879b2496038c01588ad1ad2237238cc8dd115a032442d84951bd2161499d87dd249609ac024875f04121b243f28563094a033418e834707d20d5c15887f50e3205e4b6d485b915a161406486c911ba216c96f88ad01921614104885b0e9609ac92f85610ac61b24252888f0f3a1c1c07180e10092214c43a488f915a03242c2885b0e9609ac92f85610ac61b242528347259a33ac1ac809500aa223c43a936b19e61bfc24786610fe24e1c2f685eb0a59223e456874b24be4b3404a83590192161413585030ac2158c36484a5068e37a4247866128ae4e1c3fa878b0bca477a43ac767019a0c74456834700564e84a1486410dea1fd4b1e96da90b7158410487e50e0a1e6ca0180e301c200ac966808f111d1e5e2b185850412032436484a5068e1ddc3b787e50e0a492cb0784b901c6038492f826b0cc200ac04685030f2e1fc242bc8ad212a161408480c90d921294066831d068e4c64b0394192d9a570496982af0ac619843bb876f0eea1fc4382924b102a141c3e6925f17c200ac04687978c124cba084c8ad212a1614066831d068e042443a80c90f2e242442d88e3124212ac36596072832081cb0285610eee1dbc382879b24961f349668ceb24be09ac480802b0092023c84280b303ae58f437a4797821234940664743867621ea084c10910e9141623385e705ca53c2084c8ad019242542c280cd063a0844084865f11c64b2436596072832581428f84e5015a1ddc3b7870524961f3492f826b00d601243a28503047a200c4058805038f472c37891dd04420aac295943900e904260848197067a0332084c1092d862482084d0950d7a064c17a88ad0b0a033418e83472d3a0424437887310d212ac068817b0c7e124c99a83530f2e158c3bb876f0eda1e6c92587f125764c6c5e885050e8504260c98197038e0bd408488e28e8716a49524109915a032435e8585019a0c74b0394192c0a158405580ad0eee1dbc38b87050f36492c08487cd24be09ac02492730e8600441ab8ceb10ad1c66066831d118a064cb6188e111d205ec35f87189237064cb61891a8e3346e415387189ad34d3c98d8bd11ad2515c3c9878b0de61dfca4784650dd5427e19d80cca12b23fc1ae88f0a10b049c092852ca0eb5b3cb655063a37a05aa6ffc0651bfd19b635e85cb05c619b49998b50a0b30b8cb6a5001a6ce06f2756c1cf03a61a3a118c2310796155c3424e09841a4a1c0dd4e038fd21de4b064dfdaa664ec26fbc1892dc137c605d80b7238137ae2179549279137a620582092561371e27a803f07ae0e541b445fb88b24eb42fd82889b4752641b94d9985d64a626c0c6ad0d3e18c2480c0e301c2012c015808f00ea2404059452f8676070a296d4ed128912f629784bd0a59344e0168d129aaf144cb054d45887216ec081494785c6251ca104d3d864e4ec2347c7730ede1d5c3af868e8ad7198c2b544c9899220ca442c4df09a6137426c888491270334b61833b112534ce2d28d01982e340468b40e9842a084407488b29a4b0cec4514d09866a0472681c56f06793316012801f00460064662846511f132ce12c80cc98d3081c1aa4c25865e5afa5f0c5852cf12d96033932294c3193c33f499b841648621a2c6c706890a0626f828092271b34ad1474f84161d3a122c09b048912fe1ea84be921b1b345b243c18b120f021c6c3930719233e1178cb2919708bc61248c9845e37f245ec22f1bed22761178d32909f08bc681484d845e31a241ec22f1c05209e1178dc68eb308bc6f54747845e3822388c22f1b451b6e1178df088ff13a46f4434585ce1c42140c5fd05010be63608d3c85ef0d143ac42ad891e11fa0e5c31f14c106ae06a959a825b0b94a79412b846a0b22066c0cd10da033409688ff040e033409588ad0b0a4b5c41e840b11f904b646c80cd819a2f84096412b82560c7c0958215042604b494b88ad10ce234446782070b0a102c41e95cf05c60b54458412b91ca21a409588e30a3e22b42c280c9042a084c0969297118a0d1c25286c9081608242ce88191022492c92f882505f20bdc8fa81d7046e178c15a955a825704b443488e30256072c0d54277810a5aea0e5c0cd022e5b940e141ab91c621fcb69846911ce17dcafb412b841222b42c280c90426102cb0795c50fc6)))) (q (q (ReplayFast.packedGroup 6 0x49c16482eb1115137e15580cd063a22b4b5e88b11246239c0c980912d862d449e88919114e249c263c777092605ec31f876d26d109de074821504220b4c13b9675252a222c17088e684ef09dc16b82e1116509de07484c709be09dc46b82d51169137e43f82d510f9131e46082d511cd066e205819b04ee247a211ccbd11c509ce2fb863281d309cc16982e305b20b940744273915a0adc06482fd021203342118235046e096c12c84df212a161436184c70b5e09cc8c9869710261a3a139c6c3115a161410a82110426148c29082730c1241fc7b89195217e413c138c04904e116be78685af1e151a5e7bc80dd0b39131e45685850192033418e88531b6e1a5c2638f7901ba4162263c4c7098200340e34697ad723c342ca8f0a8d1f1b0c456858501921a3c30c85230a4209cc78685af8b2a22b40648025003e008c00c96b91df2235c2088cec84e709cc13ac049038d09ce4568347042a08441099003202a41541358cf70a8e31843a487270b5e1a62138c02b011a151c13a8e2504e209cc8e942758e721cd400882750fd9071e630802f0e4e1cbc0e387288d1f085410882130c12420c8cd8f0b218e414c2768547009249ea26fc0cd0846096412d823709bd17361ab8da289bf17342e5821504260a64347869709be417c306905a8d2f3cfc3068f3a8d1f431430690bc8847108c2e685cb05fa0be4066821504b60964321c29921223cd426fd66d2975108e17e82f9056e04241f180cd042a0844849902504b6096488f8f550a8e52ec393872b23ce472c8f8922919ea47cc13790f7128a43a41f5910301ba4dc4769823922390be610a821320ae0a6483542b7842a084421182b710f2137c43293ff05964a5443885e310c2119c17282f90d1d137e26f887310ee0adc43c86c3115a1614066831d05b217a440e8867019a0c7404896c310d2218c43d85cb0b3718fc24994ce89bf0adc43c84230326137c43342f9819a0cec43482f910f5137e17e82150422166c43084df05ca21949ff887108ce487a2cdc2fd042a08440a2929510ca0b641379093200a5ad42e682392bba3aaa15bc4232d7a219415b819310ce137c13b886a89bf09bc17e80cd042a218416b868f2126096c19d909110f6198c84642b7884621cc26f84a72d7a219417e80cd063a22b41a382150426599431a947f0472219c13793b103021d8c3b38757265a218416b8125056e3aac82b908b04c6054c0eb44df90e65af4432842305fa137c11c859b0d1e5994321468f90c60bf4012801910c2047408596a11f8d190e066831d042a084410981450e8205bc18d810510ce09bc6fe8eab200a13bcaee459bad7a219416a886889bf108c17e8634884721dc066831d05a608dc4348b5104b61dcc3bb876f0ee21d5c38b8821084621e4b5e82f110ca218426f886703265b0c19a887310f6218c0bd8d5489bf2184092876f0ebe1dcc3ab82fd019a0c7413793b12ace1a3c439887102f2218c24fd61d0d3649fa211c8690d960b4c456858505fa033418e842305d621942f4849f10e2137c43d833710ce20744398a610d3a37aa26fc0cd0392172c4338193066a21cc6128862893f22b41a384a92ace1fc443381932d8621cc31f887a8847181c43480cd042a084443082f327fe21c42f38467068a0be43a18862874f02fc97142fd819a137c26984230bc20cec21182fd0b8e127c321835d10da240c44c859b11fa1b0c066831d115a085410883a7092223ec0c988c711b2581498882e319f61dcc0d288f90ea233fc9ff88b68c870d7447f459b841207ec451449f89a6137c21185e105fa235c32f80cd063a22b447885850d9621ac44b88f32c0e4c4496480ad05c6148c92c93d08847176c21188f105fa108c47780cd063a22b42c286c911ae4b3cb78820b2bca21ac4568775102a2f8447a84950f2d120610692e3022e59fa23ec6c90b39108e17e81090046137413b842306ba11f42408379093e17dca9a93e303d60f2c200449f8c4a551a1d3c3a7019911f6066831d11b23314ae0442386ba23f21d3c31d259e009400f8023003233b21d2c0c91bd10bf61d288fd05fa21b21d2c35d033623c217ec40b11fd066e435840b11dd042617e819b0212242c203891c85fb21dc0cdd0750213033418e88ad068e42542c28109094a1b2438c885b0192082415a819b2c0e506496982af0eee1dbc3ba8705249620543e6925f17c200ac024854709ca140c2b68803101620148f391cb0de21bec8ee8cf51c4a01d4a14852b02f20bf438d42b58412032436484a50b0a1e743ca874d0e0e204492f826b01c60384a11859d009200ac2a384e50ada200c40591e723961bc437d8cf51c4a01d4a1481791bf1066e84a871910b623740848209115a1b242528585259a33ac0cd82b52586571423a84770b350ad64568697074a0e9c1ac80c9056a496c6f48cf317661f74015804b09ca14043e4856d0e7a200c321963d084611f215ac8ad0d2e0824248847508ee0ad49b5849f23861f8ca8e42b586b2082445680c90d9212942c280cd063a0d1c15a8d3f2a3a4abc27287dd0056012c925875f0fe24e84b6d826a856b0dac36484a5115a16141a3821504221d2c2ce91f5103220442f1844b267a492c08f82b504d51d2e272850123fa200c405880523de1bec8ee94290a56000423183748d2f0e9c10480c90d92) (ReplayFast.packedGroup 6 0xd3c25683c50b5e221c1a78271055212b423182e305624d121e2c31d069e12b4258833b081e2ed4211820b08c6179c1718947268a2eac2029268869f1aa40f081e9069e2c9c1e282f7066a5a3c0e043c58d521a840f48337280a094c342434f959e264c17a834f095a2edc2588ba503de1abc5df8417081237b42398dc92be60f141e3821909b6008414585cf1a690d3e5a18d730bde2c9c2578baf068217ac18f85fb1782179c363863b0ede0d3a31dc4ad176e19242588ba509461fc42c18bbe8bf735cc2f585ef164e1aa42fd8bc30efa35cc2f78b270bd617ec5e186a90d4218762ed88ae8bf712b45db818109622e942578baf26fa2c1494d8a0b024e080c9ee8777267a2b3a2f7c6a903d20c5c19b833505ed17ae0f786af05a60b3416a8b048b9f0b44ac845afab1e2962283ccbb168e0b944f444df9ba611cc70744c79332123c4c8449f95aa123c5664423a7f22f22207cb41091e2d22181c77d18910bf609392a885f72fbc50442f9840a0b94a7342f7895a0aee15b8bc3176e124c53c42b7856e29fc2478a76856f124424a8bbc85670a5c69d42b1880a29ec2488bb8855312b42588ba3174a12445394277895e12b42398bdc84e3302c5e742438bb64a42120c0bf038508be172861c843b2f9452b41d58ae215dcb1241d196ee11944fc41cd86ba2e620cdc0d301aa4f2a0c9c5fb0276116a0bac1c50f85042612c83e081d31dd440a86bd0b0a102c98c94230f2e1672049c21504220bac94a40259eaa0a6479a401f856e007c04988a503f6090445f81cd04ee03a417e810907c6033418e821511ca096c12c834d0eee1dbc3b6875f004a0be40ba826f2812424c277864282eb23440c996c3122e249441592e8804b08540128019046a08dc178811d2982367c66c84bc8127090400f88bf10ba073413b82b705fa033418e88ad11ca096419a833b040e0d34468892528361dcc3b7826f0c82243c3ab875f2b660c0c9d883050d2617bc48b8db70436024a048c2a71f49007e00f86c90d96238a00fc091019a22b412d8585039a090413b82b705fa0424012801f004600640cd88b319da09bc17a80cd02ea0cec3678647112a29840fd88e10c9207420bac26f11d219049d388df056607440ba818111c20ecc20741d1915a0324066831d068e0c143b187670eca1da43ab8749104a07440ea869505750746b74883e8337024417a80cd115a096412d8585039a090413b82b701920bf4084831d068e081c5a893d11b6e1ddc3b787710ebe20840cd81d1067a087442888c30c8222dc12188bb094e06040eb941f00a25b6c2e79016843b033404882f505fa0adc13b8241039a22b412d831d16a21dbc3af819b03a20cf43b987570b0a36dc9e8820704b2042410e821b276208bc121835d11d9090e99483b30d4a1a6c1f0840329b6147c317422f819a0c749d8826f05ea0cf400f802311f65a6c42a89050c820c14049c093046e127a0e8c0cd063a0cec367889127622984450419b84ee033418e8b510ede1d7c17a825b04820bf40cb833d0d9e066c45b835d1169066e0bc80cd063a09bc0cd830481230334456825b0b0a073413b80e9056e0bf418e8091066e224c36788b1118a1b2c5a881d114c223320e8c76f115a0d1c253817b2dd61fc40cdc63b0cfd02464568585039a090413b82b701920bf4066831d068e0854109819b11d2230c46a82070d962d44048891b0eee1dbc45484a702f65bac0eb87f1024a18ec446831b05e258543a0419b84ee0adc06686bd0336231419e8197111209c20cdc1cd048209dc15b810907c608541098193012208bc0cd8175063618ec35381d111c205ec44a41d183a21af44568585019a0c741a38b510ede1fc42f882430d7a05ec44f82710806586c44b4271915a4f442c280c9019a0c7498896072c2e00ac9d0422f819a0c7445688b3117622445a884c727a1066e456809103261af42c281cd04ee03a415b80c9019a0c741a3822f0562238444a84a703f6124c9ca871d11be21fca5c841d0336108a117c8ad0b0a033418e8b51045e1a54b75422f819a0c745a887730eae22b42c28db7043a1dbc9e886bd01920aa40ea84a7045e0aec45088592622581c96496170ac609c2154c6bd115a16141a387f10c7e090e450931912290736120827701d20adc066831d115a0d1c49188c10b0a073412188d30326246425388e72d861b2c5a889270ede5bac39f4243839a090407488c1124609dc15b810904de22b406480cd063a239c1038b5105ee1dbc488875f27620c1448c863b25e2240a0e6c8ad01d2248c2c28241118209dc15b82fd0212033418e81cd03a205d415488e70d962d443b9876f0eae0bec488824311a609bc15d85e3271a23ca180c6f528510bee4568347042a084c2f887f12ace18ec18d88d2855322b42c288c110be033418e825911ce0bcc5a893d11b6e1dcc10e821b0eae024c46982438326024448c817b114d024e04981cd115a0854137817d04860aec8498f350bda13bc01991d2848309dc07488ad056e032408483e3019a0c741a3821504224ffc12c96bd09be248c42f891111ce161425482070d962d449e88db70ee61ddc3b7824104861c3c3a885af03ae05d417d817902fa0c0445387f10bc6141c2f58cd305a2222c0ed81bd020a0aa40ab84ef005e4f0a2d7c211042a4ffcb5e8911023e)) (q (ReplayFast.packedGroup 6 0x1e490944b180f247fa257c07923d112b603c86b683eb01e40fa44a3841a38640b64477ac4a18ca119c07903624a62052c55b014a0f3c1e4407980f208ca1e2c46916ad0db611b83a084ef1ca48ee94aa84bf2cc423289e683e751ac29541ef81ba542a0f4c02f2c7d078649d893708c624fa0c0c013273103fe2f787a924e901e612f818100f207cc0f786a1095e07840f486af04ee03fc082835d0c6e05b49f48d6681ff097c66880fe84ef097c07f829f19a103fe12f818101fe313413b82a71afd09de12f80ff053e313207fc36d29be097c35781810d4218c421f81050c1603fc729827705420a741e28c890372366a13bc18100f207cc0f781e103d2356462c8d631ace0f5c13b8d5a86db06041b68c150542311a1e2c07906ba1aa43508c89191e19fc2f5436d80f20d7412f8477189a0db4251806b030207cc0f784af03c207a40b893e9078a359a1b6c4a300d6097c0c081ef095e078435795f1043205c416793e906d9128e12f81810d421abc31b447784be060435086af0bf618dc0828477094635cc0f081ef00d606040b481f3095e07a49f48d3b0522359a251c1e103de01ac0c0816904be01e435084af0d5e0d7431b93e91c1d11de082806b083a11140c0825f2be211d610c823c883f47c43d58cdc86730b7ca47425f80f20d743578181095e07a40f981ef03c20ce46b3841f02da4fa4a068c9f04be356403c84ad0bd606f414b8d2124aa0f741eb85cf1ac1107e0c0825f067235640f481f303de07846b3822d19be1abc16786a1083e18cc220873b1ac63484225c4490bde51bca17441f83020ce40f481f303de078423a8d66867308b419c841f089606043578477281a11d223bc4ad0bd6045c4fe89ff091e281223ac1ef095e07849f4823902e1112e0c086af03de0b3c25782d715f2119457b441f8672107c0a781550472302220fc33904be07a40f086af030212bc0f7816d27d2503425689bb037a01e414f828f1952326492a83dd07ae173c65a433986720a7c6604339845a060435781ef059e0ce41e2c2a11c750db60c081f303de07840f48d6706731cec1478d3a86075a9c19e42f797320abc502418184520602159ca2b037d097e25784b1071106060c0823701fd060612f863b020a17ec03c84af03c207a425684b103020acc5c68b830216119453481bd07ba486c6f942b3828a10f401a810500f212bc0f081e909620acc1e293e90bb617ac0de83d707ba25fc6f684731b910acea6f8b5509be053427f418184be17ec31d81810b7610f408285c703de12bc0f084b105ee0acca6f838b16aa05ac00e84df2cd64fa217bc4af095a12c45c68b8313fa0bc45c88b3324365a1a159c25f0bf618ec0c085bb00f20d9410a86b30a3e1abc28e84e10a8209b421e8035020a13a41b6862703c207a425184b1078a0acc19c8bfb1b4e0154225844d083e173c17b8ded08ea11dc1ed83dd060631b40de81a52a161ecc15c8a6b14ca08242c98586883f01e46ca83cf060651c46f643c580f236b426f8d95079e38d4a388df286730d6c12f85fb0c7606042dd807906ca0854359851f0d5e14742708541006a041427486270566107c6d442b3895e07840f489fb170a123c24882f105d60f145338339050d060621e8035020a0db425784ad19ca0acc14b8d3b1a6e190c0c08d2b17062e14375849110361e1a321c1ef03c212b4a6f8b5502d64d2c69742b3887a190ca6f82b3029a3042321c36d05664fbcb5787f7052e47bc69b85ef1a5518ee670825e8c3b30c45c845fb86ba01e213ac4e904e917be22486ea8bd712b4b5887370922123c53845cf895e173c1f28dd31b9a12cc2248b848b9f12b42588b7b16f212cc26f44ff985611cc6104423ac6a003c27f43c5973e12bc5cc835188c62e2a12fc23704bd0bde25784ad1a5e49546e6425f85ee097c153807907ba0d74258897f1c150c0e25784ad1a92495470e425f85ee097c18182591b350c0e07f82f704be01e435086af096209641ae83dd1b0e18bc6c5860d17a9097e6268303054a0a5412f8d50860703fc03c835d07ba0f5c21f82a5095a397c7058de71c4616542398b8e85ef01e41ae82f71912182c0828302869f0434384964e860707bc35084af03c21abc3178e3b27d208d40b542f781fe01e41ae81ef0d4212bc35782f7054e31343178c7327d218340b2884918622faa17bc2a70c150ac64aa894f091e254210ec21d14e10abe2328b8a8553012468942718416118c2f38946830334dc2248d2a82b306049c7407980f2056415482af0d5207840f4877d0eaa0aa41a784ad04e2118c44342a9895a0d3c17b82a9056233a217bc1590d5201e4350868503c207a46d842af8d5212bc181415980f20d3c0f081e9095a12c415b8bb5037e041408b82fb08ca081409382af02b21c3c3f09269249e5472157c4ad069e0abc15b4079869e12b4258831d078a0bdc19a833b081e2ed410586cd00f22e8c5de8b2528362c0c21183510eee1f942e782fb08ca55444c845cf83de078408b82ef02d9108e17b833b095a0d3c157c40f03de078416982e1055d01e617b833b095a01e493442afa6ba0bea03cc2f7066a0cec1a7848f1656060432484b1175612b420786cd176a0f1418e858300f22c2424f84050b061b341a080d124420abc17d82191a710bde1e286a90d42187417b43c5863a) (q (ReplayFast.packedGroup 6 0xf54a24477b94f62d145df877b178d2f562fe8b0897a3136c7234bcf979e0a8c14a8fae979f427414b8fd4977b417c14b8f9e977342a414b8fde96f318943248bcc93f7076c0dd42fd88ca0bf2425c405109503de0ee80f6809f0d5c02741fd83fa2de246ec1ed11b9227eaaa889e856b102c15a47198b8227ea1ddc6570e3106460c883ba976b10249664889873a222209dc13b2b05020e041807f1767007c01345158432145223fc2a708fd2e460fd936c87cf10241f34b79894e34c211dc6ad047519ce0ff867296db55849d645c98d8617225b5c20b19f52d9e106960896c30a8c1528fc68507062c14145a78b4e4a1258fd3f724a9189ea958b4681430274050862692032404a0a4a9395260cb458f4af795ee0cac198957116cd2d5e5a4849514b12d561669505237d19c64dd8670964b279c0858a56963f0cc452f4a9395260cac5b04b1b85920b3c10a85fc9613541498e4b0785c2280a452c8a505aa55d24d0cbc105c62d0a450c9a111412c1616a82e113b12c0e2e9863285070334141831896031cf40fa4afd81fa07d2529ca5306560c9458c4a5394be0c7c5294671946227bc4f286410d8219c2572cdbd15333f4414b909883932b9c54c8ae503922a92141c24b05060c5a0e5c1cb163529a65348ede95ef299c2318a6e95eb470422e432186422c8254ad51b13cd2a3e10289e88e272e7c5378713163d29a68a483432249245648a89f6917722ec256461b84060cb430d4a5dac4a57da515d62511ca19d425649fb861a0a1a4d1c0a3078d26461bd8e2c8d0b1a9c3424515828e14524aace190236251a3a5d6b10e9629c42488b92929f3914243494783c6029c8df493f8632062c3d483148e7b391439e415181a2054249bd5e91685249e17d8a0a924b0e84abe4107820e2db247dc13b11f5248e27c944892430d240fa491f8bb6584248ec3d7247d246e1eb934292330d7462449178702009a48ac46516d524468de8027095e05b2487c3e10ff1242e1ab95e0921313ec1b44905920a280c4ec82dd13cd2416a4d82db05ce2bf2481c9ef2b862d7a16fccab05be57244f442df85be2c02480c29f05423fa247fc55d09c123f60ef81ed02d123ee219845a91f3273cace8ae48c3f1b0c30f48b389e619dc32146558636195445948f5952a12542478a8e91e71ab434f863291e3195432c8bf891db339c2ad48e98d6207b422f48e78caa0c6a46fc6a511bd2396b12862e91c71ac40f695cb18dd238624a8a5c91bf15742fe48dd81f21ea232dc65b29f123662da93c691af0edc1fe48d5a9ba4832307cf6f0c1e3dc2469c2b717d1234615b8ace919b01e41c748c7829a3b42462c5fd095922a64548fc491871b3c31648c1826601a22f5c4af0bd5064e0e28192917f153c32a84e0917739342ff84e090d721ac5af48b98bd20b644e048b7989e01d2450caf111422d7a45ac205125d22ce32c84e0816b4fd405a47379e9a18347a842df8e6e0b7c57745fd8c0217f427041e193460782458ce45091522be5e69528915b155c25648a9852e4242453c6c30d8a2e522fdc6250c5612b20a1c5fb036e06cc0a1425f84be2cd2452caed05b22ce2450c2df13dd224e0aa8892912f225c45091510c22450a450c60f0c2e451a44fd1c11c81225e86d90d70c1a434a44ac51d2485224e0a58fd091233b04adf90d28b7b08640a385bd058e1924270488f85ce554a340c6cf0d0122360f281dd037d18c6352869b0c61050e0a181f49117436c1538fb4911313e41ed944885070a0c27047ed8fda44ea43fc3dd24050afe15f8e2a90fb4d9c0fa487b80ae549243cc4e909da3dda43bd26d1c3d206e7df8fc11f6e206c7dc4139a9160a1c09c886490eb1b3c921867e90e746f49164871a6ce06fa436c43d08b521ae16c8af090d3092c2ae4867a87a548c7094865ad220b3c286853e90c719a4333918690c312cc535485fa20e06947a5485da8c652ea42dcfbb10b3110c881481b87ca206a42bc44908e6214a2b5d20b0ad5215627684ef1ffd214e8f887ab2c6a003c2134851a81e263241fc033244a202a40dc4b316f5204e8e0845a901700cca2747ef8bee54e223bcbcd08ed1e262a28788813f028c04f8626861f0a64857430b86160c3c13047ed854e3f323e1c2a7228d1ea62de82888f2f090c2ad44cb8f7e122a211c4eb0a8a0d6423985a50fde132c3c686e108451dc6256867f06920cf23b2c7650ed30a7c1478faa8ecb3eec14b908887770eec2434763852e0a7c84547559fc60a5c857475189665ac23a5c495091e29a20c7c18f0e87062c013473fa3ba12f235bc03d02ba058431d86b7018206c42c3473d81460f2a39bc2db05ce2c1a39ac1dd263d12360108191241e123238ece0329dd1c6e06984188e3310bc6cb4717861220e235bc01f0c7600f499880c08d67079492891b30b120ffa357c40512751aa627391c68d43470408d8e188d330bc40b743c987920f1c2ab84888d1f07d49b3868e80f301e46ff469780f2366234ac0791aad16fe03c85be8d1f01e494c464980f25862083c079020d191e03c8d788c8701e4b01463b80f255b22dac0790b6918b603c96268c4f01e4908460b80f251020b9c07902e516f603c85bc81f701e407d45fb80f24f622f5c07926fd173e03c934c8b0f01e48f0451580f214522adc0790c5913fe03c920489bf) (ReplayFast.packedGroup 6 0x2fea64ac1a9192942ce71d851d1ee542a600f8bd1289a34845d2509f82ca060401c9672a13b18343545099920e0ffa84bc907082d25e61a4828491af009c48388d692e725cc4bc5095803e361c05b8a36a11b144ca2c508b920e4e941fd505f925257326e4c6791b91287650e872c95bb0374a864a37836a28da47cc8f915ba417c4e94add91f2567456e417582ea0a1a034d1b1236e01a2126c98d049925ce4b98976a0ff069c0d48f1aa0eb19d433c86429f5713bca644bbfa9f62efa6d1cda3004d338667082a3052a3eaa836c1a503523f5282fc46308d227324cac9951295416e274934918c10ab61d182ac86bf2f445bc84f706be569c2005057816e02ec0135025816e02ec106933120c50c865e88b790641405e9759005a41a38aa7b9d5a124861712338d5770ce12ca631095b6838f13a40e34a5394a62ca43138463063e2c8a5f7d263278d0c862cf93c6843b08741908f7317dd3dde1a481ca9ee70bd4194821c94ab2cdc5ce832f14d929361b58cea8397293452a81ca92e7101420589729edb41cc750834320d93d9e89b8ed9068644825a6c907080128b608b8240942f10245a646af8d5e285c2048a2c8ef755dc596877b1ece1edc2c28ace9ecf55dc59689290ef53cd60d589e4920f034c4834b1794b20c9458b4a4f863e293a0c5d297280a062cac34eab8afa397e8d28b709ca70cac53c4e4d8fda31fc66e4e478d3e5a52722cb1f107137ce597832b14c52cb65a28aa91a6a2d0a552c31f0f6e2a920acc97715622d4c58c89ef16b20d1c064812702b12a965528df3165939069848ab8932b26544b8930912b538ee34e968c964f0c7c5934e35965e2dc45b7899b12f924a649495e29c474a7ca634e1d8a2a568266eccdd2b15384e10095ea9c1f140c15c4a419482578a2bcc0cd0af2490c3414e0ba75e27842e08bd6912b03342bc88949c1346fc16848958d061a9c44a4e0383463dca6ffc98b173a10245c0432186422cea6fec13708ba22ee34e88ba9be71614af14ded8312121a6f5c3d12d2d22ee35286ad1175379e4f08289026205aa580cb012d89374e1a393909b9b47dc4a24dc98bae19d434a95a0994718946514cdd854a5632580c2a5052a430a518ca31054a0a5485f4a31a28e0a6484c4a2792a625442048a84943f1a9435686b111752486490828893cb15441f78b008fdb33743f649dd93ba287c51889e526fa289a2abc557247d36c614f8fd29b5b2ad417289c49b530c8cae04d999b3238226d3c1171c1135a65cb82e316692fde30886171ef1173e2e78d6917ed2c3e03c81f5013a009a435c86b05aa0b8c5874da3a37a01a26cdc5fd25fd1cd60cd87349b3302ec05b91bd25052fde2e78bf695fb007406b8afc85af2c144f382d715d9365e1fe8d2101aa0e3a6cac3d32d65199ea8c911f0cce445a583cd9505c62c1a6cad5031671251e0f58946945f365451789ee9b2b0b941708b5e97832d0caec8bc0945f0b8c5174a37822606c403c8026944b28945188463146d362e5a38b4308d227a26c3c3d92a81177e2eb85df09c12c2605d80b7161135fe31d80c09af33b4c1538e8295ef2bdc5494d7385420a3c75f4d69849613822b5c4ed0ad6085a6b3c1eb293d358e1da83fc80c301841c44bbb9d8e05347dd4461826e22ec08386ad08c22eea69bcd37211134aeaf68d2a9ac3455c22491709ab7077c0f681709ab3077495b4381870201a26abc50f119935562ca84bc9aa317f41674bf7a68213822acc5fd059515562aa855909fd2f8e5fb846717c53526208961a8e6f1cdc7aa4d3b854a433a69bc2992205269624989a49a6b1614ae24d319d9a198c7684d2f81fa0c62695d22b21a533be57e828a952b503c0e28cee92072a544814d258f52071407a84449a4333e41fc4bf3ab9e0d54a9d8bf299ff120c2224cfba4ee2d22595c31f065a2caa676cced16760cc452b4ba7a81e2e9a679c297216533b6196832b14e133a65c28b8b091e2e0a32dc65b049e33ba157c2af173114b6224852c99bf451466f914299cb3e4c14b901299c3425c14b8fcc99bf16548994cdd854a56b24d1ce45134533468f78a1a948316142c18a40998b24cc4c98465131d30962b98c2493e727cc5a4833114b127ce19596aa93d727ac23189f293f7078c4fd4a198d5e102c50c4cc18c6a10f45e94cbd8d621a8c31748df8d5a237a65dc4cd254532d6145858d0c8d2bf607c8afc9957447414c908e98b331645e64ca99f860a5c84741f389d207ca651c6491159327e96d88389933561c2dd892181fa03e449082869913154c1e54ba7a4120cf2456c5db2471154e2a988ac915f154c2c588ae974b2e9c5d24c738bb612fa636d48d24712e9e9278995080e2e9a49ecca32d5d24d65658465159d245648a8b6e8d5f24f43578934849b0fec1fc81dd03d6093262cc5590aaa17ea627c933141a102c5054b79899a525a2cfc62b16f1041e2cf8106989b1b3c3414c4783ba1002462c34b118930c689a8f6703463f92615cc030dd530962bc8a2a98433db40d18fec974b264c5d28409177d3056352869b0c5d3046a448cef13192a1e3568a8698171ab435385c519f1302601a94709217151c4854435886a4c5a5fdc4e92a152fbe1978b1494571b3c5154a878d4e17124a9ca8712a6101c5484beb99f20ffa5f2ca7b14e6101453c4bdd89f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2db61448d2f050d2d8683f8c30965b3ed486a81a51e852c9e08980829617433c7a490eb21fa325487c4aa5928e0b32543c14f02aa3a2207ec289050e03f493c4a4180d611d22e7c2eb2bfd04560ac811517a229048d48c7f16f2007c2e7825317ae13e445f4a6585424532520d0810b9d222e4b68b61111504560ac8114943f01f401341c18d3a287a08ac5cf003e46a40e080851b32094c12e9361022907062e791a9148234ac129936110724f5c9068c48830b02149964115822a083463f93af050206140e04a41ad0a173a4f2c9e50542587a4e5d5a9139656aa4f2cd3b2c3d272e308861723090dee2fe84e119f214d4112837b0a39173e0ac89cb2352173c4f295ef04a6391422245cf82b246a42e78a2c93c70824a9847eda35e43522e7c4f9139602148d0815904a646a453293d51a561fb43a0801f0abe173c93c89e31481299627c89cb010a46840ac91a91a561fb41298741003e173c2b9927913c6366c1168a53112d173e5e886d12b4e173c63f4a418c4e294c5df8ad3261229f2518c8bf0631272e0ac8253139646948d449cba352272c516c04128a5272e042816f0e82272a4f2c417174a24024f1d28d0c4256824e5c9e1275e49e45e8496d853e0a741508fd885070a24141828692cf27848d44929a2324434306911491a708b4a7e48d1844a0b3a3f6c5350f87089411e477bace21f0a3a8c37f08b11a5eafc82f28d230a8c7f1468f8d224c1a2c6cf5b01ba3b7a1dfcbab14ca124c5d141fd8b0616144e5415984a6096c12e815923d607f415b84bf077e397c4bf8a2d048246c411a843f07fa08a411b86a72a522f5c859941d1dba3d648a3902b01ba3eaa1dfc25d03fa096c0e1815903fa096c12991eb087e045c1df8cdd05da382a1dfd0b323ed0ade27c857d0ff214ba0fec15923d6096c00f84f903fa0efc72f897f07aa0d9c15b8d888aff07c435a83fc877f07f40ac91eb04b61fb215bc101088907f60ac91eb04a6096c00f84f9008210fc3fc83d50afa15d40fe897f19da08dc1df8b0114620adcb12862f27261d421dfc3e301ea514c8e382eb09ae10d49d782f5077e1d44896882b20e10efe3a5868e856f28c4859811117a62a1c8e341fd82b213e43fc85750afa0f5421f804123d6094c12d81fd056e0bc4a2942b782b2096c8f58cdc83fb427c00f8cdd0dba514c6fe81630dba1b441758de7275e349417a858d07c607f457b906f105644a20fed167105641da0acc25b04ba07f40e184f902b20d742bf854f04a6096c0fe8bd717a20d8c15b84bf003e044c63f91c7174a33720fec3bf04b607f42228d8905da07120fec25b02b20efc15b835d06c62f4427c857f087e363c0fe80f52cce514a0fec23705da0bc465e820f023a12bc09d80c319ba2c0451884b313762edc5e18b43161607f453c42b7877e181c0ac84bf04a6096c00f84f905a6100c44483db07360e4cac285792b4e2de45e8840103ca4d0417682f1050e0d8c2658b4d1b12157c0899577039629a446988d1056e1614af18b428af30f6c20b43bf86ba0efa25ac37b0b160fe21dfc1590da2094c12d84f92b4e15fc5e884b50af236241df8286896b05645e884f90afe569c36884bf04a6096c00f82d3008215e425a8113169a471c5d28e4c896b2f4463f84f90afe10fc6c795a7097e007c2af84b508062e948548bd306f2246451844b5896a39322bcc54f069247b41df893e896b010400f8417072642545a6819b11f61dec4948a2111f20adc2c2905e877f0d2c161864882b3007c27c8573046e056436788e482b308dc11a85730afa096c27c84b508062e941d0837b02b247d46c4415984b608d411b84b508060e842be8ba506f615e4351837d06f24f547238e3b04ba007c27c82d3020a010421f8f7301ea241c01383fd014646b41df84b10382065c08b81f7123205647ac8edd17f6450a0acc697164e056234bc697112b259c4b84697863e4ab459189e302b625b2347d141054a463a25ac25b096a391c71d8237045215cc27c87ed088a0e4c28e95371b1112d612d8e471c7608dc11482350ae615f432f8253003e157c1698041087e1a3c175816302be045c08892670d2e22541d089e505ea0d2432893f7127e46b49e583cb06fa2a9425a91d5225244dc89d906f24c21ec225ac4b51ca6189a25ac4b5177e189c1958a40954b4604152913493cb0a1466e48959c8e38ec2be801f082e0e4c5a681ab112a1a8c4f24697803e31bc8fb84171e6a2d32347c57d09f210fc020825b046e08a411a857304a609742af82f306962db434b9453058246c49b089190082007c16991f7082e0e4c0d5868f03ee2cb4552912320563b748a191ff8a02012c0e3415982b2129c5ac51f7a2f60a9489951f5aa6e11123e1c7c31fa124a6abb8a2111f2161449495e68b870ff41fd858b071d04062e18101238d47ae1ed841aa3d339841538e7aa3c321ec04351df911a03028edca6b14ce11944da51d5a26644dc306913aa12b425420d51d38042040c21b83caa38f241c67c83fca37f0fe41fd805f2ac946960e28444a2af46b4013512190721112883c03500663c6a83fd07f2d492d3600f8393169a105a5e9c19b07f90e165e987ef070a235a85ec19b07fd42ce179920d27d142561c996808d2f0d2c71d801f05a242cc0f181db03d642540e08696a167391c8594bfb81ba) (ReplayFast.packedGroup 6 0x27bc9ea953b063e337c1518baf2402282a18fcbdf16ba550c4d442f9a446176c19d843d01fa58ac9ab823188ba30c2101c68b0676488c2e380bf09f6480c2ed843d01fa58ac9ab845d237603841c9825126c230c42bc93d50a0e2254572953b16d61d3c136876f0ebe2c8c5d6831f100d038619d80fd24461a2c44684fb087a46ec9ab85d70d0a02fc901805f019a03841d083ff24a60944115851d248623fa070d2230d1610f48dd833b01fa58ac9ab845d017e176c2e38403122e08c435c80a91862038445a84bb0fc61fa48e187790406596406482f90a0e4ab217ccb3f168e36b4a734203a7a61edc4ba897b05f224ba070c9ef145e1c0407089ab1276267c101897681c327bc07080c91562273c68e820315b11c0638091c310521dd45f98b5f27ca2d4a48bc68b017e0cec07e888d0d0a4252345c52f01fb110c911405f8676017c343909b088603f208dc0e12cb227ba07ec33b00be4d5c07e909f019a046c05b80bb017e14f4852868b12f2245a854c895168542966248ae481fb08b402f833b26ae16ec1288237161203f284fc33b019a046c05b80bb010a46f4424410f821e529a3a7c74f06a9046e08d909b888614ba08dc0bf2685017e02f80bb023614ba840c9d71abd017e19d857d00be34b215bcc8f056d41fe3638618a0bf55e41794fab8cfe3dd4326864b17f13dd6318867e9ee700cca2f94789e7750a49aa87449e6f40cc14c90069e6b3d3c1508f749d7b0d2c65e82f299fb0714a0793be83a71f8c0e992ca8407080c23385e705ce33f20adc15b2c19394e5ca923d166d0b2ea8282cb0b761382123c547048d3936ade8be09c8f2f8496392d2951f2a3c5a1820314152a3e1058a8e96071b3c0ea8571160539165a182e114151a1634f8684961b50c45864e3b8a6e5172161c4ad058616fa714c02f28e9388e02b80d69c3b07945294df5870635426f3c0412c75374e5bd80d11581373eadd8a6e9b9306e46c34dbd8d3a56d26ccc0411a590b4646f82d0984336649f68c209b333f447ac81a5228134b627a836894b7296c1b443df87be1a1a289c5132481340e59b8a6d171e34b45ce4c6d89da373a527cc6d0656293a30fd2930c3d1a06328868099f70844033802699430ecc1fe4a31819a28c2639c5bb01f931b6acb8a568317062c93185e0984b0a541528ebe96270b541718b128487090ca06481d8bd20c96192881c97f7090cafb4b5b857637d25a7d1151f8606947a845ffa98a53842ff92669657503c6814b118c2e557a586d2eb0479292e52582d517e9292e5888a4b09262c32533c4e714cd2c2e75e82991e192a968cb829921812a66852829922c529a64188b3a94cf18342e8431b83c60cf418d8213049246f2532c61d08c6299c2488b82916b1d3c45a49ef8e9e27bc100897694a707ac0818906944f2cac67d49ef8e9e22d44f748e191c22d6a50bc2011ba525e6010843315e9064e9d6819292e725cc5a7840b142d22d610488b48f5325e43d449958792121a4c9c1b302391fb63a08d59014d1d0e66b91d08e7b3c2414c8eb88d233c0c14c8eb68cf33dc414c8f3a8ce3096c02f45158a2a089a06fc2072816037a335c3131b3a1d0a263c4c71325028605093ca8af31a4489943bfa1360a3c86a437b8fda0a74532405f86ba017a190cfd5022b3e647428f1509d22b7202fc05f02b2110c27c8235046e097400f81c3064215cc52e8115074237241a5835f8cd60bca08ac05f02b210f400f8237046a110c12e81c3064215cc2ef87510bae13e452e86750452094c1c9837b05e603f40c59265091215e454c811506be0efc4438a7908c629d21dfc35f034a0efa2bcca531b790dee02f8159003e110c12e81c3064215cc2eb84f906f615e208ac1151fa90c861908f77185a328469143bf852e3cda1afc297213504567e48e8523fe3e0a02fc35d00be0e5c27c839d010a00ec03f822b04ba094c00f835f022a31b4221843d038615cc33a85d7144e03f44eb83bf1a4212145d28b0a877f388c39e8cf921322fac0f591d286bf017c1cb823909f20e7401d822b04ba094c00f85d91b1e17d46398d9924d6176c2ea82832152468a02fc01f00be045463685730bbe19e429a823c80bf13e412e82530abe007c29e942d0bb2363c11e8c25088612fc21e8b7906c64c5c02f835f044e2fec00e8b4c86bf070c0b7926b0bb217e4316813d154a379c0e5889121aa4f84338405f8a7a50b400f85d9184a12fc27c8d8f087a2de498b825d0886070c1b1816f17a248e411e926b0c0e094c2af8e1d1c56089c1418bfb13be017c8f6840306be072c53483bf17fa38a44ca4e1d838649ac2ec801f0bf218b409e8aa51bce072c15d8db09bcf09f48ab4a51863e0cac5284d99928e5a426c7c53d0c69289e513837b1c4519e62eb86750cf23872119c1e7046535460e095809a5f4f5c4454d2581aa4dea3a8c5ff0ea1337610a9230827316ec09c495583d62552459c67b1165325629e897e8b7b08542de423383b208ca118c09b046119b6196866c986324649f440b585a602d2438c07d10e10a0614082252b6d2fee11e8e2b07412f4e29a84e0976f222ca2991a892cf259c4454a27928e354245fc8bf17ad254e4d984ba929b254c513840b129924b659681a9034e3c4a450c8d70721219e450892d0816219a5d5c01527f92e8e08d8113004d)) (q (ReplayFast.packedGroup 6 0x47bc0358fdd12f20d0c13b83752a2e0ce47094a519f2a13a45288ff28bd73fa47ca804915b217ac7934ad99fd23e54281825d1ffe33646314ab1851e001a4b6c25b12d9294601782170e5e1bc49a881591f8d287e06e8836935707940ee81bc934b3d240d28fba8b7b48742de94fc91eb23d45f44885892a26922e8cc0b080114d6a6585d08407080c11a8a1f110a14d410184430d56079c21f835d1356122435586b503e21a8c12283fd0ce22e9433f8b5a943f14d410186b503e20f744d58d95212926ae0f6834b10920bca442cc8f0a6a110c63781ed0d561ad435181e70d6210fc22e867f09124fa408b8f770ee21d2c6c645358406110c35186b1046e18ba101c4432856080c22181ed0d560d2435a86a306961ac421f845d0a6a021408b8c8f275e1dc48d44535986231ba101c147043208f427a81ed03be05c43c88c6f08861aac35a81f103ce1ac421f845d09124fa4442853506ba0e541ff92530dba171427086ab0d6a097410149a9960a097a333d4af1c9d191633390db21aa198c86c427b8c8a09ec9c1499f89c2264e1128d9a92f713dc83a49799d2a201c7ee4183841a007c0df81c324ca02640c18037143d25de106811705e205b4106801f066a4a8494780bb237910b608b842d0266083400f902525410c4e5ba832d165d061e0c38e0b062503ce079899292eb00cc70f493b8bb228aa497c033288a52ea48bc033127923fe07a8d09275d23864708bf485bb1b2c1a082dd0bd2505cb6348bb9336252a3f9ca51162d1eee5fc86308e8b02a49ac46ef8ff2111235cc8bb08b11ace0ee81eb02d910de4c4898108c626121b9c4ed1cb10b3e4a388df059d09d65b292ea81cf140c13a40078d72405407390b5086e431c0038ebf00920dcc7a085eb81ba1b521b9c0e7216a10dc86386b9202a140c0038ebf04ba3184864872923ba318a003c6ef00663d04003825d2191001e37780331e8200d47d980010052007c35c9015086e431c28184e901ce42d46a685950a521fdc8f780070dee429c9f3837321560f8c04d83d7048a388c35981b50bd51bde02e8397010d001e3778437218e039c85a8235212600cc7a080351f66353435b90bf0c6a0f5c30b90ab2186001c2598b97072e429a377c437218e1ae480a850309d2304c07390b5086e431c2ca90c9046a11c612d91a8886f11c421b90a688e31ae480a82391d7e0124017810f217e11c403986e923de17bc21f90b888e308e475f80e7216a03747a090c3005e097486484ed04a2096410b906121421cac2a38669288d10de1ca8437217e039c85a90c3096608e475f823713fe05548494437a17e039c85a839509ea430c25982391d7e143c35c9015028a07a437787c508e2181c29f407186b200d4047880b0dea1bdc369863900e1043e7d98237053e424a073c10f214e0e3485584370e4e039c7a083dd04a241841c985eda3e216ce20a83e3137d043e21b872723de043c3dd8fb2821f1ae480a84370e4e472c4a2805501ce3d043c890c70e5e1bc40878ebf0686201c13b8bf10d8617a468994bd2a3d043e35c9015086e1c9c8e5894506ae039c7a08791218e140c1ee8917219213b4395922923e2353c6a5839d2186043c855854523fa48d43f586610d7a163c2f687f3082a16cc095c3e329c9043e1ee94d3099e0e7400f803f1a9a091408791b30b0e083409540e7922e432421b872f0df61c9c8f891ef00661d140738ebf073a5144855838d214e1eec7d990c3034a50a4830824f1b111eee35c9015087e42fc2f790b88e8b245c86484ed086e1cac914872723e20f3c85590c3011e47f47b984932c69039e3dd8917219210dc39391f128a242ac0739061049e3042073cd4b1a9e10dc39391f10f7600cc39786fb122e4324276945121560e348538745218e519c7d991cb0d724054a6183570092479c2018cf528525434386826304ca23fc0bc81fb01ce108248bc4370e4e222475f83db04a641848f8825d1e821eec20a83e311fe429c1c689bf215523fe35c8cd120291eee6a78d4b07260e6c85390c70e8b1eec13b4437886e431c3a28f41297643241cd8de704b636223a2c4370f22431a21bc4e91a9a3184a5094792a0e3afc0148f411f660e741ee86b70466021a087c09b274a48dc6139641086e46f408746b98d7208ac75f46b98e8a08b48638d4f1a9623fc3dd90a704521ae484947bb98c21c9c8f7802f09d20d5c280804b2a2e0d0c40391d1286e036c06c86c30b06179c233812708a220643fa96230a861fac31e8c6c88a31eec0eb80ed08a123fe1148f4104b246a23a2c22d218e08a4849822b1d7e318439491dd0e8909de274827718c121c627482772a0d201e274804b1c511ae65b2880701ba1ae485a4807845a431c630872f0de242fc0aa80768e8b08b486384e92c7242fa380c6fb0e651ae61c992ea8257016402d812b0d7208d484946b985a658544eb42338302015c0098233036a161a345d4bb0f661ca4261949489770f5c901431f811a472437c922919ea02cc194874485f313942949325245d0ade320832925f5080e128855c81fb36b417182e113a5038658491b7059d017e02f8671056d017e19d80cd244613ec07e868b017e02ec901962b00be0834438884880bf0cec07e92230d1613ec21e962b26ae11742ed80bf2406171c02f80e10726080c17c8579145e) (q (ReplayFast.packedGroup 6 0x8dc44545df89e21fe449188ad0bbe24b411b850f11fa238a496c8ad12f523a62808e1503e61fdc00094ea916b2dd45b992911839149e3068a67098a149a3c4c6b70f11223ead7920d05111e261ce823384664eea3bdc4ed0f1108ce1018232886b135c21a46b784061ada26fc20309bd0abe2be82ae8def00ec37b462f916a27ba2eec20b13c5174e67c8d968aff4ab45f9413989e604e201bc037211515de01e8a368a77084c5874517869224fa083c8e9020d10d626884348203085408040618a1e0182227cdf11c31104e6e68a1a81f7062400f932b26520ecc5ce86a50d361a9c3558ded031a2e5429d86bf083a10bc28b8987170e1004104836b01f608342278a0081f72e1c20e801f017a355c0fa80fb108e02e450081bd082611043178b9a8a770624201897f26520ecc353818d1942145e0ee80bd120d12d62e9961083a7074c953445385e218d21c3c53b17a50dce2bb86430c162c0a0d1c92d165a3d3c0d18fc08567223c5d442af8ce20abc72f8b2f16e2017c531855f1c810abe02f8df282eb083480041158bba14dc31a410990aa162c1fe81eb03ba0fe41c1850f0a3612d40b58ad90566042427e811504b205d412d919f0c0e07cc77a9183208a06ec7f341759de245dc0739040822b136426a84cd0af2097c52e82f7065a44dc81380e71db104262c583fd03ba0acc56c82d310aa07ac0b580d307f20e0c28b83870a1e146c25a857f09b2135c1f181151cbe0dcc15782ed02124ecc572877b050e05d42fd865119da1d2c66f8e52855f07740f5816b1302397c30395f7055e114c8ed810b06622c1451582591f0e245c78c4b059d0a039c7c14a2b849e0cf417a882b1f4239fc2a288a78b2a0bfa229c1dd03ca02fc4d7437386e6229cafb8452914f3fbc17690bb054e0a8c143919322860c342fd445393020abc4538e91006a0a8c7708259049e39dc2298ea4914f26040a68ffb1f2213b4024825f065a3f5450f82591e450dce8b48eeb1fbe45ac81d81bb829a0dca08ac58b07fa077442a81eb02d60fe428784b5022a229c8b48eeb162e3f7a08ac3e30b160fe42bf84b507fa07940ee885503d605ac56c82b3099a143c26c84d51456094c5918b05191e096c0dd825b191e33b48958ed7162e0452591c25303ca397c12d8159276610f467684870e9641c2582c60709fa26fc3c591dd2d59229e2c583f90a1e21541fe81dd03d605ac25a83e3114e2c8c1298f9f191e3c8c06e8b049647143c28d802d162e412c024825320fa26fc3c986f3191e01cc06e8f6e962f05344c0c9ff1262102c50048a78b160ff40ee885503d605ac06981e507f20e0c1c3850f096a136477f8e91191e39dc48a89af1e0a1ee60d291da88a7023c4df882b0f260bd437e92bf06790ace25a82b3068b229c5cb86cd16710ace2c583fd03ba079415988550b160ff40ee81eb02d62b6416984b507f20e0c9f4834504b2096c1f08e34868b21542c583fd03ba07ac0b58ad905a612d41fc836b07064fa44c084530af21ef43a787730f722c5c2058a6b172e0d144ff47bd966a102c59b445385a62624498898508a61b143de87790e9e25ba58bca0108a62e6a4c0c981170a2cc44cd8b8695b321542c583f90a1e146c11e48558b160ff406981eb03ba0fe41c384b509b200ec0138087046a497235ec6bd0d961b045e346bd968a1af45a44525a4d617642ae4221844208dc11082391d2a2b641ca8fdd00963fcc7e381550a4a215471445258a4a088456c83951fba3f1c7f982391d2a00bc9b986390e5252ec4bc8ffe95b3103456c83cf1fc23fe41ed8fff04421e4479388550f112c26017821729921c9c2048cd095b3088411c8e951fe62c2442a8ad91f8e05541168e591f292c2611082391d2a3fa47f98c8f1e4e3fe406e84b313092c164df920712e92b6611b822092db1e8c4bf440d8836397c7f443afa46638b2110c3af1e4e088420683dd083510361d78f270442323c7ff8ffd1fd216547fc8ff309662e52110c3af1e4e3ff41108e9509d20e5c1ce8fdd1fd23fcc3388fff0f423f841eb82511f4613a42ca922f100a10341f18ba48f4316541f293df081a20121d7c3af1ffe3fe43d08fe11ffa13a412d8fd903523dca3d0c2211d2a1e841d78ffe8f4313e41ea867128910ebe7fe83af1fd217ae2ca84e929761ecc39484c31bdd0ebe1108e951ffa13a4444839d1ffe52ec39391ef23e20ebc56c8fe11fba0f3c20a83e3143617aa1d7c2211d2a22247ff94bb0e4e47c47fe84e9075d1e2604794bb0f1215147b9849318d908867fe87a11ffe25b4110497984b6222a110c2211f8d1e867fe8c610e4e47c45828f2704423f1c272806b1fe61e840aa859512f22b647f44b059ffa0884528c2591115088611482208f433fcc0358ffd1f8e05bc31a861702aa28ca292c25d1e4d1036280877f23ba1e841b7852508c6103250bc04b005e38a410b8837068609dc10087270d864804b2147a782aa38a22f5c22b1f290ce63d3879285730f3ca0042219f2a17ac201833914a23c9c1c9838d191e3f847ff83590a8a3c9c2818049005e528439391cb04421cbc37884e9057233540398e59024a285c128963d1f4529467ca8339005e528439391f10bd613a45288fff15b30e347f083af8a8a023c7b98c6d075e124c7fc43398a06012401794a10e4e472c110872f0de2) (ReplayFast.packedGroup 6 0x203c2938fd082573f4c1018fcd1fa210f47e781f104623c541eb8fcb00e63f5c2ca84ed0bbe48d47e488030dee17fc8f8812a846301cc7eb82030bd63f32101c1f100e63f5c1ee83cf1e2a3f2c3bd8fd283e3147c0f8839d29a613ec1108fd10c1a08840398fd71fa6198c45a41f180e63f5c7e6859500763f440f8805d072e1bdc52d8369028a111c27d82210c1a12f43ec846e83e33f340398fd71f9236bc0398fd70b2a13b43fd922903e248bc7cc41f180e63f5ca4882511e29031e7e880731fae38ac11482ab1f6a224c30b963905d201d403b85950b26031c98641ed800a28da0f3d437291e119c70a407380e6079c1298f9904ba19c40f683211f9907b67ea8e8518c21c9c8f891ef07b610541f191d11f920e344df8fca83cf01cc7ea84e904ba3c541298f99006619c410b87270e5e47c437d808d006613e4444944917ba3f342be8fcb01663f4ca2b89bf09260f8c6ff417384723a12039c67104723a140398fcd07b605cc7da816f112627da039c2391d0a08b47c18049191e3c5401780dd00e61bb437c897504a63e620b9c12507b615cc0b941df8ae612fa0ddcf15053e3d0a0b4c03309da3cea0a3c125007e0f746bf4125828e04940f686ab06921ad435181df06961ac40b68443022e34bc12d8770828f079c0b481250376051c10c88e30dee08f20f3c12502d250b2092c125185a110c0f38235161e30120f3c125028e01ac61681bb088605a40f681df0d6210f422e8c6f02d64fa430381c71a82331a0e3c02f127904960e381f1024a08d462141258692079c72d81250a8e151468c898d1bc5079e0f381bb04a6323cb1d8d19190a2b74703412582d23954630872923ba1cbc37881470a060d246318203190a08c46f18125131a3462118c77b1c9104960a381e702d2395401780491c1e09941318e0718c21c9c8e58e2523de0cfc6f1838d1b7e0d5c403951723a258f409282010841080e0a3804904060be411041f183ce071c0b481f1046a30e401782311c9e199c10b872b2452079c0b491e51c7908c60b481bb04a6323c1188d0d2a1a31ea118c1690376323cb1d8c7b01ba37ea0f8c235046207c436e947a850731e46b74231805e051c024850303ce05a41a58c6f197a183429587ff05e61bc436c41f1854e30120f3c16909d251b20e3c041007600fc0b481bb03da077c0f38c6f02d632f40de8dcf007e31bc0b48cbd0d6207b40ef803b008205ac0dd93e908ba10bc1b381e7037a071c72f841b2909071e0b48c75190a31ec306888682d305a40dd8e5f038e077c11881e7037a05a4201801f09ea06ec35583490d6a07c44bf83ff07fa1e8c1da850f131a0f5425a833d04c108c611b823082d308dc0e381df03ce08c40de81ed047205a41af855f0d560d24351834b0d620a0c21e867f0c660cf4154428383da08e40ef823102d2071c0f381bd06be157c27a81bb0d560d241a586b10a5231bc22e93e923b6247c2ea8533067a072c1418b2d051e348a294c2310a520a7c1538d7a8a53326c23ac2a1044108c611c81ed0d461ac4221843f18de356c118435f86be380411b825b1abe0a746c1435f846e0d7c0e38c81047206ec0f681df03ce1ac40b88e4308ea110c21e8ccd037a31bc22e87b888eb35d41508e5a846318cc118435f837647aa0e3c1f10d6a1e440dd891b07fa25fc3c88203196208dc14f8d5e8377077c0dd839f038e080c0f6816b18de1ac41ca845f0a7a30c217ccd1318dd06ee0dd86b503e21a8c1a586b105f20e5c1ff8085046a278c31b908085f3051c10c823d038e080ca4e814706960be449e860706bd0be60e382590406331c1518d90838f19c40dd81c718ce051c64082f918f6140c272859518c61fec91493df245e52b217cc1c705f201ac11b8c571ab629720e3c2f9028e0124015867108ea08dc0e380dd00e618e439485292976393a294c14700921b520e3c2f9037611d411b8147009237ec28181c688eb0be40dd8671028e012435a81f108ea0e541ff8c6f13c638046af84ed0f4d11d617c806b08e90be60dd82f91846319c0dd839f1bf631bc0a382351abe185c48b42f9828e0d2456c8395072e30e42818671187e13942ca852905f21fec6069229131a4f7c60f4ad983e21ad40dd83ff13c50aa64eb81cb1aa506ee0dd825915b20aa458286b107360d2cafb82f295b30aa40dd8b0507362b641a481df03ce32f45ed833c85530e6c1ce8474837719c41ae839307360e7463783490d6a07c40dd820304c2263484a41bb828e0aa47278c390376331a154d49d028e140ca5081f30e4e1cbc8f786f1162e119c3758c190552329258bd49d028e140c0f9860d09d239646028c43185a2c3e14b8c0e960b07b41cd839d0692077c0a2816b040619c45828261131a2c5c5874b0583be0e740f6816b08862c1258bc14709d239645ff8c1f187e1dec6194b0f9c9e31ec71e877b1bb12c16338839d1ab6077c0f6816b0dba0e6c35581e7161e2c141814b0f8d561a8c33f4b0583da212475e4b0380f602040134ad986960bca23ac475028d29761a589d70a7a0b5a51bd47d286928ae20b89ef86ba10624f1c97f06ba2e9249fc90707f507060e08af4925b069478348fda5720432456c663178d218643081a7034a3d72430ce0322911e860d288608bbf13943d0426b8b0a09aa2b9c4f10ae615f406687f90bbe)))) (q (q (ReplayFast.packedGroup 6 0x21341e7838d29a630042788c5e881b153c25842b988da138c2948c4b0906320c36f840d18e231dc24e8c65071a317c67884f118fa0ae4600452988da120c2718c83081a10fc6358d6d18ed138e271840d0a520a9c65f45298a52138c36f8483081a33c43a38cc3199e329c24e838d195914a627186df0f2210341538cc889e312a4252814d2582238a271c6df07ba1e4401f840d09c60a841528d711b2606e46e480c18182057c0b1852889c71b7c3c883dd0f12138c3cf840d0b4a129c25487c109e24d1c6d544f1883a13c23e0c6df090610341c696630f5a1f04a528dd11c4e1274719479f881a16942418c3b185e310430696630f56207c68b8c3489c71e7c8f7843f0dbe0f743c48791090610342548c291c36385ca1b8da5071a138a3cfc6df07ba1e243c88727087e30a46308e1688db11b436fc40d090620f445e86df0eb2495c3ea8809054a305c14c8d85109e1c5c44e46df9ada22f2264c4c914cd11b636f846d081a10fc3a38cc324ae1f5440482a5182e0a640398c910e2e325a3a3c2a708191b7e36f846d081a1d1c6e596630f5e1f4c92b8dd48e8f12a425283cf071a1d1c5d7845b08b2078c9d14747879e591236fc40d08da12ac8f9878f0faa495c37096631c220a9c21f8cc288db120c7198483081a1e7c6dd846d188233c472882b90e8d11b6241879f1b76103425584a9094a012c36f83711bc21e0c1e787c508d611b4306814d1ca2519c667479f89060e343a3cde10dbf023c241840d0956129c1d5878f0dc21f54b31879f1c3513c625584a90dbe1e0c3a384f11b691d1e25484a50c1a516c2358d111b491b7e25484a50dc21f14b31846b0c1a385a278c371009630ea241c40d09e2096c338840d0836120a278c25b07b6120e1528d84881b103472e96510906346c20682531cb9120e4bd8de5127624b46228911081a39743a3848309e236cc72b88ed1b81120e046897b1bca24b4622802b127624442068e5d0e8e12ac25484a52c76379c1c68015003208846e08c3729260d5c02586df1c42120c1d78e3909fa05349608ea88dbf592407586de92f724442068e5d0e8e379c110892d188a00acb2b879304a61bf468d9429034a392a49dc40d1cba0f6c3a3492d881a39744448746922310343388e5c91db58c4a2d48e3895612a4b25440d881a00bc27688e3190e52fc3a387911cae12ac8f791f123a237041c683a91bc9238e20684ab0952238c6e0804b2976597c39348e38e8e12ac1c683391bc9103662288e3081a321c3a383cf1c961dec6f248e3988a1034643803309da1d1ca008e5711c637941c68dc111da08ac67b48ed8a0212ac2548055042e300c1bb48e3881a321c2558339867247ca206c74707ba1e241ce840d0546596a46cc0331b89233698083fe916b096444643ef890e0fbc4ca48b39e12201c8b14893ad8e555c675487d841a007c94790628307045c0c147ff840e58021a4c01f010201ec1a447d9822e2d9a3dccbf924d51e9e2e392908f4713b497282168f2f093c46f4771846a467a048c09104421d7614b800681230a640484169834a05a2399ce93125a39e21b9c22b06e51b76879877b22350dce6698086824b04941b946d9824a24ea35cc12512f5027e092809e8d6b049435c42c3824a0b0a358c12511d91aae0928c58814304940504577824a15da351c1251bf91a560928ca28a77049429d4461824a118233fc12519dd199e0928d568aab04942aa4649824a3222323c1251969154e09285528b3f04942cf4643824a244231dc125116518e609288cc8c17049446c4143824a050a2fdc1250bf5177e092879680f3049403c45bf824a1a522dac1250b7d161e09286488acb0494323455b824a190a294c1250c75149e09285b489ff049430544bd824a161a25ac1250ab512c609284fe895f049425844ad824a12ba237c125095907d609281f483ff19c413041af892a07fc99d9249035d119e147829f1f5d117e0928cb500422bf2063c0c71fa91176543957e889f034c5d14205840a07e453c442189d2383a20ac2d513b50d7e1708bfc869718dc29c847686930494106887c867f2404a1d876486432d5c5a142f98bee4f22174c45f08b210fc22742a98e1a0c02132d3371681098e00b827d16a9080e306939682e70ecc200412b8baa2fe2039c0c71faa08b40638fd502561e447e680731fae13b47c182391d0a05cc6e38fc904a23e642a381f196120bfa0b9cfcb018e3f540958fd30f223f340398fd70a8a3e0c11c8e85009200bc276821705fe1c9c39591f1245247f43318221087a3f3ca728409106d04ae0638fd51e2a05cc0398fd729761cbc37d80731fae04ac7e68733001213b450f412b9fa6031c7ea839b00e63f5c3bd8fcb079e106a063c0731fae04ac7428fd3018e3f341018f1529761dec39381f11f9647bc1e7838d1f9208c690a91d08407031c7e68fd302563a1401780731fae13b41ee94a10e4e1cac0f891ef2452480ca0984cf0442198c8fe8fcb071a24747d38fc8818f04ac7428c61025601cc7eb8e850bd6165401784ed0e5e1cb439486f10eba47746d787531f92031c7c141f18e52477439786f10e4e47bc0958e85005e01cc7eb84ed07263f440f38fc8825704ac1ae81f0825707c40398fd709da3f4c1188f1507ae3f2c2a282031f9a165409582210cc6159440291dd1012) (ReplayFast.packedGroup 6 0x15444db820514f629f42328a7514c64eb490693852bde55641b5841d14ee29cc5f28a7f057618fc2c194032b3e51843ee455194fa298c300967a87eb021452c83f50d6e29f21faca5905c61b1c4a5820706aa1ddc3cd83f506d60de45398ceb14f50fd6363894b040e0d543ba88150eee1f943b9882914f24a3400f81372c5e4eac35688fb10de29ec92d840b0576166428f843d06c20d8c9488d510aa20fd22ccc5e30b3218642af87a68d6f29ec1788a790d6e1fa43bc894b0d9658143f9831d11361c0c51f46b7929629e42fb925b264e503415d460194c6114e29e844308a515060ec967e8a530dac03583a088030f3c200447585f6277222fc057080110de150917a883f42f4466440d822e10321c8c0150036027c043414f829e231a060c03d0182361a119c6b704650b0e20f86f528a90ac61588885134e12444d64287853e11d20f0ce731dd23c043bd8efc82d338bc613416782160cac03940f98cfa059c2dd8337050e03e423682c709f619ec33b862d042a0b0c41c920d0d720a2c00e8021002e0784201823d07222fac0ee927d186205a20f0c5bb066e0a1c07c846d058e19ec33b82c30d7208f40f0816982ce16ec19b828701f211b427d867b0cee18b410a88c505860a2c00b8ccb04b2197c12788df076a14a440b816883c316ec19b828701f211b41c8806b02ce13ec33d86770c5a085446282c310724834145801d0042005c02f81e129a60ed43cb4391872e564a0f0c31d17d6077493e88f91442078416e95770f9a4b5496b41678cf616ec19b8287042a19dc27d80f9118a150423686010c5a0b0c41c920d05160074b108ccb04b2017c32f839102ce28ac4f1816f00d6441c04284370f4645e221bc345086e117c6b0861d14ca374c59a8d692d71117e5c48b3116ee0b8cb684167866e19ec02f820f08bd03e612c84fb0b760cdc1458017042a33e4b108021079a1b6c33d845f050e20e4906801d2b121ab435c80f900be1b8c1d08b4b02ce083a371c4fb0b76085467c8a2a8dbf44348888f4d0ef643ba36dc36914560f8235cc5bb066e0a1c66584fb0cf6017c10a86b919f208e422f91a1041d1ae62dd8337050e19dc33d8ccb04b218b4161863b06ba205c41c920d0cbe093c61881698a0e3efc8869065222205a47a64675934a43f22a7c99d05c625ca294c2150bfa0ed41b44519a38a583a278cbaf131e102c5d844e3822e4fa21e2c5192c5622341a442ddab9a27ac23283c48017002c16e445180161142255c00b233912a60058df8894f002c9b244a580164e2a24ec00b0e41075e00581d68937002c371449980161c7a24bc00b0fe9120e00587f088db19ec33b846e884b1b3c7d5440d9c3208340b581bd03ca0d221facb4d07410ec602c93ba875343f488b859522290ae62078b4284af02dc2bb41a78a1e1fbc1c4400b857213ec12b800b034e36ac1cc86da84af0ea400581a70572095c38884fb07ba534c60d843d0eb1095e1d481a7057213ec1cc8257072e126212bc2b9034e22f427d84ab191e12ec12b883d104e5954a7243a98016069c15c846d119e329c27d8399872621fa1c1c4f30a1e0e621bbc01f2795095612a867d06ee0334702425595062de412a43778d7219d425842559c0a13cc628840d09c1002e005825504af0ae427d81a710fe120a12ac2b9001609541ce848284ab0ae40058443087a32e470684f11851002e0d382b9083a002c27d86db08860f7465f94d30e8e30ba005c00b0f5a1dfc0d382b909f609543c883dd29a60ea212ac00b08da1eb43bf87af0f1a069c46784f1119609541eb940128b6232212ac1a7117a12ac41383b129ca213c12b883c801712ac25384a92c92095421384250016039426285a106ee1e1c3c186e70f8a069c15c84a9094a11ac23688cf192e13ec3c883dd1992534c30b8c07193a561c6ef82ab1c4a32320d3c49d08da0ae425584a70952129427d81a707ea125c5c68b7b170a23bc6a381891c5a33e40de8383188d125e70c82b9072621b46ed841127110fd60d3838d079e386415c886d2711069e0d3849b079e0ae427d84a7095212941fa8cc3195a10f4b2b8cbf19721e3c37087c50faa109423584970b42153a1fac3cf057210f41ae84e3034a38446ea83f52c91126e15c84fb034e534c36f8393073614a421e849b180e306c6148d7d0751126e24d87471b561d66b298da48e8f238c27887832cba383224dc2b909f6129c25484a5197e329c6648cc31972238c9a387830b421f143ea846b0936153e30396828a53069c36f82b909f6534c0d38393057212ac25384a9094a10f42948c07197232fc653854f0f6a325c072948b0326503c5ec46df857213eca6984a709520da421e801709c614a46038cb9197e153c64b85bb29160a24a07920d1705153e25584a701de349c3da87af194e1e341c69657195914a60d28e27186a594c708449d88da069c25288cf093a22f40d28a6b034e22f40d282b909f612ac25384a9094a2a144518a8d15120de468a44e3894a29aa24ec49d1179126624c88ca893b065c467849d0fa21e9224ec2b90f5659242414499aca6120e21e875888db110c15c43a9a8b6238c61d41a78572069c2218c4a84ab16c40778c54834f0ae421e8c6b2c921ebc3c6846d18ca0ec462987d318ee129c2528499034e316c1d48255190511b615c8c7109f6)) (q (ReplayFast.packedGroup 6 0x11ae127855c88ab083408b93a8878f1b3c530410f801e0a9c143810e8297052c0a6910c861b11bc1868564812f025c8ef43bd978e102c5e1438984b258aa1adc2a3054a08820bac03b00ba05d437b434f85422ac2016c031005a39a2197d64708d50b6e042874080c30fe41fe80610276241a146c4f52af64bd429f42438df61c2c0d288fc833b5094a144199865e5b22026c39d001e01341ee941305b501360cc800f009a0e7411c88891ea621e47a78f4b054e043c27d94d31e9a0f3c7a3819d0e4e541a0cec473051906660cc800e809b003c0268199887a0b6a028c1450ded01360078031015208ac11c8243088a13eca6983cf069e217c0d28199033a2d3c276835b01d635ac80f90f10a06541c2a2808f0e4e1ecc36987eb0b26163c02680510b5a16a4255434f89f6534c1e780a9045622241a786f70dbe0dc4876901921ba13b4a83844918550d3e018814506e243b427680eb069d0dc62768f72858703ac1614243801e090c16dc2a7021d090e0078889006202a427d94d3079e090a146d1f110a65394223844907c653147a242439ea643d4885911701d6090a13cc03104870694161410f9116043c769800f223200d4444911f04b2093c7aa906b034a336a118c1c30409043e889888b001e053488c8243223a11143c88f55034a01ac0b7823104f20a5c087427990720cd44da4243801e13a414b8007088a20e438b82f520d6096c12c911f11b23d52118c00f07360e4c88e90e922260534403400f84863c4c7e0800f1f760dc47e2877b1f720f3c0078fbb06e23f141218f131f820b6c3bd8fb9071a3edca5d872723de09e47e1865d04623a0a13cc00f1f760dc47e282431e263f0416d877b1f720e347db835729761c9c8e591ef09da08b469682391f02005c74194c30a12251413c95f51d5109e615591e70a8e33d43f582f504f216841468fa486e3090c78982db001e3eec12983db1f2e0dc47e183bd1f720e24a3c84ef0442095612a85d717a10ef627c944d04b615ca1c4c5ed0e4d0dc616d800f1f7658ec00a8f970d723a0c1ed8c610e4e47bc8f883710b663ee21b8c6b91d06003c7dd83db071a524c7d38fb685b7003c7dd82db1d060e6c7e184e9001e3eec1cd83931f863edc7df85bd142d0b6e007839d1f75090e0078fbb07ba090ca0986010441090e0078fbb0f223f0c1ce83931d0605bc7db8fbf05b618d41219437088e30c216dc00f1f763efc1c98fb7073a3a0c3c88fc3087a3ef46458243801e3eec3c88fc3073a58c4741400f803e100c36d8f13001e3ee4332891b06e2090c6e3839f02de3efc27a803f1c7e30c41de853105b62f3467f437184861b6c789800f1f720f5c3328dc709ea100c91b84db09ba091445a8bea84871b6c789803f001e3ee448e84dd0cca13d448d8dc707ae026c1e38e3f0aae55bc1cf816f1f7e312412c84b11115003e0078fbd087a08847e086db1e26090c6478fc50cc6199427a801f1f7e12cc1b883e307ca3edc28783890a7e11543588b9886e3003c7de843d04423f0436d8f130486323c7e2866309d659bc36d86b71e25090e33286db1e260e547db83e50dce19941ca8fb727ce08b47c0400f9f8219942398fbf04860e7c1ca8e831f6e012c1f284490f6a0dc400787810f1a0eaa121cfc10db63c4c3328fbf096611cc20e83a309ea323c7e286f90a1e14fc121870119664c5a380c6db1e262fb433482591f691be67e08fbf09660e8c201881b1a1e2e32373c7810f1a1ade4df86b68ccb1b6c789825d0cca13ec36d8a511e2519967e186db1e261b9c33292028dcf3f0c7e284e50b2a1b6c78983d71f7209449ef8f97100a13fc8ee8e8304561d4c7c046db8db63a0c35c8fc50dce17ac7e146e78db608e474146db8db614dc7e246db8dce3f0c06e822d1f020124b1986ed0df203744ba86da8dcf13a42f58fc515ba1b6a332cfc51f82199474185eb1e26094412c8f971f6a1b8e01785470cd21e8a332c4030a3e1992266c01f099a13544c946db84a63e5a35cc2391f8613a43388c8f1e262f747dc8f7304b6068a32ecfc50cba0f3c7dc877b1f8119767e194d309f60884019839d29421c9c8f894511f7219747df46b784a23e5a332c3971f8a3eec7db86651e263edc7dd94911f8519967e182511a0a3e5a32ec51f0b8e18d430684e7071a0f3c7db8b73073a3a0c0258fc10cc638543d887fb23de48a43ed8c1707c647ec7cb460184b2171c44545bd8c1a0d0a27fc54b114d05ce28784ff02e619722a8c2871af114de06e84ed28f220dc39780090e010fd6a7e82250b790b968bf866523010b6e91982db0a6e14c471642db87420d844c841f983f20b94a93420587ea0b6c53a820514b229e423188bb14f50fd652c82e304090b6e5318205129629e452c83f5136e0b9c234899b14f5081653e8a7905b615444db846514ea17dc531820505a629ec44c894b081614f452c95f710620d8430042db85b6252a2ccc4cd099e38ea16dc20505a629e453d899b14b1081653d8a790aa226dc2cc8a4914b20b6cb4587770fca0814b07894a840b29642a889b714f629e42cc8a4905b65a2c3bb87e514c608143648a7d1132119453a85f7022a503430084b908062f94a9e961a8c030aec1fb842f0ea21efa2ccca7b14f21664205894a8b3329642cc8551136e29e417087b68bc723c4935459994f2) (q (ReplayFast.packedGroup 6 0x10fc04f80cd00360174409818109c634aa04fc0cd00f64f2c05084df04c101f603e803b013e0da427d888a813f01cc01b839d174a16ca03ec35d006e01cc4f7803712fe16ca01bc037010a01f401b8361072e0e741ae839f0076033404f81bb03d6079402b8601045608d421e85b90baa49acb48943f14a652245b641bb87f622bc1ff409f806e01f4039809f019a00ec1ce839706c230c40b4cd292a7a10cc84c409f872e0e741cf85ed2266450c8a28c09224501f601b8361072e0e741ae803b019a110c21f807d010e027c483909917d6162408e9515291248dc0ff409f819a00ec01b839d072e0d84221843f010e0d7408980f507b230440ff408787f224fc07a8c0a80fb01f4088809f127d00de043841b006d021e0dd85ed006e0f3c0b4845f0076021c1ee83e3040608d411d90d907da0a848a943ed88860ce614f8072837700dc1ee8235037508ee1ee81450bda033413080a100e600c4121872f2975080e8a58f5b067244b20b4c5ed019a05a467c93f1006e0fb421a887f0b120fc434f86ad0bce110c21f823b11ca116410191492286138c3a54203887e110c2f682030e96138c8a28f590ef644aa101d14d224a4504101913c8bcf070c11a804d0e9636c2218d14f1eba44bc3bd914882d300dc1b2841a806f033432e86730bce00dc1b286ae806f00ec25d8cf910f600dc22284390862241c2e14037897621ec356843f181605a407a908d006d179e32e8673019a179c357c2330c01179e01d83d710f6179c1fc88d7088a10cc42a94588ce719742f6803b019a110c21e84fb282612ec43d85b910aa51640b486ad0ce505a693381688ce7033491388d715ea070409d93572919197632e84fb09ea0d942f686870ce61abc8a5964d22911abe35b86af0d62451235bd1470d6312cc5b746af915a198c66f84b3178519ce3439139226a475489d8663179208d431a465d8d5e110c039865d053e08d4038465d80760da432e83b7019a19cc03d802701ca1abc2218145076a070c03983b30bda08ac11c823503762f5401886b10d6e0434384872d114a52ec86c46b1888601cc30385db0b661ac486c90d7234e1a2e276868a8d6f01cc14f8b2c8d6336c42598a4a8ce7033401d83690cba0edc1da86af087a07042f680870c2a1bdc02b909917d61a7c35385d50ab619ca357c0cd0cba00ec1b486010cca0edc1da843f038208e42f682350c6a1bdc339cc312ba9199603d809e8cbb00ec1b485ed07c1180611a888a8bdb00ec06684f9111219c46478bdd0bda21ec1298235010e150c3ad83fd0b86553467c45ed847219c45ee8c8f1112094c2f69137225241bc274854b1eae44d4a3c8f730e4e2d848f8843f15d644c22f6c67112fd0b0e03991351eae44a45b0913100620b0a2f3c87b07fa066c9dd45d78e7e20122dec50103e516e669083fb0b7216ec70e45b3853e433a2d1c5d90be915ce1da8d20837715cc22181ba8ae73d0c1508f5e8acb01cc14f95a488bf017422f4401920e10022a1c19b0d65129e0c6966888bb12743a4826888af0ff46b385d288a355fc22e8bba85ff37ac1ff428d888601ca13bc1c31d1e081204fc09f279508064c58949130a25bc4c485cb0ce507c69ed8b9a81b71774b518a5e81a71a7435286ad17ae1592038c07104b215cc869407181b2036c1298f4d006601c476580d304020e5c0f8420181a6036406d824f21a6094c7a68213006601c476581f100ba080404382a30142003a100c07100763b2a0f8d10f22224384a3885b321f5036e06d80d30bae16ca06dcf4d20ca036488780db04b6434c01994a10e5e1bec13b40db81b2443c87d90651e9a49c488840d380e23b2c069845729a5034e87d8e5f174a03643389111221e43ec00f80711d9600ec1cb90e101b6080469283fb127e034c0f883d8840301c4765839721c203643389111221e43ec122809b00fe07c600f8595174621c400740db80e23b2c1cb90e101b2443c87d8671222252447a640d9a42e01c603880d9221e115c01780db10fe246c647822d21f643bc888910d203a1514276821705fe1e8c393866323e2444c21e910529ca1024a6441df80c20a3206dc0db222201c412890650a8e036488784ed07360e5411690fb21c207c480e40db84ba01c606d867101b6096c06c910f045a407410081df00e1080606c910f0402036a13bd4832219036e7a680d9221e444406d853721f508061ed928081b716cc94040719e9a43ec06e804921de202c03886fb001e1cbca5884ef0886444a06ccd650bda44442de860104ee164c2c7839321c208047a6802b0a02012c1ab84e518c2545c1a188070e4e036406d91ef286e179c0938451105a125c9f285430b4508062de86010726438402583570bda100c8888d6501520944832802f18c2545c40385470e4e08048f7963d23a250dc0658127094d09de30085bd072609dc87046018bda444487d859518c21ca48ee8c6309860bfa2dec5ed2222115c2de90fb0bd631847a6872b24524f7c25d90ee8b7b01ac2f685bd08ae21fc2d98f4d0ff225f40b780d9165e2ae45b889f704d64934b4545eda476175c87d80dd04a6574483245d78ce2379c007825b0546434a2dec51f148116ce1e783dd0dbd166e1e792808ae70a8c69585578886003a298ca190d5d06ce0d981b703e913761e783a0895727a4508859b1411) (ReplayFast.packedGroup 6 0x86e3678f7483ff558c5ca41f5819a22fa0dfc0cd0cd506ee10986aa831b1ea4163830c82d3088400382910121053e00f840312fe0d941d9818d257a0d9c8e3414b87fa1a9c97940c783b607ac33f4025869e0092061c1ff0ecd002e49989e9141628340058a110186002c508832d13d1030e96980e91391002e499805f040a28344f486cb06564b643bb87e50186282c627800b12a5030e06189f68017002c4e440c3855e2204050d613123d002e2c289e9141e002c15580a120b1002e2c280c913d2081c1a08a0f0d8e220c16f89db2d8e4f44b0b87ff00161ddc3b7808d0a9200ac9258825043601d436b86e9025258f40eb40a18b0a032436386170a425b1cb0b87ff0ede00ac9258825009222dc9e24097829a003a00cc4030742004e00f8403000200ec72f8ba5072e02140098071189e4f5417388951781004e624836102d1000600c928100260e4c1ce80010c6a5b6401f844302de49ac1288259012e02841228bd7144e031c0a5829f112102862ec96808003006494080130c6a110c1c9839d198210f4b6c83630002007c93586070d7a030c2fc813d287e05bc0a580a11c8a0a7c17095e9081e3fb20a5c6bd151e28345058a11126627a44e4832d01d20d4a061c16f151e08f410c81f500e224dc1aa87730eae028450382bd13b502860078071029a46d42de8ece8033052c00c8013086618d4935844301420e5c00f8cc1123e2e940dd80c303ca07743598c4f029e01ac221800f00e2042c6628205037e06f418e80a90d7a4be449b40a1829618d4221801902de313c00f814b0c6a110c0b78013074210f400c823d00ce02840a7ce4505c22252050c4330c6a110c935801300e2003c0a7814d1d9e16541b196d9287e49a476640198032110c009967b003210f422180a100e20a7c7f140a18296176493580190b8e004c13981f52d7a230c2fc920d027a2a3c49b8e4506c650fc1708a1105f6282419680a084e710cc0a5926b0032110c009800f21f209cc228814d072e007c66090df123e331422489370d7a585cb6880c303762e82139c443001e49ac15196d9219e43f45d38926829714f400940d9887a43e200ccd8f00250056a0084508027052c6cc9281002618a472f89008027052c6968019002e00540098d9928024a0427a8273087a17542ed80d91cbe1d92166ccf90212115a06cc62302de522c447940f122a50c432480d91a4239145b4845105f645d2139c14b280236640b7863304e617e448a81f501b1052e31a84fb088610f4a09944906d2005400b80190c6a176c0b785c724d610d434e814b03ea483448a84471c32070c16683352915111e2ed820518422e9c15d841b1cbe45d20a5c16f00e2003c48a949f07ee1a8415d820513e63b340a584aa886b176493586370c5a17dc0fa891500e110ce338841b08650fd61fa8e2a886713e4338825b04ba1fe40e182051cbe2d82215c4ef09da461a214d11f054e003a20ac25900350fce00782a321b10eae435840b07550fae06482070d965814726876f0a3e492cb49823c877f161437f870524962064b4c826a8763540417082e314650eae58983aa85b30b641718a9a85b32a5c16c8ab487572bcc16c8b6286bf12a43f443138d7a2ae4597897d16e22dbc1898b7501d25812197c487090a078c9de41f597fa0d7c20a41cd8116075a0d3c5f90a7212d206fc34f1a6d00a61ca81a6800b000422183b1006600140178e7a800b00bc1d8800107c600a40e680331cee0014739843f1ce2037c73591e328de07d206fc3e307d6037a0fac5a5089210a20e6c59b005e10fc01980df9cf639b406f8e7482eb057c0b181f481bf39c42d2817480530ec4000843f077e00bc0198e7b1ce639c47378e75096600a406f4175800a000c239842b23ae0eaa014c4f5005234b401780331cde39cc73a84b3087e39c42d280050c0e23bc19784491cd6143c0e683d5262e05d473641cd805e00cc21f8e711ce616947378e750966181c002832f089239ac477890f2a260fcc33185df0399037e019802f1cf616942778e73000a181c31a8e7705a60cbc22384491cd64bac73196af0d121ff44078985166a299c06486c101bd0efe1d8835d000210fc0028607005e00cc73d8e731ce239bc73a85a509660cbc2248e6b072a305473b8671005e00cc73a9513123e165445643b1847208d400084430c69075636781d508dd05760ae83b08477072c3a583be804f241c013823b07f910062218d8e80030004200417588e62e32000d19f047200043b880350066467c00280030052181c31a8f2309f610f427483691e3a3c840ba8889079e3c9478c84732c6a1e3c3c586e123ba10ac262852a82eb00d401987710c6a00048cf8f210baa176c21e8f1d001e49ac88384b311de0a74147801b1e2253dc4478489170a1d2c22481751e2d00063b880350066467c0008607072e0e7c78b86351e461404274852b0fee47bc1ba8449087a3c72200c0352b310fb6a9485890b162f321ecc01f0832100420d4305872e516211dc0a303e908ce2ea8cf90961080e9f4807083ff1f94a0140a18d82159cb3b409f8c8209bc193830480fb3174955403784662c9c987401b846a00dc00d839d0831006e01b89e30472006c31a84430b6601ca00dc03700fa110c00d839d13c6279200dc01b00fa17b404f93ba803700ec2f6807d0886))))) (q (q (q (ReplayFast.packedGroup 6 0x4e721dfc4f3144610f435a434b846e08e4189c24100e21364221800f029a002a119c12b099907f62dd836c8257110c29e823903fa05cc26c812b05ae18a4311855309b6007c11984030a6614f427981690ba625fa165c28f1f5904ae00f812a8467084c00f81fd0a6608b411c853d04aa188c31484d9046e13cc1a585530466110c228879106ce0b3c16b8173846e05ca119c53d0bb60c4a109c5330c4618a411b82130aaa0d2a0fec53d09b2260400f85330c4618a411b81fd0aa60d2a0fec4f7003e0efc25a82cb0a1608b429e8255046e13cc0fe813908f907f6104825509b213cc28f88f1046607f4247800b25b628541f080a91095142e29e84d9126112d6165801f09ee14cc116853d04aa188c31484d9046e13cc28f84b50bb62504104834b0aaa154c23e813911e22f5c4fa831d0a1512d600f85330c4618a411b834b09ee13644d983bf0596007c116853d04aa188c314823709e6147c2a9940d08fa04e4478823303fa4b6c4dd447da3461d9412c890e877f136429e8a008597007c27b8533045a14f426c840308320efc4f8847d259e20c418e82ca88fb13cc3118533096a28d411b848f0a5e28a21dfc53d09ee106420184d9077e18bc28f84d91256161423e88190fca13cc3118533003e12d44a08237280624e4297c21f04650efe29e84f7083213cc3118533003e12d420d84030472095431484d9046e147c4e382090d9216140648d3f150211f41df881104e6492c054925f047e098418e8e4704be27d424789ed07760d2a25ad6290969142e51a8e4d13a90b2e311823709e6277c43296750596078c09c8555268109a60648c690ffe09a43b744f78a7a13644ff41fd83fa2a020b9c173012e01c226cc2370472110c0b744cb8bd20f9683f882f196d0eae1d5896886db15644eb42cd8196160c92292ec84f31614361859c848301c40b983951d86110c00786711da208b474c84ed2a0e1c9c8f785ef06d905ce0b992811d8e397c0b9c2791d8e0d74221800f1d9a0b3448d8e67034a01c40b784b307ca18a4311855311de29ac5e685db04820cd44d5850b02e653521f2c4f3099a288c29f84d9087a1ad49f442cd86ba3b14766844304f23b1c279807109660b34266853f1d8604241f28b7a859b0d7422180711d9a09e476384b31d8a13cc477843d0baa0b345bd802907ca3b0a13cc3cf1d9a09e4762444f8066217213cc4430f22003c733827906db10f4764427981d609e218bc8f30c6659940ea9290858702fc297420186f20ecc68740d581aa113c4d540178ce2005a0acc23506d9005e0ac844309ee47ac2bb82eb040215f433e8e5f06d2005c29c4201846a15dc0ac844305e24994647840d087a13dc8f5801f05a6157c25f8ce30bc232ec26585b704b60c5c0e582c30e961634100457782b2110c64791eb003e10f42bb862b0c4a176c2cf85d50d2a12fc1b3810912fe096c120857916c20b0c8ed81cb15ea223c6ce457782b210f48f590b3088613dc2bb857905be1d522bbc44309ee397c2be8ce304b62b922b3c1cb0035152601d84f71246110c00f887b10aa12ac2dc8b29071d0afe2a48d210a360afc32a4549a356239a29cd58719c1138e55387b71581137e57885f116a5134e0a7874a899b13d41ca95fc898b13142ed81590bb6007c263833b1899131e326864b0f7513162ed9222897b102442144b1a6320812081c1310205065662e81951a4112ae01d91e0890b51643a0863883e307c44c44475847205ba12ac25b04a90f1608b83c484ab19c412a807d0c52188c2c380cd0a6608dc279847684ab15f412a445f838a20e4a7e8b1e88af335c2f7434d8d8e0b8c9b740a18ce20282134d24b0e8a09a215cc5f30b89095e4c58b9908d22cec1738456843f194c32b87b8837306e47bd8239233608d405a822b122e41520dcc235037208e48ca80b50c6a2dcc1ee9187233212cc5cb41b9810a08d488f86f7073e465405a9165233606d470a87f723de0a7c110822b20aa17bc8c541b589da577a0d8c1b3030106562878c50830f509ca5d4079832a01e20b4c23711a5055e2fb9544812302441508168827f4bdc3e592e88173209498a8268816f045cb3d403d90a2522201bc229016e06e40668577017e02dc05c8403037203340d881b5022e02a408282d3007a181c1768417083614f402f935b07da2e8c01b82570bea010c09f81ab023e110c1b08251075e061c7058b01144e131c23a8f6d1e6e0ae4317834d0ee61ddc387870502ae046c989806f018a087a01ec0bf016e02e40dc80cd036a045c01e935b174600dc17990972af1095e0dc80cd007a241c64940b9817208dc0dc80cd022e095c1768235016e15dc492844323ed095e0dc81b526b603340d88257097a415a12bc11705e6181c05c82370372033405b857707423d9c128825d030e57eca0e40b9846a06e411b80cd0172095c1d040b9807a06d40d881b9046e4d6c066811708be2e8c05c8e5e88bf033403c897f2132241c1f6905e88af266c5ce416b882e57bc20d40bb822e08340b5887d017627ea223d3b725fd10d64599196816b4fd405a8070881f0bc46c743c78c7601f21c0c34f243d0d5632c8868861b134c2cc42738816598209fc13f0701024e049827285f7176c1e342df81f2338a131c02104c50b1e1ee8788857b0bac2664291969a106a139c2eb133d) (ReplayFast.packedGroup 6 0xe8c0b18161041a3cd409980dd026104ce76682a11e1104c64a4896f131604fc4c1402185e20084b3d840100430af4010841b08320f3c0988443003e18d427a843f033652e417285d08263008420d83cf07ba0af400f816d02de1acc251805900760b74321875b0bb6084c935831706363672010c021008200ec0b74021826234b401081330d5a1a7ca1982390d3104ce09984748043007c010801d24f904c616682bd003e18d42ec84fb08860da40b6816f00b204c446b897f21620a5c7f242cd803e5b6431a926b087a13ec221836902da1504423848902710af617882bd01ea0104221843f0c6a23cca5c84f5059a1bbc09983d905cb143c24241338082007c0b9823913c605c409988d6859b0bc415e844311e618d4020801f073e0e6c1ca817123b242f409a88dd13c601848d693ae857b0af49bc82cd23490b76b0a816e859b4de464c42bd85e21aca0dac4ef036907066798fe68247558c21781c082430d946a840118242048c0084293817e1032145c4d70a222f2a085c9c5021628ea140c2ed11a109a6583820284670cdc34042118cda0cb434741fd802e0a020f6d2cf1675071e38d80a6836f3d8c8aa877b22b9061e5128be717c505ce00a844313ca061c2218017087e07f411b81b702e641248209045207e169453388230e6208d46308e9c82e7110c00b8187087e07f40db8235088608dc0c3843f03fa005c169842b0d0e05cc024802f29621ca48ee81ed038e10843a9898b0d8616141348b3a83fb005c89d9139204e44d489884eb0cc6169411b913b23aa44dc29a86a883db0a948c241b790c60b920c3c229070d005600a822900c300540308071088610da030c4430452018411689ca80c713d429f40618452018c21f844300c218d429e901680c3018c21f900500c230c2031c061087e110c115822d0c6a0e8449293e908b2116c34e86a500c6145209cc2bb06ba1d2a030c22b022e10fc221822d00c204e490681fc8273146c03384430c6a1d0408b8211071e4a741b0835d075e221c145918080c31d04b178635074229bc5cb8b891ac2299424a856f173d005603084430272412400a82a12035005600a8139208a110c824860d002e411c21f903f0b4a096479794bb0e5a203c68b9042827304e40c3860d04b6071c21f81b704b208d47378eef1dee52ec2d2872d101e345c77941b7887e0a8412c90f921fa3d2488080ff8b4a03fa0c3c139088600540db89cb030d06de07382351df1061e221813904b2245c7b54139888600540c380170271061e00a918308864614127825920f23da4a5d872b2452305c8be4139a30a0a8487f406180c2110c8bd406180c20c3c21f8017002a010407a9177208245bc8bc84e70a0604e408e952f22ea065c7b28663084600cc8b38f3b20ee0c244c6413989ce05140b28e591de103fe0c38d1680c30a840384015808210fc11b8015003e110c0888239046603fc26683950052181c69c88f31a5a018414289e107aa371c17a83090b4204e40db81ed20f63dac8c38cf523ce1c9ca5941ed83da0a2e15090fc83db07b4150910083db13ac68b94b7104504e68bd917522f2340483b40ff846e0efc00a8237088608e46ac801f022201046d1843f022e08cc0a284f50a3e03fc6cd8d39057a04d409c853f088e0d741848671066e06dc15d81ed051616948c040ff802a08dc2218239008210fc119814513c216840f68ec71df23a747778ee70c2203fa0f6c293059a07b4150915883db07b41509048859b0a848b94293a03643e486f81ed889214240f684568467051416682dd04660a4c824900d206a40fc308967c85270e148b9829321590e161c28611052603fc8514385800e112c8ac42dd803e13341ca80292cca23cc6968061076a0ae45fc42cd80e245ec14990ae8467406c03890f92112112c86f4015846e0f0412c8014836f3b1c77b8ef91de63bbc75186111a65005602080f3087e13d418e801504b6007c317823311e614f429984251a5a243ca0883a305ba097c06f80f5003e03cc28f831d023a06dc333909905ee1b041c28985172a0b345bd438585ee4b3c24789fd08ca33a216ec13b070908ce00a851f099a08cc0c980de8467288411982dc878308dc1dfc071002a10da1c3c44313c90e0e5da879924b50db63108df519f2358a1a5c713172d0c5e19e8566862702fc24042b3853e0a3c7d8428ba3124a048b841fd8c4205bc088828901bd068e367831682e70a9477c412b851608dc0b98071025613645834173825613cc29f850d144607f406684d9002a08e41c185c70a3e240cabe93e92b961ad4220962b2aee0acc0b981a314050aceabe890483fb07f4145c39b002908ce72688f883fb04ac1e3401589b208cc317801f04720054279812b045a08dc1ae844306ce288c5ea89d703f908ce11c812b09b2141c11b831283fb04ac26c85c70a3e05cc50189e70347132c4ec407d836601945d140238386002c13b820503460554610401580fa08cc011812b09b208dc2798015045a07f41c3401589b201f41ae8443046604ac11b83c100160acc00a413989aa008c1e1931680fb04ac03e8021004613cc0958c5d045a288c11984d9046e04e42ad865105160db209cc4d9046604ac31d84f3045a288c011823713ae15648d68138846708dc0388233004604ac26c834b18620d741df44518c9e)) (q (ReplayFast.packedGroup 6 0x52c00d41238176049468180a902462dc2092cb37173a04945b88b9501762e3c247831d259e100c10593350abe0cd405f8b1d055a0f82092cb37065a006c07dcb71024a03ec0928987172a2cdc36680bb171e04fc5368d430afa0cacb0292cf0eee100c2c6876d07c2052e19b83a326062c7209fc05f024b261c5ca8b370d9a082c05d8b8f003e2e7431f848f024a048c1969605266a4b3c94587770abe100c4bf876d06ce0f843ec836507460ed41db8a0108f61194a7a841d170e589457a4125817602a405f8d0282472e5405d8b8f173a123c59b820b14da295409f9335259e0e8c2af96c0819b2e5459b86cd0176033207dcb95166e1b3405d80a9017e03365368d43019a575c5cd8b1d0bb615f411940cd966e02ec5c78a6d1a8605ec1a640bb966e033405d832d173902ee066831d130e2e5405d864f0efa2e6c38e8a011bee0cac53640cd930e2e5405d95c1019a03ec5ce8b710766528c2178b8703fe11940928a0081f703344c38b9504121b341a987770fca02ec99d8a6d01f62dc2066c987172a082436683530eee1c143f280bb2b822df420c936b015203345ce933b14da052c5b840cd972a261c10486cd06a61ddc3828b7d26d602a420c801f017657045b882af08a20bec1f0836506ce0ee409140bb829e370a052c2df2d22561a03bc0bb015206b486b801700ee02941e78430814b033405d80a90149033603980bb0152074205dcf5d035a435c066807707a60854039914300360914770814d0176002a10ac0372d6503360d690d700ee0f740668073018300dc06040cd820a006c03b83dd1dc2450c0a6800b24ca5b84a3280cd054e4542066d14900ee450c01f83dd225e033427d843d073244fc4a7962f224e11cc2248bac83a3218411841ad835a0ce20dec35d00150296052808e835b110c150915080ef006c89b8077010e453a03bcee1226e157c27681bd00ee08f4770902f009213b401782170e5e1bc40d68245006e450c6898072835b13b403b8ee1005e085c3959229225e48d439391f1205e44dca648409137e06b20decf5d011e03749f9950a80ef3b840de825109da3b8401782170e5648a439786f10e4e06f489b907323e23b8411490d703a244bc4df9235081201dc0aa914283a308a486b8ee107ae091405d914302aa002a0ded1370a6e3d720d6c25120e50296052801700363b8401590d708660f541ed912f226e037412990730a9621dc14f82a102da0bd40398ccb22a1029612e8f5c811f3d74082914f29761c9c39591ef245206b4201808f037a41cc00d838d014a3b8489383e308863aa48a884c3106645220ded4bb0e5648a42219151182e45220d6d1371eba453c00d85371dc1023ea5d872b24521cbc37d872723e213b4019912f0ef6023c2a2944f28aa47cc91a856d2c6a07ec0bd8583035a1c548e6419189f60b7a033c1911e36019c1538f6a80cf04ac7b481911e360a5c1518f391eae16ec10a84fb03223c6c01a82df087a181c44794f703e624f414f84fd0a023cbc7a48bcd03763d840338caf253a18ac3128553057d06462218f6b002a0a947ab414b829606240de933f24fe10bc0ed86a5032202f444f93e2837b0b3495993e905ba0be418e82fb05ee0f841d1814b03a2062417281bd03ee097c36082bc85f3052c0e182e592fe05ca16ed2b327d254543e780170c6a096c0668bf8859b10f4959825f27d2176c17b86c12ba6052c0e88189281e121ca0e83a3057b0d4c3bb879b029e4d3c5618bb512b1052e1d98ded029610fc4d541d191d627e45bd846903a22dfc12ac18905f24e7c0ed80bc824b007c4c38b95041204945368977098a045c1068b1d283a2e74967848f26f22e3c57d969f28362e1a092cb95032e0cac9678b71092a350c5ce864f0d9e247c9688017024a15c436c4195868e1172083c01f27d2538c8e08106831b03d40c6410189ae08944f04087810e19c47554087859a15d41b3867112fe12fc00f840309f2005c0ca8549095621ec42a816d0242040418285c3010e1aca0fec01d02760e3a0cac4f9097e19c415e82cd05ba0d9c4bf801f0806005c12d819503fa348449f85d50872021c44541fd89f212fc33882bd059a0d9c16e8195003e07f416684bf002e08f412a88f303bd07f600b851b1c564bac13a95b704fe23520cac25b080625fc166801f002e065411e86d103fa4bac13a83f512fe007c67c85bb176d07f6a2581fd237d0b76166857512fe007c20180170e6a0ff41fd869f0b1633e46fa92eb08ee317411e42bd803e13e4338897f080612fc64782dd19f205b42dd82bc85bb03541fe42cd8ce2397a15ec403097e278c00f84f9002e03541fe83fb0d3e1a9c2a695a70b160d9c0b6810112f20d744f1801f0806045c2558477202e156c11e41df803e100c1ae836703be278a0f6c3db086505b60b6801703da096c2b2416d888605b2109c56503db0a740eec2a3001d05b600b84708267008410681d903ee007c082804102c6114c22186352cca147c696843f034612240988403027204cc549816d130a2cd45ca86cb1c9a2e440bd8ade82db297c5488e4d148d04ce48684b90fbe1fa4923877902662524676960514ad04ce0998ced25ee26f4599413399da07b2098c02102c6114c221966503b218d421f8489003e010469681a311e608340ee817312fe134c85e83fd1b8e) (q (ReplayFast.packedGroup 6 0x161406486c9041233ac1f4849505690be65a28aa90b0a25c406481450412236ca8e84a71a6a34fc05482bd8fba1394925875f24be209428182b3809209ee2a3808d005601d436b86e90dda479c3f5831f04f6091a144c26f165e0a14313813708ba066c3464285826659ea137c085165d09a6182891e84ab342ca8e86930c3d094e12c818284371a4ca6d41d58bb6086c3188d8103a9092e12585db002e1a1a125c5db0d9e115c34141678a6225340b3897284870b84418424189ca341a11dc70309710856316846f0a2e092c15e4143822e050a100c4110401081e07c8c7283eb045c1874123840e048a0f5c237048105862678160837306e478641cb8062090a0e2c3bd133106fe0f283ee834f14cc0d3416189b610e2083c26f1d59036e09980628153102c28c9658814f5a8c2ee825501b502060b680a7020e0a2426b84d104a60a14ac3825b03ea02040e280a88103029c0838289050a19c426884d7002e02043a0825b04a628c209dc9d70405041e00b80a7027610cc00e82271c6e559426b82530afa096c5b6869b0862182c083413b81ea005c3388081014e071423b8444814f19c405340a9945a1112053c0a70866005c2ba857b063602a4116886529fa4bfc0f181db03d6199c09d88f305fe37ac4bf847a827710cc2bd80170abe080c9f4847d076228bc07e862f1a6902a6219857d0af615d412d80a7002e18d4054822505f254dc13f920d04d20f14a0e88970695041e00b808707b62792054c017010208f2053c0810866005c09585bb0f860be2040c433002e12d409581070396176403d8081014e100c4bf83c3022212d40958017039649ac12d8107078a10cc2be825300d6150418c821d0151029e083801704b6020418a8433039612d4095926b04ba094c05383d1056604ec2a081c708b235145b682128277041c00b825b0102094c03d84b5062a1cec0df812b039649ac053843307a20f541e2857d0475029e083801704b6020403d822b062a10cc0e584b5025617642be80a708b204ec0b0873b2345058600b86b3097e0ff209dc215002e388c1a681d902c2351417c85a302760e2a053c25d020e10cc25a857d04a6110c00b86b30a8212fc05343158396041c140c22b1a71072e00b8107086615ec2ba81cb04560ee20e5c0170396229403841cb820e005c12d83c5086615f403581cb15ee02a20e5c107086612d42bd8575087a0efa083c22b096a04ac219857d0af615d400b81cb2776017414086d1020d0a062d182be839712d430a843304a6096c12e857b0afa072c095801724d60a04a4584ac850315ec2ba82bd24c60c5418c82f90512078c14041cb802e2fbc67181c303961592083c15d00724eec58d805d13ae041c03844b5802e096c043888913c912b600b8212894f102c68f960e89471cdc5fb860e891324a458891970c224632242c7bd12dd0d2e0f8834a88fb100c4b6447b802e096c4f24477825608f223acc9f094d11ce099816e88e308d42e38105120111861a380c90931117609b93010d19009e256802688b70a8c14f90d484ab081c4a8401f803e095206ac01f01a9048600f812080fb007c03e436d803e0db222cc01f1605028600f80a08347007c0d14457803e131a10fc01f043d114e00f8da283ab007c0ea41a7803e069a228c01f0cc9111e00f88a08873007c2b94027803e009a1f6c01f07d910de00f85428863007c2f1442b803e415a20fc01f083d0ba600f82e8831f007c0c74425803e3822167c01f059d108600f86b485a3007c168440d803e302a200c01f10e90fd600f8ba287ab007c45843d3803e50fa1e3c01f21310f0e00f88d68783007c48343bf803e1a8a1dcc01f1b350ebe00f8460873f007c5f54387803e268a1c2c01f17a90da600f8af486c3007c4aa434d803e190a195c01f128d0c6e00f85fc861f007c4394309803e11da0cdc01f03350c1600f961281ef007c07b42f9803e56da16ec01f28b90b3600f8bf8857f007c5e642bd803e5892159c01f0eb50abe00f953c855b007c67c428d803e26ba13bc01f273d095e00f939a8463007c9214215803e46f20e9c01f09c10746879859521e900f601e826081ff0acc45440af88860132054c01b005b02a401681ed1dc500b60e88e69015e01dc05484e51dbe03fc1e78ed70a8a00b40e98ee50cc615b4401843f23e22bac76d41d3888600b60e88073005a3a3c05480ff079e3b5c2a28e691dbe515437a86fd23e2203457588331db610f477240ff83a239a476f80af00ee09dc2218edd1dca183421f80ff1db507460e882151dca0a9c03981d301823b0210acedd015e01dc27480a90886504c0398393087a541c76a83391db61c9c2248ec123de1bac1148e9a83a30f74054c0a9015f074411b8ec0815302bc12880771db202a473440af9db202bc0438ee2815f3a8476c8547015e01dc27485950ad220343989507051902be03b84e91d42151c76c85950ad220148ee8ee51aaa183476e40a98bd6021c01980a900363b8c06e820b0daa1cbc00486fb015d082e2748c6128f239a20e9c2a11dc90746150812b1dc906b688f814f853242420a5cb9f04ae281209fc1d329dd049612c92e28247082459a40fb92d64ce2066c2fb157d02ee091805f16e22e5459b86cd130e02ec5c78a6d1a86048c07d857d019a02a41959605259e1ddc201876d07c2) (ReplayFast.packedGroup 6 0x8e487f84e5010e00d400a8173072e437c02788e90892279422090f8809f041487f80710c1a216a01ad0eb0a8a0d6411c90ff09ca3574038800f006a02bca50872701b218343048613139610f487c8129072e437c28088710fd6163c3d591ef006a151407584490b5a013c21383750f46125c23c80530156067c0eb4129a1d601c40f5843d21be43e442b90fc81b308e487f800f006a528439491dd09ca385486f839703d62402057c0af001e0364238910281b3003c01a823921fe139406c9506815f003c11c8607139613ec0a74087847243fc2728087220602bc00780350252541c0a880d982b203ac06c4159847243fc39787290e1647740868e15028a1bdc86f4151801e13ec303814f8eca0a8c16f801a8253065c1228674815f2164043c087002a34ea043c5c712010136011839d009a05741638081010e0f3c1c894d3087e133c22883cb29fe06fca0781b126a5021e011804d00ba0b1c11c80af0456021c7a88f2b1eaa3d1c7a78503084610fc7a540878046020402e823900e202bc276840329761c9c39491f123ba021c88a848921e21a2c70a8371107e04a48f94087a9761cac914872d101e1dec36e90f70cc6132202ec023010e017203dc35d27a901760118081220201c40a890f502f201ec02e86f7029e003c15381b909f612ec88b84810f423d4a0a7c023007602040a7407b8046020411590230076439c0ac807b03ba003c0a7c443072233740a781b883bb008c04091010456408c87381590076041415386b3037213ec48484bb222e12044bf84d307fe4c141cf415980460204038861502b210f4885852d08960aacac3909082f3008c03f822b004602041cb90e70472446c0a890f50076408c0ac84fb088605e41f18a1b23de1fdcb5783f301fe181c16f4179801e00d4873902300aa0d5c038835d087a0e1c88583c90bde03ac044947682b3008c0408239223601c427481b9016a0a9c70a800f0fee47bc2f7815882a3008c0a88179004608e40408151220208ac1d181dd03d618d405a81f083d71bdc02e803b088610f427d89090d6617fc1b685c283bb020481191010472446c87393e723de1fdcb578607016a13ec22183f305be03fa0bcc2390102446c1159023220213a41cb90e727ce1e1c8f787310fee5abc05a816b842e00d42ab4159887e442a0a8c023010f08e4040911b0456408c281804d088602d41638f53006607ca011c0871d8e008c0f68ed0804705ac76784ed010e3b1c0118e9f02f2399c0388159088613ec0078399087a541c7618ec910e21c9c1ab85010892164c8f391ef13720dd4375836f0b5a16a4004815128e505660bc8e671da60a940ac417980463a7ca5d872f0e561bec9148ecd0a8e20cc01885571da505ae0438ec70f224a040bc8e668047093c1288e6702f200b4011816a82f3021c76383cf1d9a1dec762417789ca16aa043c087049e05da043c0871cce09640bb4087810e3b4474f854702f207ac7698d3118d905e60438ed11d3e151c1338ece80630694018942882ef05dc76982a5005905de016844303b905ae1528ed282b309640164023888605bc011412983f6375a08dc5890ab902ae35d863f092619bc41d88351052120c2c7861880df00ac03694d680972aa48548b4512e22d0c10488db068e0324055800b00de012c383811b01c6052424c404b968602ac005897111b62d14854806f165e57a46c5804b01021fa43ce925b19d62cf4134837902d60c8208dcb430156002c4b888db168a42a40378b2f2bd2362c2fb858501921b24104874d0e0e497c412811b01c60234024802b0a7a57dc5a481290fba204499d9423274205f4a6b4129968602ac005897111b62d14854806f165e57a46c585f700961e543e48ceb167a0de4aa2816b27c61074132820480df16140648347041254742538d351a7e02a43ee87e900da01bc925925f104a151c04680112c7a02e418040118952126c71280110e7102e606480b881572d0c85482f9028a2d142c2897101922d0c36490a90412236c094806b02b2105c20d8177015612e479e94d9057a38c20bbc11708aa05bc17886268253012c8548b4512e22d0c10483a51bae2cf41378159083602ac12987d881572d0c04083210b5e0bec313813706f221ba025c36b0156012c094841704de0562025c97111b62d0c5a290a901560514025820d165e021422a80210c4d012e06482092a3a129c69a8d3f01521f7402584e50a02492c3af827b24bd02ae1b58b450b0a25c40648347168642a410488db001602ac102816b2a3a129c69a80a90fba01b4037924b24be20949d082a9210a05f424d416b9686362caf485f705d102ae005836b12e203245a18b450d9242a410488db0156362caf485f7275a4f8c5778b41290e05ec1af40ab8b0a03241a382092a3a129c69a80a90fba01bc055924b24be20942a39085093602e60bc8177017104a61f1897101922d0c5a281450252129c69f80a900561d0a094c26f02b2106c0a290a9168a2d0c04089710252181c0b58269064105ae2c280c90d9237a479e94d9048238c2094c145040a25c4064834716862d1436490a90412236c313813702d621bc5778b410b5e521c0bd8de91e7a1f7424d802b009602ac09486d682b32d1455490a9168625c417c8289165e2cf4142862708aa081415a836b02b258bc21f8816856b)))) (q (q (ReplayFast.packedGroup 6 0x1960aa809680c708e411b802911160964127825b01223174031806502960cd419b855111160c740b780bb008e2c1c038800f029a2c940908a03138e0fac2e584ed20d62b747aa40658a1a031c1454029845a13d421f802900ca288c21082372a7e010406d83d901ea04449dc813a81b713d421f802900ca288c21082372a7e3664020823902e6077c4f183b7083e0e14433820280cb08dc22180291b3223cc0d180650886366404080290082036c2cd83d906aa03d4089833d2351036e0b9816113c50196299844311e613d421f804106120b346de80f5024e0f6464a81728053110c27a843f099a00a4032840d1b32020411b91a92cca0ae416683b508d5019628780db099a07f46cc8065017e5502032c50f01b608dc2668065008223fc27a84430102100421f8a2d1a5646dca4f82f7135219120aed2e100f9049e1ec83c681d305744f240e18a7a08dc09588f30a3e02ec16b8169034e011c31780e1065a4b5c170812113fe03a44e340e1817625bc5538b3504be34fa032c53d045a08e40b4969100ca2c32005c00b00961af4170874f05061ddc09387e5175e13c448940d381a603820bfc1b5042d05f6a078cfd131a0cba034c069030105ee088845282f3134c72f417184360f920b5c1b9054e3a4a087c287021d057600a890082b3464c8c88f6f231a45a427586631b4102f605e818903b64cfa054c2971d6d01be0e7817d02fe02a403784a6815f10440574151852e3aca0a7c34f0359052e143842882830d9c5d941378a4a0afa097ce5f076625fa094c40b23710486005835d126102f60c480bd04ed0466065851f0c2e5ae42948892818b49ac0959664815b158408386c90e4a1c8c37986e5015a4f3c79e80c5075902b692d87e323861f743ca8209015a52d4675948f0979041e2908581151503de1bc962e81b30cec0c140d183120e9a05cc13726bd02be6a4829b061a0aba055c2ad0799016e143805a811708d4009404584d62094022408387ae0974016807720e244b427f914a80f3149c30240758532421a02dc06b0025011e5cc802b96760d040238a0501761b244c5840b041223dc17092ad0f6e1ddc3b787750e0a492c40a8ac70b0a03243e68be127a209cca11802b029213942a3808d093602e479d4047931601d403580bb008e0e94563404780ea016c023898b0176102c03c80830e962dd467e8133047215043b2926b2a1d020e03c8481017e2dd203cc07500d6016c57f804701761b244c5840b05a601e459d8977255a585c590941d020d01d602d8aff00ea020c0458079022e0e244244079808e29c43a5969f16ea01e45c5408b810601d402d8047131602ec205932d0e8205bc3a58b7519fa022c20c82592345022e1d992fd09161104b32408380ea016c57f80470fb229c43a5969f16ea2e2c2398079825e262c05d82d316764ab41f3877317021d5c96e9567164101d64c580bb081601d41698a6880eb4cb405d86c91316102c10488f716764b3c18e821d04762b1a02dc04705de11cc140804680730bbc69c81350bf205c49bc805b00720dca023cb9f00f201d41a8814b028248342178b93008e29c4175935e80f322945638b9f01761b244c5840b041223dc2c280c9167615fcb0b94db0e3a1ffcaf193d10ede1484291924b0ebe0acc1354075931602ec2058b9f28861fa43bc8075255a2cea03ac2d30556262c05d840b173e510c3f1881523861f749258209158e0324135827304f2038c10c80491c4a00aca7e873917161bc459d815b00e9011e4c580bb11ee2b1c008c40b0d92521c3f1881523861f743af924b0fd205ec2488209068e1614064846104d6497c13983a5284653640238503011a02b4272801104f5017603c8bb280ab08c42ae81d280a7063c985934103a5001e14a800680a31c9c261962c804f066c08c8026809f3094016404d866a083a01acf29052e3c3a00ccf5300264a040338001099a3d140958f55045a3cac276802f161215ac7a74013804600ec02e804d00e200d40278607002600641eb9641013607d437b8e5f010623ec6184019802600640388239010202ec2ca83a91ea212cc11594bb20421c9c39791ef00a6447421e84432212003c2f781cb00a24392029d4bb0e5e1f5c01d8239054e198c14c800f0942423c228843a80330d7400c40138026014c04083e080a708e4009803b01020d744bf887b10aa12ac05f805303d60e3c24480550b12048202ac97f07fa489c0f280f7090e0da4948874a80a710dc1fd404f80460174026804f0472020402981d101760e5c11c808103a201542ec83f913c501561ae8bc480a7008c02e804d00a601540458023017600661cb82390031022e02a808786ba02ea02ac071010208e41d484b30b2a08ac8108f5129761c9c8f780550e5e1bec8e5859109da021c87286eb2986286c22680d1081225d4497950b011606840ca408784720e5c37b848109a607545cb4055847200044cb840914362dcc1cb90e480a7017401184ed007608e41eb964101362e940fa83e30dee014c2ca90e504b208ac128902120ce142402a8a1b0826151c2e68787055616843989507001e110c4b3405387ae00045e2404f8472013c0438f5100a64474152841480a708e402780871ea213b402991fd222a19a420a408789da113a029c4ed101a1cc40b5404f8b2a175c9ef403580e2) (ReplayFast.packedGroup 6 0x1bc010819100b100860358013050e00ec484806f00ae1504092824f087a0a7c14e8081004203142ed81f7174e0cf417a809109a623d404382b081233c847fb88011f39021e00f80c901c61bfc8e1924b0eea497c96b88e11e4220047fb4059a52a229202bc06b046a1854115801329fe0a7402c8057003606c414384fb014a0b2416b406f853a0ce2034c467195100e620d8e5f02e500ae0398297200d00a620183a118620de44f1401f803e012c1ae8aa6803f007c014814500562b3c00f8029028a00ac0484029803e01bc00f80d30052020400f808705c600e403480b90816266c231809315962ae404f841715920464b5b409fa71a03dc21e929081270b8c043801f00d25b1c3bb87e51336102c05c86cb01260d7451e9573290e034455f4093810e01a4b6380a70d960d7420c91f9157502461ae8ac0807300e456040298122007c0148093022e0b0c55c801f00520364049c0b915cd00a608b820d003e197c0148ac1010a173c21681c88123007c037c9cf005702f405c401f81220204037808712b2007c51e93190056176c1198a4f1bba1244066401f80de02442628047003e0cd4049848f157e503c55c80bf087e070a049c06f0122131400f8977138e021c4ac840b04850246560806f86ba2b3c043806f0122092c00f840b0126027c54a835d093e20c204fc0910496007c29e85f905da04f431b8263235a0d8c5d9409380de021c048824b003e14f416982e11b1e0454a9a926b0baa027c2fc813d0c5a098c04989d5263246b44d883f50856070a049c2db2702024a04fc2e105aa01bc048824b010e270c54e80b7263228e2048c0a10072007c1ae806f066a021c2588ad480df0d744ad403986ba2b3a00fc0ad0172007c04380db012200e4ab48a3a80734c6401c806f091e0814522809f13620bc410f939d04ae28f40ec840f26ea59ea04fc465148628f42fb93e307ee0eec29e837f0d360b72048c9570ec2250c24a895b0332024409080af25150246178840312b20214048401f80d2007c043406f8646377200fc0b901b6007c01c804b156e036c01c88ab2c1e1f743af819701860bb41788a97138a01bc04f40c3817e036c01c88ab2c1e1f743af8209032e190418989c500de027ca038307152e09b411f85f9027a129450980cb03c6076c1b08aab076e0a3201cc40b1b51007e20580db017200e4063801f009617dc1918ddd091e2b3455c93e307ee14f41bf869b0cae0b7200fc40b0072031c10480db003e0c9c07080c31bba123c1ae8abe81c30bb446a40c7818e273455e835d1269031e23280c68073083417880b7022e00e4189841b067d036e550835d1545030e54b8a9f155e030c69e40d781024dda068c3b325dd02f607e80d1017a01a406b86c5138a11a4a77812d0fc21f7454b870f0f2a017c51d810b03f20bf408f8aad154e180c5598845155629349d640d7956a034606880d395a60d7456240d1817a1c74063c1bd138d02f6034840b010d02e601480ad808e0d7456a406992b60d744ac4029805225944b1895700d20484234832d0c3608bc2ca94e880d300a44b2895b12ae258c2e5827105c653444af896101a2250cb54806904022562014c029015a02e41498ad2817300a456980b911f200a44e98ab515d2102c05680bd15c6123c12140b98052274c55a8ae905c2266a014c0b9018e274455982e702b611a438e923d15b600a405d848f15a2080457040c78172082420580c71156271423494ef0fc21f74414879501fa22e4282813f04aa27042718a97155a148c29086930bca57142b087230f0a50d467595ef1555031e05c80fd018d02e60568209022e034c20580d701721accb0787e90ef2036c07082d9196d038606d80b911722a5a06dc117041a04d41a495fe81af034c205820905a6172ca7380c7154e2ab40428454818f172c20582090d7e0d0465b899b106208440b8876f0cc2182406340d3956602ec138808508aa2b6a05cc185017255ca056c0ad147a0d7410240c78b1e120a056c0ad010f021c56840ada632012c98c8ab5081622ac24a810724b61f743af87df1042034c54f8209066212dc2e593fb01f6031c2b1863d015a0e0c96e8aaa81a7125435f8641065206bc42082b7281219bc2e485a6818f2acc0948aae8053102c01440af92c625640348465015e257a034c40508162572014c40715ad006611c84f500520e6c1ca823700d214f411680c71ab2205c00a80190a9e0eac1cf84db0771031e014853d025608dc1cd80e9003202761d893d3081628ba00cc12b00520e6c034823701d2093c33882390046006406e853720d2576c88f401980d2096411b80290ce20d7400c409793c60052048c13102dd01a611b80290ce20e5411c8091025608b4130888b2352010407a80971ab202741e0806901ad025e11c8029072a0244116867104c208dc095888b2352025c1cd8249049a278c074409781ea010422980691765024611b80290ce204ac11682512352222c22f835d06f61a1c048930f048a123415d409181ea034c7054063a2f647dc15380151fc500a6095823700c600a444580912cca23cc04b80470d9e0cdc46185b4812f02ec014823902de025c063806513ce1b2c090812311160c741a987770fca02444c089ff01d2500c2cd847513f9031e01482390aa1025e0318029047208dc0b780e100e1)) (q (ReplayFast.packedGroup 6 0x1d0451640338012000400c801b0452018c1288037018209141ee83df08ea0d7409c8ced010605ca004c259000300cc040801b0886467c000806f0012004c007807107e6019415184ed1e86085c39781cb08b5002600080330102110c00c801b0452070c004807705463a447c88ff51e463fec024877b20da13b450f8fdf00d60812004c0330002002427d8ce30c0e020400d8443233e09840dd84fd03e5002601d8033087a176c00482eb241a30c2004c0330bb6197c00084432876561c10382f305ea039411f814509d208a4037801b233e5284397872d0e521bec3b591dd001200b474782a3066639f47308753003e4f4405840098036467ca50872f0df61c2c27480e71c52002401e82a3021a40b40d28f2c807b01cc7878c3d1f1d00ee01984fb000216ec04082610076338c30381bb0c560bb4a1d8cfd0622092410a85bf0156011a01dc01b0066110c8cf85bb01020004a50872f0e1613ec1308c21038608a421e80190bb64d5c342803b05560b04175807b041e2634944803d04fa0c2c28e83670a7500ee00d958705e603940a2810d1f1a039c7464001803600cc221919f087a006412d80f90322093c34c804d047a49ac5d3803b00a2016c032812100c2089402b813729160cf4072819700020a7c086911b1ea21c2439694ba8003006479180dd000201ae1e78fe680c3013400c8033088603e401d805100b6019421e819124d62e9c12780572875016e00d8023053e3a4202bc01904b6006c34c82f500c20cd414f89bb22290146038829f1fdd00ee019844304b6093c0268191003203e400d823d0d32181c18e919f09d2528439491dd00ae089409b80511c2a00ec01191b5053e0e347498d551d1100ee032803b06ba0002028c72f0df61c9c8f3801b233e01c4028829f05ea3e6c0ce8f1e80af006c221919f2b0e00740f984fd044d0146038829f1f363c7c67a8ff0809b00cc0c885bb0886006c34c801905da50ecac387190bf60fb4a96804d1241011e00d81e1068606dc8af403380ae00640198017036a006c1148063008203d421f80d7008e0aac17682eb241a04740cb806b00b601dc78591971ef2414c8cd8669005e51e402887a280b7005c00c8063020a006c042808700b600b40dc8f090cd2061a02dc019002e06d41698c61142e039c39790371e661bec1c6946900b501ae00c803300ae08a4031843f008e0aac00b801b054a00b403b820b0e4e472c712902b2052169403540478032018c00b81b5003633f44f093af09b6170417a807f008e01dc78591971ef2414c8cd81a9005e1dec02493a122da287c8419185079e5222023c01900c6035c023835d010e36e41e54087802e021c0738f3320aa41443bd903c810f006c0dc8e7b1e121dec7764047802e021c0738047206641543349050810f006c01681b91e1219a402340858036413c0738f0280ff006c152802d005e006403b85a1002e05fc03580e7205501ae39491dd0e5a203c84e8a672062198c816406380360d6c039802d00ee0a9c073903280af00cc0318057008203d447f811d05820bb4035407b80360784630872723963894826903906e23cc202dc01b2092039c77c40578066469400b80190036467c0bf87272396093c114805b00ae448202dc033234a0aac00b80190036467c0bf872923ba1c9c8e5824f04520a9c222883905ea018403d805b10023df40738e7e80f70a9c7c9909d1fe1018e01982eb2ad6018c02080f502ea0f04515809680c700cc17591a480af0aac00c82f504fa09fc02b40619e463e7c4008ffa80b7006c03091e880af015c7bc919b1002420a02bc2210036015c02d880108fe389480140619c4a3c3a02dc01b23d238947994057803605ac71290548067006400d823d0066222c1bd80d7010210fc07a826102fa015c6d3813880af222c00c8635087e34ac02b81931861015e7159017241a2462019c25b00b610fc00c801b047a01fc0a28063265a1d04595801f049e040407a81b5063a00cc32f833719ce38dcb1b8c7f11aa0ddc2d080890fda015c02c84dd0742100c0308f35091210d450e947880c318d400d8887016a128c497862707d62efa02bc01900b618d421f80410036405c1c9844700c201ec05a84a3091214dc25989a1004500ce00d932d087e1d045958d59028a006411e80410c6a03d419e86d1031a04e479a8489006651e439786f10f8e021421a8057054249d4871408599f6144ca8840638032006c03882a11ee246547819193100e17ac8b080630726405a03fc019003608f412d805b008218d407a88ff023a0b14035c05f066a06cc06a86d10c8d016e00c814b050e043c0078901054e3d542f5911c80b301041ec812705c901162c2804480af3beca47915a807702ec00d89e7024226041f5801e80430a9c3ae401b846a01ac0098021053a006a010c02100d6004c12c839d0076015c03080850139015e1ce801900d6004c14f828f0ce2016c0c88056807700640108635018a093c12c822b00fe110c1ce801900d6004c14f828f0ce200ec02bc0ff00d23c442f587688077006431a96d9087a00ec0358013053e0f4c02b83351c325a44a1d40578ce20c5c09c82f501210086035802104b2006c14e808a804308ac01d8057010201ac01081650266004c14e801b049e114401c8365059e2292010c2350456015c0358013050e) (q (ReplayFast.packedGroup 6 0xd3c65540058006000400291a90886084a002c0030002006c00280231ae60a3c14f84431d01001600280030036006411e82590886318439491dd0e5e1bc439391ef005e13a4000816d069e00940a783810bd6079c06f800700ea43a2003c39304e90016001801b003208f4630872923ba1cbc378872723de00bc2748009000a079c0034009851e0a5c0074007800205b407f8007001209d41c986071aaa1d92004c001000e2d94002801b02de30c2003c0011f520a7c843400580021d8c16580708007000c1148237000e0964001823704520014003c44300022f3c00480e70002001c15180ce800f000401540058006110c001843d045208dc00b800100360014009801d0022002c0068015000e52ec73082971cc9001e27487270e5247bc8ee85ef0ea6001c2ca839300410056000801b1d160a5c75a400d8002006ca84400b845200140088237003a004c00d919f0006002c49e860700190046000801b1d2e39f2006c43d2165002e11b8005003a006c8cf94a10e5e1bec05d8003087a08a400b800105e20bac98092650206093c0058021002a106c20c88c125c20502005c5951cf21ccca148ea6800b000c11482370016009c21e80170002003400881c10726093c00b8001177a007c14b814d216e40440758004803f006c8cf80011f5e3c8c7f58ffb1f223f6c04685b101de13b448540118002004414b8f3f0a6e4312006c01b233e005c00084e901ce528401a87270e5e1ca48f786f123ba079c00f8393001a17ac672401f80023e1414b900880233c8c29b8ffa801b000480682971f11002e1278011001a08dc114802701760c7400182d30002007c2c280290382002c20d4029930212140a685970a6e3c8a008c00d046e08a401380bb0036467c18e8003087a0b4c00080e7294200d4393872f0de2007c1a3804524961d243b78b5113ce25bc0a68153029203240368f8b01da1272006c2370452009c05d831d000610f42e382d30002006c0a282f105d6499497180a716560d1400f8585001a56543a5861d066e00447268aed1666295c40e8b148023121425984cb15f100362c282d309d2039ca668e291b6e00345998a5700222cd2013c0012176039c80740218002006c0a88e88803b000400d8eba802b110c00e841b0029007622184fb002e005420c83cf07e2007436885270bc1007633b867b08da046c1d785bf00f1005675180671d1200c477940138002006c0548e8c801700042218bbd2176006c8cf843d079e2ee404a8017216610642ed83e3137e20ac3c982f50dfa1cc419e8217032e02cc43c40098002006c01682a3052a3a02003c00100363a1c14b8eae800b006c8cf80170002012407381e91cb22ef437484c10e1a21e2001c007045208dc000801b00060964027800900ed000e0038017046e08a4000801b00060014047804f0013039c79b400780020a940034005846e08a4001843f0082005c000801f0012004c00e8027002a008420b8039000a055c0bf800b0e5e1bec20b8403032e0c7416980d50366047c317834700961af4662874f262203243bb81cd01650086114800105e64ffc624800b800200840054015800610fc00d8015174a397c0e28d7707420df401482ed01aa050a014c003087e006c9ea80290b9602148c9402780060104079824f004e00cca9483cf02260d7451581c700b2035403e4033879e005c00082f306560d941684027832e0104079843f002e06d400d8015004e00a4a9480150082044c4f183c102ba0f1a014c0292165009e000801b0d2207bc33c401d81e608dc08e830301e21a9460a86968027005c19d8bfb25222eac21282f2801308dc114824f00120cdc000865b05ea000c08b82f1002e004c01c801d0726000400d82bb082e1cf455291cf15310076000801b002a4f540e282bb0b961cf43f3905d24de4662009c2370452002419b80010cb600741e78003022e000451583e3002604e4552401d8006057c0b1843f002e06d400a8117028a000400d835d06ca278c0bc840d004e1cf40218e2880130bac178801f000610fc08b833d002e4a449338ce702be058c020801b0222002401c801d14560a441c9819b095e028c0bd401d802a278c0d5802680130cf400b8ce7014e0c74001843f00020d7402c800908060f3c20c94a307c6004c0ac8aa503fe29942c28e4d16be2c645788a5f09be2d6436183248027005c000801b010e0a640098eb9161639943bd8eb08027318439391f1002e00040738f29202647cc805400986ca0d740208015121e278c1db812f00b9000e0008021003653046cf82210532039c7bf4001800200cc221843d09f60024001825d003201bc0098071001e0fcc0178065054613b410b807721a21cbc40380eb0e16432c0868399032e433c12281772199000e0048001006610f427d85bb04ba110c00182c105da0bac9068ce300be1a141228251041e01540a3810902ce30c42bc40038066006c000800909f6110ca1d9587006e0bcc303801d05ea097401f801904a2014c27e803b0546000c7488ff51ff61b8c7cf40038546006c274852b03e61fdc001802f23ce3a4c1238e7e8077006c016905b00ed00de27d82f104a2062a019c001007e006400d80090066222c11e80f5087e035c1bd80370446337421580990136121c09c40379116000400d8d2f12ce17041288bd70632) (ReplayFast.packedGroup 0 0x80190006001403484430002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35603 : (runProg 6 (evenMask 217) (s35603,get4 s35603 0) p35603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h82 h84 h86 h88 h98 h106 h108 h110 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,Z7296,(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R Z5018 u36 36) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,Z5955,Z2029,Z2029⟩,⟨(R u127 Z3062 127),Z6646,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4086 u38 38),(R Z7485 u110 110),(R u84 Z181 84)⟩,⟨Z1277,Z5166,Z1277,Z1277⟩,⟨Z2338,Z6094,Z2338,Z2338⟩,⟨Z3225,Z6735,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4611 u38 38) u120 120),Z7671,(R u65 Z452 65)⟩,⟨Z1467,(R Z5619 u38 38),Z1467,Z1467⟩,⟨(R u49 Z2597 49),Z6322,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R Z6876 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4862 u36 36) u72 72),(R Z7829 u110 110),(R u15 Z634 15)⟩,⟨Z1800,(R Z5767 u36 36),Z1800,Z1800⟩,⟨(R u63 Z2811 63),Z6500,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3645,Z7056,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,Z7340,(R u65 Z28 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z5044 u120 120),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2096,Z6000,Z2096,Z2096⟩,⟨Z3097,Z6671,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z237 65),Z4170,Z7587,(R u65 Z237 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5444 u36 36) u87 87),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6126,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),Z6782,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4718 u112 112),Z7698,(R u15 Z513 15)⟩,⟨Z1503,(R Z5671 u36 36),Z1503,Z1503⟩,⟨Z2652,Z6404,Z2652,Z2652⟩,⟨Z3464,(R Z6897 u110 110),Z3464,Z3464⟩⟩,⟨⟨Z686,(R (R Z4891 u72 72) u120 120),Z686,Z686⟩,⟨(R Z1869 u108 108),(R Z5790 u38 38),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2912,Z6574,Z2912,Z2912⟩,⟨Z3690,Z7080,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3881,(R Z7378 u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1037,(R Z5094 u87 87),Z1037,Z1037⟩,⟨(R u106 Z2172 106),Z6023,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3128 63),(R Z6692 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u72 72),Z4462,(R Z7627 u110 110),(R Z295 u72 72)⟩,⟨Z1370,(R (R (R Z5469 u36 36) u87 87) u112 112),Z1370,Z1370⟩,⟨(R u49 Z2512 49),(R Z6152 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),Z6818,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4750 u72 72),(R (R Z7723 u108 108) u110 110),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5720 u38 38) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,Z6438,Z2700,Z2700⟩,⟨Z3521,Z6970,Z3521,Z3521⟩⟩,⟨⟨(R Z721 u110 110),Z4920,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1913,(R (R Z5812 u38 38) u112 112),Z1913,Z1913⟩,⟨(R u113 Z2956 113),Z6599,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3726,(R Z7114 u110 110),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3974 u72 72),Z7422,(R u65 Z127 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5147 u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨Z3185,Z6713,Z3185,Z3185⟩⟩,⟨⟨(R Z377 u24 24),(R Z4534 u96 96),(R Z7655 u108 108),(R Z377 u24 24)⟩,⟨(R u26 Z1406 26),(R (R Z5500 u87 87) u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6252,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3324,Z6836,Z3324,Z3324⟩⟩,⟨⟨Z602,(R (R Z4808 u72 72) u87 87),(R Z7790 u108 108),Z602⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R Z5749 u96 96) u112 112),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2755,Z6468,Z2755,Z2755⟩,⟨Z3591,Z7002,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z746 79),Z4989,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1974 u110 110),(R Z5858 u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3013 u90 90),Z6623,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3760,Z7151,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3814,Z7323,(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R Z5024 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2040,Z5960,Z2040,Z2040⟩,⟨Z3079,Z6651,Z3079,Z3079⟩⟩,⟨⟨Z194,(R Z4110 u120 120),Z7571,Z194⟩,⟨(R Z1285 u90 90),(R Z5179 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2344 u110 110),Z6100,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3229 u110 110),Z6741,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4634 u112 112),Z7675,(R u26 Z465 26)⟩,⟨Z1478,(R Z5624 u38 38),Z1478,Z1478⟩,⟨(R u49 Z2610 49),(R Z6330 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z6880 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4866 u36 36) u72 72),(R Z7837 u110 110),(R u79 Z648 79)⟩,⟨(R Z1812 u97 97),(R Z5777 u36 36),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u127 Z2846 127),(R Z6514 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,Z7061,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7347,Z35⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5048 u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2107 u42 42),Z6007,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3108,(R (R Z6676 u108 108) u110 110),Z3108,Z3108⟩⟩,⟨⟨Z247,Z4186,Z7609,Z247⟩,⟨(R u26 Z1311 26),(R (R (R Z5455 u38 38) u87 87) u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6136,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),Z6792,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4733 u72 72),Z7705,(R u15 Z524 15)⟩,⟨Z1510,(R Z5678 u38 38),Z1510,Z1510⟩,⟨(R (R Z2670 u20 20) u36 36),Z6415,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3489,Z6919,Z3489,Z3489⟩⟩,⟨⟨Z691,(R (R (R Z4898 u72 72) u112 112) u120 120),Z691,Z691⟩,⟨(R Z1892 u38 38),(R Z5794 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2926 49),(R Z6582 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3696,Z7098,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,Z7382,(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),(R Z5118 u38 38),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2191,Z6030,Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R Z6698 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4482,Z7632,(R u15 Z308 15)⟩,⟨Z1388,(R (R Z5473 u38 38) u87 87),Z1388,Z1388⟩,⟨(R u49 Z2518 49),Z6159,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z6823,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z574,(R (R Z4758 u36 36) u72 72),(R Z7727 u110 110),Z574⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5724 u38 38) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2718 49),Z6444,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3540,Z6975,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4957 u38 38) u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1920 u97 97),(R Z5816 u38 38),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2976,Z6604,Z2976,Z2976⟩,⟨Z3733,Z7119,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4006 u72 72) u96 96),Z7432,Z139⟩,⟨(R Z1153 u24 24),(R Z5152 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2261,Z6075,Z2261,Z2261⟩,⟨Z3197,Z6720,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),(R Z4550 u96 96),Z7659,(R u1 Z414 1)⟩,⟨(R Z1419 u20 20),(R (R Z5506 u87 87) u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6272,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3351,(R Z6858 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z612,(R Z4836 u72 72),(R Z7809 u108 108),Z612⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5753 u36 36) u38 38),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6476 u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3596,Z7019,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5003 u38 38) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2002,(R (R Z5863 u112 112) u120 120),Z2002,Z2002⟩,⟨(R u63 Z3025 63),Z6630,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3764,Z7157,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3826,Z7329,(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5028 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2057,Z5980,Z2057,Z2057⟩,⟨Z3087,(R Z6659 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z207 1),Z4138,Z7576,(R u1 Z207 1)⟩,⟨(R u26 Z1291 26),(R (R Z5187 u112 112) u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2352,Z6111,Z2352,Z2352⟩,⟨(R u63 Z3238 63),Z6745,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4686,(R Z7680 u108 108),(R u106 Z489 106)⟩,⟨Z1491,(R Z5649 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2624 113),Z6340,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,Z6888,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4871 u38 38) u72 72),(R Z7846 u108 108),(R u79 Z659 79)⟩,⟨(R Z1817 u97 97),(R Z5781 u36 36),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2862,Z6522,Z2862,Z2862⟩,⟨Z3668,Z7065,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7351,(R u1 Z40 1)⟩,⟨(R u84 Z1005 84),(R Z5053 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u106 Z2112 106),(R Z6012 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3119,(R Z6682 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4422,(R Z7614 u110 110),(R (R Z271 u22 22) u38 38)⟩,⟨Z1355,(R (R (R Z5460 u87 87) u96 96) u112 112),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6142,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z6810,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4741 u36 36) u72 72),Z7712,(R u79 Z539 79)⟩,⟨(R u26 Z1519 26),(R (R Z5711 u36 36) u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2681,Z6422,Z2681,Z2681⟩,⟨Z3496,(R Z6927 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z702,(R Z4906 u87 87),Z702,Z702⟩,⟨Z1897,(R (R Z5804 u38 38) u120 120),Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R Z6588 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3703,Z7105,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3923,(R Z7394 u110 110),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5129 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2212,Z6042,Z2212,Z2212⟩,⟨(R u127 Z3154 127),Z6703,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4502 u120 120),Z7637,(R u15 Z320 15)⟩,⟨Z1393,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1393,Z1393⟩,⟨(R u113 Z2527 113),Z6164,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z6827,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z582,(R (R Z4764 u72 72) u112 112),Z7731,Z582⟩,⟨Z1629,(R Z5738 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2732 113),Z6448,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3566,Z6979,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4963 u87 87) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1953,Z5827,Z1953,Z1953⟩,⟨(R Z2986 u42 42),(R Z6611 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3742,(R Z7123 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4026 u72 72),(R Z7440 u110 110),(R Z162 u20 20)⟩,⟨(R u26 Z1238 26),(R Z5156 u36 36),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6083 u108 108),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3201,Z6725,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4578 u36 36) u120 120),(R Z7663 u110 110),(R u65 Z434 65)⟩,⟨(R u84 Z1440 84),(R (R Z5604 u96 96) u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2568 113),Z6287,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,(R Z6864 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4850 u38 38) u72 72) u96 96),(R Z7819 u110 110),(R Z616 u108 108)⟩,⟨(R Z1787 u36 36),(R (R (R Z5758 u36 36) u38 38) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2787,Z6483,Z2787,Z2787⟩,⟨Z3615,(R Z7030 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5009 u96 96) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2009,Z5868,Z2009,Z2009⟩,⟨(R u63 Z3037 63),(R Z6635 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3771,(R Z7165 u108 108),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,Z7335,(R u65 Z22 65)⟩,⟨Z917,(R Z5033 u120 120),Z917,Z917⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),Z5994,(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,⟨Z3093,Z6664,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z225 65),(R Z4154 u38 38),(R Z7583 u108 108),(R u65 Z225 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5439 u87 87) u112 112),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6120,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),Z6767,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4702,(R Z7684 u110 110),(R u106 Z500 106)⟩,⟨Z1497,(R (R Z5659 u96 96) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2635 113),Z6346,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩,⟨⟨Z676,(R (R Z4875 u38 38) u72 72),(R Z7851 u110 110),Z676⟩,⟨Z1850,(R (R Z5785 u36 36) u112 112),Z1850,Z1850⟩,⟨(R Z2882 u24 24),Z6531,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3684,Z7071,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7372 u108 108),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5089 u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2119 106),Z6018,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3123 u108 108),(R Z6687 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z282,Z4446,Z7622,Z282⟩,⟨Z1363,(R (R (R Z5464 u36 36) u38 38) u87 87),Z1363,Z1363⟩,⟨Z2478,Z6147,Z2478,Z2478⟩,⟨Z3264,(R Z6814 u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R Z4746 u72 72),Z7716,(R u79 Z550 79)⟩,⟨Z1536,(R (R Z5715 u36 36) u96 96),Z1536,Z1536⟩,⟨(R u84 Z2688 84),(R Z6430 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3505,Z6964,Z3505,Z3505⟩⟩,⟨⟨Z714,Z4915,Z714,Z714⟩,⟨Z1905,(R (R Z5808 u38 38) u120 120),Z1905,Z1905⟩,⟨(R u113 Z2946 113),Z6594,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3719,Z7110,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,Z7412,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5139 u38 38) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2236 u108 108),Z6056,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),Z6708,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z354,(R (R Z4518 u38 38) u96 96),Z7641,Z354⟩,⟨(R u26 Z1398 26),(R (R Z5495 u87 87) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2533 113),Z6236,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z6832,Z3320,Z3320⟩⟩,⟨⟨Z588,(R (R (R Z4803 u36 36) u72 72) u87 87),Z7781,Z588⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5743 u96 96) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6460,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3578,(R Z6987 u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z742 79),(R Z4981 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1960,(R Z5853 u112 112),Z1960,Z1960⟩,⟨Z3002,Z6618,Z3002,Z3002⟩,⟨Z3749,Z7127,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4042 u72 72),Z7471,(R (R Z167 u20 20) u36 36)⟩,⟨Z1248,(R (R Z5161 u38 38) u112 112),Z1248,Z1248⟩,⟨Z2313,(R Z6088 u110 110),Z2313,Z2313⟩,⟨Z3214,Z6729,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z446 65),(R Z4598 u38 38),Z7667,(R u65 Z446 65)⟩,⟨Z1456,(R (R Z5613 u36 36) u112 112),Z1456,Z1456⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6292,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3375,Z6868,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z7825 u108 108),(R u15 Z621 15)⟩,⟨Z1796,(R Z5763 u36 36),Z1796,Z1796⟩,⟨(R u86 Z2797 86),Z6488,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3619,Z7035,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z759 15),(R Z5013 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2024,Z5927,Z2024,Z2024⟩,⟨(R u127 Z3051 127),(R Z6640 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3794,(R Z7169 u110 110),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,Z7306,(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z5019 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨(R u127 Z3063 127),Z6647,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4087 u38 38),Z7487,(R u84 Z183 84)⟩,⟨Z1280,Z5167,Z1280,Z1280⟩,⟨Z2339,Z6095,Z2339,Z2339⟩,⟨(R Z3226 u110 110),Z6736,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z455,(R Z4614 u38 38),Z7672,Z455⟩,⟨Z1469,(R Z5620 u38 38),Z1469,Z1469⟩,⟨(R u49 Z2598 49),Z6323,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z6877 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4863 u36 36) u72 72),Z7830,(R u79 Z645 79)⟩,⟨Z1808,(R Z5774 u36 36),Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z6506,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3647,Z7057,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3849,Z7341,(R u65 Z29 65)⟩,⟨(R u84 Z951 84),Z5045,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2099,Z6002,Z2099,Z2099⟩,⟨Z3099,Z6672,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z238 65),(R Z4174 u112 112),Z7598,(R u65 Z238 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5445 u38 38) u87 87),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨(R u127 Z3252 127),Z6786,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4722 u120 120),(R Z7700 u108 108),(R u15 Z517 15)⟩,⟨Z1504,(R Z5674 u38 38),Z1504,Z1504⟩,⟨Z2658,Z6406,Z2658,Z2658⟩,⟨Z3465,Z6898,Z3465,Z3465⟩⟩,⟨⟨Z688,(R Z4892 u72 72),Z688,Z688⟩,⟨Z1871,(R Z5791 u38 38),Z1871,Z1871⟩,⟨(R u49 Z2917 49),Z6575,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3691,Z7081,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7379 u110 110),Z88⟩,⟨Z1038,(R Z5096 u87 87),Z1038,Z1038⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6026,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u63 Z3136 63),(R Z6694 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z300,Z4466,(R Z7629 u110 110),Z300⟩,⟨Z1371,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1371,Z1371⟩,⟨(R u49 Z2514 49),(R Z6155 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z6820,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z562,(R (R Z4753 u72 72) u87 87),(R Z7724 u108 108),Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5721 u38 38) u96 96) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2705 49),Z6440,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3524,Z6971,Z3524,Z3524⟩⟩,⟨⟨(R Z722 u110 110),(R Z4953 u87 87),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1917,(R (R Z5813 u38 38) u112 112),Z1917,Z1917⟩,⟨(R u113 Z2958 113),Z6600,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3727,Z7115,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u72 72),Z7423,(R u65 Z128 65)⟩,⟨Z1141,(R (R Z5148 u36 36) u38 38),Z1141,Z1141⟩,⟨Z2248,Z6070,Z2248,Z2248⟩,⟨Z3194,Z6715,Z3194,Z3194⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4538 u96 96) u112 112),(R Z7656 u110 110),(R Z378 u24 24)⟩,⟨(R u26 Z1407 26),(R Z5501 u87 87),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2541,Z6260,Z2541,Z2541⟩,⟨Z3325,Z6837,Z3325,Z3325⟩⟩,⟨⟨Z603,(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7793 u110 110),Z603⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z5750 u96 96) u120 120),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2764,Z6472,Z2764,Z2764⟩,⟨Z3593,(R Z7004 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z747 79),(R Z4993 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R Z5859 u112 112),Z1977,Z1977⟩,⟨Z3018,Z6626,Z3018,Z3018⟩,⟨Z3761,(R Z7153 u108 108),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3816,Z7324,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R (R Z5025 u38 38) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2050,Z5968,Z2050,Z2050⟩,⟨Z3082,Z6652,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z199 1),Z4114,(R Z7573 u108 108),(R u1 Z199 1)⟩,⟨(R Z1286 u90 90),(R Z5180 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2345 u110 110),Z6106,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3233 63),Z6742,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4638 u120 120),Z7676,(R u26 Z471 26)⟩,⟨Z1479,(R Z5639 u112 112),Z1479,Z1479⟩,⟨(R u113 Z2621 113),(R Z6336 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z6882,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4867 u36 36) u72 72),Z7842,(R u79 Z656 79)⟩,⟨(R Z1813 u97 97),(R Z5778 u36 36),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u127 Z2849 127),(R Z6516 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3663,Z7062,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7348 u108 108),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5050,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2108 u42 42),Z6008,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3110,(R Z6678 u108 108),Z3110,Z3110⟩⟩,⟨⟨Z249,(R (R Z4327 u87 87) u96 96),Z7611,Z249⟩,⟨Z1341,(R (R Z5456 u87 87) u96 96),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6138,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),Z6806,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4736 u72 72) u87 87),(R Z7707 u108 108),(R u15 Z529 15)⟩,⟨(R u26 Z1512 26),(R Z5679 u38 38),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6416,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3491,Z6920,Z3491,Z3491⟩⟩,⟨⟨Z692,(R (R Z4899 u72 72) u112 112),Z692,Z692⟩,⟨(R Z1893 u38 38),(R Z5795 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6583 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,Z7100,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7389 u108 108),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),(R Z5123 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2197,Z6031,Z2197,Z2197⟩,⟨(R u127 Z3151 127),(R Z6699 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4490,Z7634,(R u15 Z309 15)⟩,⟨Z1389,(R (R Z5475 u38 38) u87 87),Z1389,Z1389⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6160,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3273 63),(R Z6824 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,(R (R Z4759 u38 38) u72 72),(R Z7728 u110 110),Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5726 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),Z6445,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,Z6976,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z728 15),(R Z4958 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1922 u97 97),Z5823,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u26 Z2978 26),Z6607,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3735,Z7120,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4010 u36 36) u72 72),Z7433,Z141⟩,⟨(R Z1154 u24 24),(R (R Z5153 u36 36) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6079,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3198,Z6722,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z415 1),(R Z4558 u36 36),Z7660,(R u1 Z415 1)⟩,⟨(R u84 Z1428 84),(R Z5587 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2546 49),(R Z6276 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,Z6860,Z3352,Z3352⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4838 u72 72) u96 96),Z7815,(R Z613 u108 108)⟩,⟨Z1765,(R (R Z5755 u36 36) u38 38),Z1765,Z1765⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6477 u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3602,Z7021,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z751 79),(R Z5006 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2004,(R Z5864 u112 112),Z2004,Z2004⟩,⟨(R u63 Z3030 63),Z6631,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3765,Z7160,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,Z7330,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5030,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2078 u72 72) u112 112),Z5982,(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,⟨Z3088,(R Z6660 u110 110),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z211 1),Z4142,Z7577,(R u1 Z211 1)⟩,⟨(R u26 Z1292 26),(R Z5189 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2358,Z6112,Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z6746,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4690,(R Z7681 u108 108),(R u106 Z492 106)⟩,⟨Z1494,(R Z5650 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2632 113),Z6342,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4872 u38 38) u72 72) u112 112),(R Z7847 u108 108),(R u79 Z660 79)⟩,⟨(R u98 Z1845 98),(R Z5782 u36 36),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2870,Z6523,Z2870,Z2870⟩,⟨Z3670,Z7066,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3868,Z7352,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u84 Z1006 84),(R Z5054 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 Z2113 106),(R Z6014 u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3120 u108 108),(R Z6683 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4426 u96 96),Z7615,(R (R Z272 u22 22) u38 38)⟩,⟨Z1356,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1356,Z1356⟩,⟨Z2465,Z6143,Z2465,Z2465⟩,⟨(R u127 Z3260 127),Z6811,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4742 u38 38) u72 72),(R Z7713 u108 108),(R u79 Z543 79)⟩,⟨(R Z1524 u22 22),(R (R Z5712 u36 36) u96 96),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u84 Z2682 84),Z6423,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3498,Z6931,Z3498,Z3498⟩⟩,⟨⟨Z703,(R Z4910 u96 96),Z703,Z703⟩,⟨Z1899,(R Z5805 u38 38),Z1899,Z1899⟩,⟨Z2935,Z6590,Z2935,Z2935⟩,⟨Z3704,Z7106,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3931 u96 96),Z7396,(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5134 u112 112),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2214,Z6043,Z2214,Z2214⟩,⟨(R u127 Z3162 127),Z6704,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4506,(R Z7638 u108 108),(R u79 Z341 79)⟩,⟨Z1394,(R (R Z5479 u38 38) u87 87),Z1394,Z1394⟩,⟨(R u113 Z2529 113),Z6166,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z6828,Z3317,Z3317⟩⟩,⟨⟨Z583,(R (R Z4765 u72 72) u120 120),Z7732,Z583⟩,⟨(R Z1630 u24 24),(R (R Z5739 u96 96) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),Z6450,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,Z6980,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z735 15),(R Z4964 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1954,(R Z5828 u112 112),Z1954,Z1954⟩,⟨Z2992,(R Z6612 u108 108),Z2992,Z2992⟩,⟨Z3745,(R Z7124 u110 110),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4030 u72 72),Z7441,(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1239 26),(R Z5157 u38 38),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2300,(R Z6084 u108 108),Z2300,Z2300⟩,⟨Z3203,(R Z6726 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z437 65),(R Z4582 u36 36),Z7664,(R u65 Z437 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5605 u96 96) u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2569 113),Z6288,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R Z6865 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4851 u72 72) u96 96),Z7822,(R Z617 u108 108)⟩,⟨(R Z1788 u36 36),(R (R Z5759 u36 36) u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2788 86),Z6484,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3616,(R Z7031 u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z755 79),(R Z5010 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,(R (R Z5869 u112 112) u120 120),Z2015,Z2015⟩,⟨(R u127 Z3045 127),(R Z6636 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3773,(R Z7166 u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,Z7336,(R u65 Z24 65)⟩,⟨Z934,Z5035,Z934,Z934⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z5995,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3094,Z6667,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z227 65),(R Z4155 u38 38),(R Z7584 u110 110),(R u65 Z227 65)⟩,⟨(R u26 Z1298 26),(R Z5441 u87 87),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2371 u42 42),Z6122,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3248 127),Z6768,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4706,Z7685,(R u106 Z503 106)⟩,⟨Z1499,(R Z5662 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2636 113),Z6347,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z6894,Z3460,Z3460⟩⟩,⟨⟨Z680,(R Z4877 u72 72),Z7852,Z680⟩,⟨(R u98 Z1856 98),(R (R Z5786 u36 36) u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2883 u24 24),Z6532,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3686,(R Z7077 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3876,Z7374,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z1016 84),(R (R Z5091 u87 87) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2135 u97 97),Z6019,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3124,(R Z6688 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u86 Z290 86),Z4450,(R Z7624 u108 108),(R u86 Z290 86)⟩,⟨Z1364,(R (R Z5465 u36 36) u87 87),Z1364,Z1364⟩,⟨Z2479,Z6148,Z2479,Z2479⟩,⟨(R u63 Z3265 63),Z6815,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4747 u72 72) u112 112),Z7717,(R u79 Z551 79)⟩,⟨(R u86 Z1546 86),(R (R Z5716 u36 36) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u84 Z2689 84),(R Z6432 u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3506,(R Z6966 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z718,Z4916,Z718,Z718⟩,⟨Z1906,(R Z5809 u38 38),Z1906,Z1906⟩,⟨(R u113 Z2947 113),Z6595,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3722,Z7111,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3959 u112 112),(R Z7418 u108 108),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5142 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2237 u108 108),Z6059,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),Z6710,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z364,(R (R Z4519 u38 38) u96 96),Z7642,Z364⟩,⟨Z1400,(R (R Z5496 u87 87) u120 120),Z1400,Z1400⟩,⟨(R u113 Z2534 113),Z6242,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z6833,Z3321,Z3321⟩⟩,⟨⟨Z590,(R (R (R Z4804 u38 38) u72 72) u87 87),(R Z7783 u110 110),Z590⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5746 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6464,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3579,(R Z6988 u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z743 79),(R Z4982 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u98 Z1962 98),(R Z5854 u120 120),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u106 Z3003 106),Z6619,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3756,Z7142,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4046 u72 72),Z7473,(R u84 Z175 84)⟩,⟨Z1254,(R (R Z5162 u38 38) u120 120),Z1254,Z1254⟩,⟨Z2316,Z6090,Z2316,Z2316⟩,⟨Z3216,Z6730,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z447 65),(R Z4602 u38 38),(R Z7668 u108 108),(R u65 Z447 65)⟩,⟨Z1464,(R (R Z5614 u36 36) u120 120),Z1464,Z1464⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6298,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3378,(R Z6870 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4857 u72 72) u96 96),(R Z7826 u108 108),(R u15 Z622 15)⟩,⟨Z1797,(R (R Z5764 u36 36) u112 112),Z1797,Z1797⟩,⟨(R u86 Z2798 86),Z6490,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3620,Z7036,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z760 15),(R Z5015 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2025,Z5930,Z2025,Z2025⟩,⟨(R u127 Z3056 127),Z6642,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3795,Z7170,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,Z7320,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z5020 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2038,Z5958,Z2038,Z2038⟩,⟨Z3068,Z6648,Z3068,Z3068⟩⟩,⟨⟨(R u84 Z187 84),Z4098,Z7567,(R u84 Z187 84)⟩,⟨(R Z1282 u90 90),(R Z5168 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2342 u110 110),Z6098,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3227 u110 110),Z6737,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z459,(R Z4618 u38 38),(R Z7673 u108 108),Z459⟩,⟨Z1470,(R (R Z5621 u38 38) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2608 49),Z6324,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3397,(R Z6878 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4864 u36 36) u72 72) u112 112),Z7831,(R u79 Z646 79)⟩,⟨Z1809,(R (R Z5775 u36 36) u112 112),Z1809,Z1809⟩,⟨(R u63 Z2815 63),Z6507,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,Z7059,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7342,(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5046,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2104 u42 42),Z6003,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3101,(R (R Z6674 u108 108) u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z239 65),(R Z4178 u120 120),(R Z7601 u110 110),(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5450 u87 87) u112 112),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6134,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),Z6790,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4726 u120 120),(R Z7701 u110 110),(R u15 Z518 15)⟩,⟨(R u26 Z1506 26),(R Z5675 u38 38),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2668 u36 36),Z6407,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3467,Z6899,Z3467,Z3467⟩⟩,⟨⟨Z689,(R (R Z4894 u72 72) u112 112),Z689,Z689⟩,⟨Z1885,(R (R Z5792 u38 38) u112 112),Z1885,Z1885⟩,⟨(R u49 Z2920 49),Z6579,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3692,Z7095,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,Z7380,(R u1 Z89 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5097 u87 87),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6027,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3137 63),(R Z6695 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4470 u96 96),Z7630,(R u15 Z302 15)⟩,⟨Z1381,(R (R Z5471 u36 36) u87 87),Z1381,Z1381⟩,⟨(R u49 Z2515 49),(R Z6156 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6821,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z565,(R Z4756 u72 72),(R Z7725 u108 108),Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),Z6442,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,Z6973,Z3525,Z3525⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4955 u87 87) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1918 u97 97),(R (R Z5814 u38 38) u120 120),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2961,Z6602,Z2961,Z2961⟩,⟨Z3729,Z7116,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3998 u72 72),(R Z7429 u108 108),(R u65 Z129 65)⟩,⟨Z1142,(R Z5149 u36 36),Z1142,Z1142⟩,⟨Z2249,Z6071,Z2249,Z2249⟩,⟨Z3195,Z6718,Z3195,Z3195⟩⟩,⟨⟨Z406,(R (R Z4542 u96 96) u120 120),Z7657,Z406⟩,⟨(R u26 Z1410 26),(R (R Z5504 u87 87) u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2542 49),Z6264,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z6838,Z3326,Z3326⟩⟩,⟨⟨Z605,(R (R Z4811 u72 72) u87 87),Z7796,Z605⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z5751 u96 96) u120 120),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R Z2774 u38 38),(R Z6473 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3594,(R Z7017 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z748 79),(R Z4998 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1978,(R Z5860 u120 120),Z1978,Z1978⟩,⟨(R u63 Z3019 63),Z6627,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3762,(R Z7154 u110 110),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3817,Z7325,(R u1 Z11 1)⟩,⟨(R u79 Z785 79),(R (R Z5026 u38 38) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5970,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3085,(R Z6655 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z200 1),Z4118,(R Z7574 u110 110),(R u1 Z200 1)⟩,⟨Z1287,(R Z5183 u112 112),Z1287,Z1287⟩,⟨Z2347,Z6107,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z6743 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4678 u112 112),(R (R Z7678 u108 108) u110 110),(R Z481 u42 42)⟩,⟨Z1480,(R Z5643 u112 112),Z1480,Z1480⟩,⟨(R u113 Z2622 113),Z6338,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z6883,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4868 u38 38) u72 72),(R (R Z7843 u108 108) u110 110),(R u79 Z657 79)⟩,⟨(R Z1814 u97 97),(R (R Z5779 u36 36) u112 112),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6518 u110 110),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3665,(R Z7063 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R Z7349 u110 110),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5051 u112 112) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2109,(R Z6010 u108 108),Z2109,Z2109⟩,⟨Z3115,(R Z6679 u108 108),Z3115,Z3115⟩⟩,⟨⟨Z258,(R (R Z4330 u36 36) u87 87),Z7612,Z258⟩,⟨Z1343,(R (R Z5458 u87 87) u96 96),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z6807,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4738 u72 72),(R Z7708 u110 110),(R u15 Z530 15)⟩,⟨(R u26 Z1513 26),(R (R Z5702 u112 112) u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6418,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3493,Z6921,Z3493,Z3493⟩⟩,⟨⟨Z694,(R (R Z4900 u72 72) u112 112),Z694,Z694⟩,⟨(R Z1894 u38 38),(R Z5802 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2929 49),(R Z6584 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3699,(R Z7102 u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3895 u72 72),(R Z7390 u108 108),(R u1 Z100 1)⟩,⟨(R Z1075 u87 87),(R Z5127 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2198,Z6032,Z2198,Z2198⟩,⟨(R u127 Z3152 127),(R Z6700 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4494,Z7635,(R u15 Z314 15)⟩,⟨Z1390,(R (R Z5476 u38 38) u87 87),Z1390,Z1390⟩,⟨(R u113 Z2525 113),Z6162,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),(R Z6825 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z580,(R Z4760 u72 72),(R Z7729 u110 110),Z580⟩,⟨(R Z1627 u24 24),(R (R Z5728 u96 96) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2727 113),Z6446,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,(R Z6977 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z731 15),(R Z4960 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1923 u97 97),(R Z5824 u112 112),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u26 Z2980 26),Z6608,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3739,Z7121,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4014 u38 38) u72 72),Z7435,Z146⟩,⟨Z1235,(R (R Z5154 u36 36) u120 120),Z1235,Z1235⟩,⟨(R (R Z2264 u36 36) u42 42),Z6080,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3199,Z6723,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z424 1),(R Z4570 u36 36),Z7661,(R u1 Z424 1)⟩,⟨(R u84 Z1429 84),(R (R Z5598 u36 36) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6280 u110 110),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3353,Z6862,Z3353,Z3353⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4840 u38 38) u72 72),Z7816,(R Z614 u108 108)⟩,⟨Z1783,(R (R Z5756 u36 36) u38 38),Z1783,Z1783⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6480 u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3613,(R (R Z7027 u108 108) u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z752 79),(R Z5007 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2006,(R Z5865 u112 112),Z2006,Z2006⟩,⟨(R u63 Z3031 63),Z6632,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3767,(R (R Z7163 u108 108) u110 110),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7331,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5031,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5984,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3089,Z6662,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z213 1),(R Z4146 u96 96),Z7579,(R u1 Z213 1)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z5191 u120 120),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2364,Z6118,Z2364,Z2364⟩,⟨(R u63 Z3242 63),Z6747,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z496,(R Z4694 u112 112),(R Z7682 u110 110),Z496⟩,⟨Z1495,(R (R Z5653 u36 36) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2633 113),Z6343,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,Z6890,Z3455,Z3455⟩⟩,⟨⟨Z669,(R (R (R Z4873 u38 38) u72 72) u120 120),(R Z7848 u108 108),Z669⟩,⟨(R u98 Z1847 98),(R (R (R Z5783 u36 36) u112 112) u120 120),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2871,Z6524,Z2871,Z2871⟩,⟨Z3680,Z7067,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3873,Z7363,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5055 u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u106 Z2115 106),(R Z6015 u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3121 u108 108),(R Z6684 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4430 u36 36),Z7617,(R (R Z273 u22 22) u38 38)⟩,⟨Z1361,(R (R Z5462 u87 87) u96 96),Z1361,Z1361⟩,⟨Z2467,Z6144,Z2467,Z2467⟩,⟨(R u127 Z3261 127),Z6812,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4743 u72 72),(R Z7714 u110 110),(R u79 Z544 79)⟩,⟨(R u86 Z1534 86),(R (R (R Z5713 u36 36) u96 96) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u84 Z2683 84),Z6424,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3500,Z6959,Z3500,Z3500⟩⟩,⟨⟨Z708,(R Z4911 u36 36),Z708,Z708⟩,⟨Z1900,(R Z5806 u38 38),Z1900,Z1900⟩,⟨(R u113 Z2940 113),Z6591,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3706,Z7107,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3939 u38 38),Z7397,(R u1 Z104 1)⟩,⟨(R u86 Z1111 86),Z5137,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z6706,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4510,(R Z7639 u110 110),(R u79 Z344 79)⟩,⟨(R u26 Z1395 26),(R (R Z5480 u38 38) u87 87),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2530 113),Z6167,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z6830,Z3318,Z3318⟩⟩,⟨⟨Z585,(R Z4767 u72 72),(R Z7771 u108 108),Z585⟩,⟨(R Z1631 u24 24),(R (R Z5740 u96 96) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),Z6451,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3574,Z6981,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z737 15),(R Z4965 u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u98 Z1956 98),(R Z5833 u112 112),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u106 Z2994 106),(R Z6615 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3746,Z7125,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4034 u72 72) u112 112),Z7443,(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 Z1245 26),(R Z5159 u38 38),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2303,(R Z6086 u110 110),Z2303,Z2303⟩,⟨Z3208,(R Z6727 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z440 65),(R Z4586 u36 36),Z7665,(R u65 Z440 65)⟩,⟨Z1447,(R Z5606 u96 96),Z1447,Z1447⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6290,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3372,Z6866,Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R Z4853 u72 72) u96 96),(R (R Z7823 u108 108) u110 110),Z618⟩,⟨(R Z1789 u36 36),(R (R Z5760 u36 36) u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2789 86),Z6486,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3617,(R Z7033 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z757 79),(R Z5011 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,(R (R Z5870 u112 112) u120 120),Z2016,Z2016⟩,⟨(R u127 Z3049 127),(R Z6638 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3774,(R Z7167 u110 110),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R Z7338 u108 108),(R u65 Z25 65)⟩,⟨Z935,Z5042,Z935,Z935⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨Z3095,Z6668,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z232 65),Z4158,Z7585,(R u65 Z232 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5442 u87 87),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R Z2372 u38 38),Z6123,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3249 127),Z6772,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4710 u112 112) u120 120),Z7686,(R Z506 u90 90)⟩,⟨Z1500,(R (R Z5669 u36 36) u120 120),Z1500,Z1500⟩,⟨Z2645,Z6348,Z2645,Z2645⟩,⟨Z3462,Z6895,Z3462,Z3462⟩⟩,⟨⟨Z682,(R Z4881 u72 72),Z682,Z682⟩,⟨(R u98 Z1857 98),(R (R Z5787 u36 36) u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2884 u24 24),Z6570,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3688,(R Z7078 u110 110),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,Z7376,(R u65 Z66 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5092 u36 36) u87 87),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6020,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u63 Z3125 63),(R Z6690 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z291,(R Z4454 u112 112),(R Z7625 u108 108),Z291⟩,⟨Z1366,(R (R Z5467 u36 36) u87 87),Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R Z6150 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6816,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4748 u72 72) u120 120),(R Z7719 u110 110),(R u79 Z555 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5717 u38 38) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u84 Z2693 84),(R Z6434 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3517,(R Z6967 u110 110),Z3517,Z3517⟩⟩,⟨⟨(R Z719 u110 110),(R Z4917 u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1911,(R Z5810 u38 38),Z1911,Z1911⟩,⟨(R u113 Z2953 113),Z6596,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3724,Z7112,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3963 u120 120),(R Z7419 u110 110),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5143 u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2238 u108 108),Z6066,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,Z6711,Z3175,Z3175⟩⟩,⟨⟨Z366,(R Z4522 u96 96),Z7652,Z366⟩,⟨Z1401,(R Z5497 u87 87),Z1401,Z1401⟩,⟨(R u113 Z2536 113),Z6244,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,(R Z6834 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z593,(R (R Z4805 u72 72) u87 87),(R (R Z7787 u108 108) u110 110),Z593⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R (R Z5747 u96 96) u112 112) u120 120),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2750,Z6465,Z2750,Z2750⟩,⟨Z3585,Z6989,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z744 79),(R Z4987 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u98 Z1963 98),Z5855,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u106 Z3005 106),Z6620,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3758,Z7144,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z176,Z4070,(R Z7480 u108 108),Z176⟩,⟨Z1273,(R Z5163 u38 38),Z1273,Z1273⟩,⟨Z2318,Z6091,Z2318,Z2318⟩,⟨Z3221,Z6732,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4606 u38 38) u112 112),(R Z7669 u110 110),(R u65 Z449 65)⟩,⟨Z1465,(R Z5615 u36 36),Z1465,Z1465⟩,⟨Z2594,Z6314,Z2594,Z2594⟩,⟨Z3380,(R (R Z6874 u108 108) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4859 u36 36) u38 38) u72 72),(R Z7827 u110 110),(R u15 Z630 15)⟩,⟨Z1798,(R (R Z5765 u36 36) u120 120),Z1798,Z1798⟩,⟨(R u86 Z2799 86),Z6491,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3642,Z7053,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z761 15),(R Z5016 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2027,Z5947,Z2027,Z2027⟩,⟨(R u127 Z3057 127),Z6643,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3797,Z7171,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,Z7321,(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R Z5023 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2039,Z5959,Z2039,Z2039⟩,⟨Z3071,Z6650,Z3071,Z3071⟩⟩,⟨⟨(R Z189 u72 72),(R Z4106 u112 112),Z7569,(R Z189 u72 72)⟩,⟨(R Z1283 u90 90),(R Z5169 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2343 u110 110),Z6099,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3228 u110 110),Z6739,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u26 Z462 26),Z4630,(R Z7674 u110 110),(R u26 Z462 26)⟩,⟨Z1471,(R Z5623 u38 38),Z1471,Z1471⟩,⟨(R u49 Z2609 49),Z6328,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3399,(R Z6879 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4865 u36 36) u72 72) u120 120),Z7832,(R u79 Z647 79)⟩,⟨Z1810,(R (R Z5776 u36 36) u120 120),Z1810,Z1810⟩,⟨(R u63 Z2826 63),Z6508,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3651,Z7060,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3858,Z7346,(R (R u65 Z34 65) u97 97)⟩,⟨(R Z969 u87 87),(R Z5047 u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2105 u42 42),Z6006,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3106,(R (R Z6675 u108 108) u110 110),Z3106,Z3106⟩⟩,⟨⟨Z244,Z4182,Z7604,Z244⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5454 u36 36) u87 87) u96 96),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6135,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z6791,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4730,Z7702,(R u15 Z519 15)⟩,⟨(R u26 Z1507 26),(R (R Z5676 u38 38) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2669 u20 20),Z6414,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3488,Z6900,Z3488,Z3488⟩⟩,⟨⟨Z690,(R Z4897 u72 72),Z690,Z690⟩,⟨Z1886,(R (R Z5793 u38 38) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2921 49),Z6580,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3694,Z7096,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,Z7381,(R u1 Z90 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5098 u87 87) u112 112),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2189,Z6028,Z2189,Z2189⟩,⟨(R u63 Z3139 63),(R Z6696 u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4478 u38 38),Z7631,(R u15 Z305 15)⟩,⟨Z1382,(R (R Z5472 u36 36) u87 87),Z1382,Z1382⟩,⟨(R u49 Z2516 49),Z6158,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3271 63),Z6822,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z573,(R (R Z4757 u72 72) u96 96),(R Z7726 u108 108),Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5723 u38 38) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),Z6443,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z6974,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4956 u36 36) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1919 u97 97),(R (R Z5815 u38 38) u120 120),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2965,Z6603,Z2965,Z2965⟩,⟨Z3730,Z7117,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4002 u72 72),Z7431,(R u65 Z130 65)⟩,⟨(R Z1151 u24 24),(R Z5151 u36 36),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2252,Z6074,Z2252,Z2252⟩,⟨Z3196,Z6719,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z408 1),(R Z4546 u96 96),Z7658,(R u1 Z408 1)⟩,⟨Z1413,(R (R Z5505 u87 87) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2543 49),Z6268,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z6849,Z3328,Z3328⟩⟩,⟨⟨Z608,(R (R Z4827 u72 72) u96 96),(R Z7798 u108 108),Z608⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5752 u96 96),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R Z2775 u22 22),(R Z6474 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3595,(R Z7018 u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5002 u36 36) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2001,Z5862,Z2001,Z2001⟩,⟨(R u63 Z3024 63),Z6628,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3763,Z7155,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R Z7327 u108 108),(R u1 Z12 1)⟩,⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R Z5027 u38 38),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5978,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3086,(R Z6656 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z201 1),Z4119,Z7575,(R u1 Z201 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5184 u120 120),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2351,Z6108,Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z6744 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z486,(R Z4682 u120 120),(R Z7679 u108 108),Z486⟩,⟨Z1490,(R Z5648 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2623 113),Z6339,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,Z6885,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4870 u38 38) u72 72),(R (R Z7845 u108 108) u110 110),(R u79 Z658 79)⟩,⟨(R Z1815 u97 97),(R (R Z5780 u36 36) u120 120),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2860,(R Z6519 u110 110),Z2860,Z2860⟩,⟨Z3666,(R Z7064 u110 110),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3864,Z7350,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u84 Z1004 84),(R Z5052 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z2110 106),(R Z6011 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3118 u108 108),(R Z6680 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4334 u38 38) u87 87),(R Z7613 u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨Z1349,(R (R Z5459 u87 87) u96 96),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z6809,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4740 u72 72) u96 96),Z7709,(R u15 Z531 15)⟩,⟨Z1516,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1516,Z1516⟩,⟨(R (R Z2673 u20 20) u36 36),Z6420,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3495,Z6925,Z3495,Z3495⟩⟩,⟨⟨Z695,(R (R Z4901 u72 72) u120 120),Z695,Z695⟩,⟨(R Z1896 u38 38),(R (R Z5803 u38 38) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6586 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3701,Z7104,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3903,(R Z7391 u108 108),(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5128 u36 36),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2211,Z6040,Z2211,Z2211⟩,⟨(R u127 Z3153 127),Z6702,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4498 u112 112),Z7636,(R u15 Z317 15)⟩,⟨Z1392,(R (R (R Z5477 u38 38) u87 87) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2526 113),Z6163,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z6826,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z581,(R Z4763 u72 72),Z7730,Z581⟩,⟨(R Z1628 u24 24),(R (R Z5729 u96 96) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2731 113),Z6447,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3563,(R Z6978 u110 110),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4962 u87 87) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u98 Z1951 98),(R Z5825 u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u26 Z2983 26),(R Z6610 u108 108),(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3741,Z7122,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z152,(R Z4018 u72 72),Z7437,Z152⟩,⟨(R u26 Z1236 26),(R Z5155 u36 36),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6082 u108 108),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3200,Z6724,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4574 u36 36) u112 112),(R Z7662 u108 108),(R u1 Z426 1)⟩,⟨Z1430,(R (R Z5599 u38 38) u96 96),Z1430,Z1430⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6283,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3355,Z6863,Z3355,Z3355⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4849 u36 36) u72 72) u96 96),(R Z7818 u108 108),(R Z615 u108 108)⟩,⟨(R Z1786 u36 36),(R (R (R Z5757 u36 36) u38 38) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6482,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3614,(R Z7028 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5008 u96 96) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2007,(R Z5867 u120 120),Z2007,Z2007⟩,⟨(R u63 Z3036 63),(R Z6634 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3769,(R Z7164 u108 108),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7332,(R u65 Z21 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z5032 u112 112),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z5986,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨Z3091,Z6663,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z221 65),(R Z4150 u36 36),Z7581,(R u65 Z221 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5432 u87 87) u96 96),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6119,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3244 63),Z6766,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4698 u120 120),(R Z7683 u110 110),(R u106 Z498 106)⟩,⟨Z1496,(R (R Z5654 u38 38) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2634 113),Z6344,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z6892,Z3456,Z3456⟩⟩,⟨⟨Z671,(R (R Z4874 u38 38) u72 72),(R Z7850 u110 110),Z671⟩,⟨(R u98 Z1848 98),(R (R Z5784 u36 36) u112 112),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2881 u24 24),Z6527,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3682,Z7070,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,Z7369,(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5056,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u106 Z2116 106),(R Z6016 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3122 u108 108),(R Z6686 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4434 u38 38),Z7620,(R u86 Z281 86)⟩,⟨Z1362,(R (R Z5463 u87 87) u96 96),Z1362,Z1362⟩,⟨Z2477,Z6146,Z2477,Z2477⟩,⟨(R u127 Z3263 127),(R Z6813 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4745 u72 72),Z7715,(R u79 Z545 79)⟩,⟨(R u86 Z1535 86),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2687,Z6428,Z2687,Z2687⟩,⟨Z3501,Z6960,Z3501,Z3501⟩⟩,⟨⟨Z709,(R Z4912 u38 38),Z709,Z709⟩,⟨Z1901,(R (R Z5807 u38 38) u112 112),Z1901,Z1901⟩,⟨(R u113 Z2943 113),Z6592,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3716,Z7109,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3943,Z7411,(R u65 Z115 65)⟩,⟨(R u86 Z1112 86),(R (R Z5138 u36 36) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨(R u127 Z3164 127),Z6707,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4514 u36 36) u96 96),Z7640,(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1397 26),(R (R Z5485 u87 87) u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2531 113),Z6168,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z6831,Z3319,Z3319⟩⟩,⟨⟨Z586,(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z7778 u110 110),Z586⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5741 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6452,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,Z6985,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z741 15),(R Z4980 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u98 Z1957 98),(R Z5835 u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u106 Z2997 106),(R Z6616 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3747,Z7126,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4038 u72 72) u120 120),(R Z7469 u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨Z1247,(R Z5160 u38 38),Z1247,Z1247⟩,⟨Z2304,(R Z6087 u110 110),Z2304,Z2304⟩,⟨Z3210,Z6728,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z441 65),(R Z4587 u36 36),Z7666,(R u65 Z441 65)⟩,⟨Z1455,(R Z5611 u36 36),Z1455,Z1455⟩,⟨(R u113 Z2572 113),Z6291,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3373,Z6867,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4855 u72 72) u96 96) u112 112),(R Z7824 u108 108),(R u15 Z619 15)⟩,⟨Z1791,(R Z5762 u36 36),Z1791,Z1791⟩,⟨Z2796,Z6487,Z2796,Z2796⟩,⟨Z3618,Z7034,Z3618,Z3618⟩⟩,⟨⟨Z758,(R (R Z5012 u36 36) u38 38),Z758,Z758⟩,⟨Z2019,(R Z5871 u112 112),Z2019,Z2019⟩,⟨(R u127 Z3050 127),(R Z6639 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3793,(R Z7168 u110 110),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R Z7339 u110 110),(R u65 Z26 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z5043 u112 112),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2095,Z5998,Z2095,Z2095⟩,⟨Z3096,Z6670,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z233 65),Z4166,Z7586,(R u65 Z233 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z5443 u87 87) u96 96),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6124,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),Z6781,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,(R Z4714 u112 112),Z7687,Z512⟩,⟨(R u26 Z1501 26),(R Z5670 u36 36),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2647,Z6402,Z2647,Z2647⟩,⟨Z3463,(R Z6896 u108 108),Z3463,Z3463⟩⟩,⟨⟨Z683,(R (R Z4890 u72 72) u112 112),Z683,Z683⟩,⟨(R u98 Z1860 98),(R Z5788 u36 36),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2885 u24 24),Z6572,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3689,Z7079,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3880,Z7377,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1023,(R (R Z5093 u38 38) u87 87),Z1023,Z1023⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6022,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u63 Z3127 63),(R Z6691 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4458 u120 120),(R Z7626 u108 108),(R u86 Z293 86)⟩,⟨Z1369,(R (R Z5468 u36 36) u87 87),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z6151 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z6817,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4749 u72 72),Z7720,(R u79 Z556 79)⟩,⟨Z1553,(R (R Z5719 u38 38) u96 96),Z1553,Z1553⟩,⟨(R Z2694 u120 120),(R Z6436 u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3519,Z6968,Z3519,Z3519⟩⟩,⟨⟨(R Z720 u110 110),Z4919,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1912,(R (R (R Z5811 u38 38) u112 112) u120 120),Z1912,Z1912⟩,⟨(R u113 Z2955 113),Z6598,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3725,(R Z7113 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3967,Z7420,(R u65 Z126 65)⟩,⟨(R u86 Z1122 86),(R (R Z5144 u96 96) u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2240 u108 108),Z6067,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,Z6712,Z3177,Z3177⟩⟩,⟨⟨(R Z374 u24 24),(R Z4530 u96 96),Z7653,(R Z374 u24 24)⟩,⟨Z1404,(R (R Z5499 u87 87) u112 112),Z1404,Z1404⟩,⟨(R u113 Z2538 113),Z6248,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R Z6835 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z594,(R (R Z4807 u72 72) u87 87),(R Z7789 u108 108),Z594⟩,⟨(R u98 Z1750 98),(R (R Z5748 u96 96) u112 112),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2753,Z6466,Z2753,Z2753⟩,⟨Z3589,Z6991,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),(R Z4988 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u98 Z1969 98),(R (R Z5857 u112 112) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u106 Z3008 106),Z6622,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3759,Z7149,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4078 u96 96),(R Z7482 u108 108),(R u84 Z177 84)⟩,⟨Z1274,(R Z5164 u38 38),Z1274,Z1274⟩,⟨Z2319,Z6092,Z2319,Z2319⟩,⟨(R Z3224 u110 110),Z6733,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4610 u38 38) u120 120),Z7670,(R u65 Z450 65)⟩,⟨Z1466,(R Z5616 u36 36),Z1466,Z1466⟩,⟨(R u49 Z2595 49),Z6316,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R Z6875 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4860 u36 36) u72 72),(R Z7828 u110 110),(R u15 Z632 15)⟩,⟨Z1799,(R Z5766 u36 36),Z1799,Z1799⟩,⟨(R Z2800 u120 120),Z6492,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3644,Z7055,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5017 u36 36) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2028,Z5954,Z2028,Z2028⟩,⟨(R u127 Z3061 127),Z6644,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3799,Z7172,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35603 ok35603)
