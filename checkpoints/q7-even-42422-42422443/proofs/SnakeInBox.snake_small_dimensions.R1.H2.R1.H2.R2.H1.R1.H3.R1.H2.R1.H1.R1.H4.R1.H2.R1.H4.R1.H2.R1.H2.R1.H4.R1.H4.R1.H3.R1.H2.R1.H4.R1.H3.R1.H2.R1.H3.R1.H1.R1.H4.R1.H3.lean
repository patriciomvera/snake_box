import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s22555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080949679992406044) (lf 57349) (lf 57349)) (node (lf 134152768102578) (lf 9298122893429356281928) (lf 134152768102578) (lf 134152768102578)) (node (lf 778331) (lf 134148203380748) (lf 778331) (lf 778331)) (lf 3457297)) (node (node (lf 1140973579) (lf 1008901980485435432) (lf 1140973579) (lf 1140973579)) (node (lf 11806208975238779568160) (lf 108858027065356) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196221107966115880) (lf 108856349114388) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3440973)) (node (node (lf 10537361547) (lf 8855247898978539700270) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173398212802) (lf 882803389875388466) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662517) (lf 107758045659178) (lf 16443662517) (lf 16443662517)) (lf 3539325)) (node (node (lf 1482885) (lf 7600923349557583544374) (lf 1482885) (lf 1482885)) (node (lf 16376365252) (lf 120953527591004) (lf 16376365252) (lf 16376365252)) (node (lf 114852565098911132447113276) (lf 1098979471933669432) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 9150287701274697891856))) (node (node (node (lf 1204359) (lf 7084369465202851627036) (lf 1204359) (lf 1204359)) (node (lf 35737953558581) (lf 8855446074954330406990) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 97862440861708) (lf 843877) (lf 843877)) (lf 3490079)) (node (node (lf 1187977) (lf 900819985864507432) (lf 1187977) (lf 1187977)) (node (lf 1613893) (lf 12818137108) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 882806686598234132) (lf 7584211023) (lf 7584211023)) (lf 3293529)) (node (node (lf 85835946946058649289785356) (lf 9150548926545760272430) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1495254454881517580) (lf 1098979471933562936) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16712130791) (lf 1098976173398392882) (lf 16712130791) (lf 16712130791)) (lf 98960543219752)) (node (node (lf 10994736881380318601250) (lf 9298239977124063477814) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9076798001593970114710) (lf 74770817384456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 120953527566396) (lf 2105583) (lf 2105583)) (lf 8855220860888101011472))) (node (node (node (lf 4764803079) (lf 8855301932278463594524) (lf 4764803079) (lf 4764803079)) (node (lf 16711688377) (lf 9150666047623862812768) (lf 16711688377) (lf 16711688377)) (node (lf 1089999768121016514) (lf 120952453562380) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3162419)) (node (node (lf 10182836931262867980292) (lf 981890277923356712) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 127008023060679) (lf 120952655151124) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974511) (lf 107759387836436) (lf 1974511) (lf 1974511)) (lf 3228003)) (node (node (lf 86441664369572614215221262) (lf 8855274923874838855732) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15101190289) (lf 122608700555332) (lf 15101190289) (lf 15101190289)) (node (lf 141303956283577) (lf 909824988512075826) (lf 141303956283577) (lf 141303956283577)) (lf 878307492667850806)) (node (node (lf 131954281660560) (lf 9298239979323086733370) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139083) (lf 8117369107938839773192) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 1098986069003436100) (lf 8658034801) (lf 8658034801)) (lf 7379562399781945344016))) (node (node (node (lf 79791760605864921497911300) (lf 8265105201110486532124) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35738221977629) (lf 1004423672310235144) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 990902974870536204) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 12282159239) (lf 1135020364117164072) (lf 12282159239) (lf 12282159239)) (node (lf 4899512329) (lf 122606687289382) (lf 4899512329) (lf 4899512329)) (node (lf 16846315731) (lf 828753594928267302) (lf 16846315731) (lf 16846315731)) (lf 3506545)) (node (node (lf 4362346525) (lf 9150512901047276126260) (lf 4362346525) (lf 4362346525)) (node (lf 12470512453668972421186) (lf 122608834936902) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599003) (lf 990893079265771576) (lf 16980599003) (lf 16980599003)) (lf 981902379597906006)) (node (node (lf 1482805) (lf 9150566950839874437184) (lf 1482805) (lf 1482805)) (node (lf 6510321693) (lf 891787498916200456) (lf 6510321693) (lf 6510321693)) (node (lf 9482761497348356702400) (lf 1098999263142969436) (lf 9482761497348356702400) (lf 9482761497348356702400)) (lf 8043744265628499492880)))) (node (node (node (node (lf 548869) (lf 8855220867485170778140) (lf 548869) (lf 548869)) (node (lf 93696104730989123407855638) (lf 8855446071655795523656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 97859890659340) (lf 1827035) (lf 1827035)) (lf 3195157)) (node (node (lf 5301985295) (lf 819754091852234792) (lf 5301985295) (lf 5301985295)) (node (lf 11806492703664705568800) (lf 115461539381260) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960491) (lf 134148203560980) (lf 7449960491) (lf 7449960491)) (lf 3457359)) (node (node (lf 14698111123) (lf 9150404811357684154414) (lf 14698111123) (lf 14698111123)) (node (lf 6241738821) (lf 945853784658690098) (lf 6241738821) (lf 6241738821)) (node (lf 16712114357) (lf 1098987168514752554) (lf 16712114357) (lf 16712114357)) (lf 3441023)) (node (node (lf 30239724216359) (lf 9150449851752004452406) (lf 30239724216359) (lf 30239724216359)) (node (lf 48934106488855) (lf 134155384815724) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606975708) (lf 107758045659196) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 819734300642836496))) (node (node (node (lf 1089541) (lf 9297978754052024352796) (lf 1089541) (lf 1089541)) (node (lf 66524816023607) (lf 9298239990318203011150) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 101159096745996) (lf 942187) (lf 942187)) (lf 3227943)) (node (node (lf 3422724115) (lf 1116992771199516712) (lf 3422724115) (lf 3422724115)) (node (lf 13490495621) (lf 122607894986772) (lf 13490495621) (lf 13490495621)) (node (lf 16175194343) (lf 990893079265738772) (lf 16175194343) (lf 16175194343)) (lf 3490139)) (node (node (lf 10738704538) (lf 9298167915131978907694) (lf 10738704538) (lf 10738704538)) (node (lf 12322920488879339945998) (lf 122608834625596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880247) (lf 882803389405626418) (lf 16577880247) (lf 16577880247)) (lf 107215269134376)) (node (node (lf 25841409253391) (lf 8043645209526441345082) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526963769417) (lf 990866690986377224) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056431) (lf 891820485607211076) (lf 2056431) (lf 2056431)) (lf 8043591143241168617488))) (node (node (node (lf 11208302727) (lf 7896107269240841109532) (lf 11208302727) (lf 11208302727)) (node (lf 94905178124558541550665754) (lf 107764958093380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827461) (lf 909834881834975244) (lf 827461) (lf 827461)) (lf 3326259)) (node (node (lf 10182836931262867980292) (lf 1135012667535654952) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7896134315035445444742) (lf 134155384815636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679219) (lf 111056580591636) (lf 7852679219) (lf 7852679219)) (lf 3178857)) (node (node (lf 1564833) (lf 7600923348458071916596) (lf 1564833) (lf 1564833)) (node (lf 16174882961) (lf 107759388057668) (lf 16174882961) (lf 16174882961)) (node (lf 136905708437688) (lf 945853785531105330) (lf 136905708437688) (lf 136905708437688)) (lf 900827140743299136)) (node (node (lf 92487031319406406334308386) (lf 8043681241621995257920) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8191345281055680184474) (lf 882780298319200264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 990900776921169990) (lf 8657969217) (lf 8657969217)) (lf 8855301925681393827856))) (node (node (node (lf 13490069641) (lf 9150593952646429409308) (lf 13490069641) (lf 13490069641)) (node (lf 1564735) (lf 12817956876) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 115455969345548) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 12416458889) (lf 1135024762163740712) (lf 12416458889) (lf 12416458889)) (node (lf 110514274869385) (lf 1099000915765919782) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727597867123) (lf 91265371176998) (lf 68727597867123) (lf 68727597867123)) (lf 3277173)) (node (node (lf 6510092321) (lf 9150566944242804670516) (lf 6510092321) (lf 6510092321)) (node (lf 14698602707) (lf 111057922941002) (lf 14698602707) (lf 14698602707)) (node (lf 16846250203) (lf 7453367412465659838520) (lf 16846250203) (lf 16846250203)) (lf 1135024766928781398)) (node (node (lf 33538661834773) (lf 9298167925027583557696) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101305051) (lf 74774039166984) (lf 15101305051) (lf 15101305051)) (lf 3219847) (lf 9150566924451595370512)))) (node (node (node (node (lf 548875) (lf 7084360458003596869660) (lf 548875) (lf 548875)) (node (lf 135802102669491) (lf 9298239987019668127816) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695256) (lf 111055640805388) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3326229)) (node (node (lf 13892968591) (lf 963869282075574312) (lf 13892968591) (lf 13892968591)) (node (lf 565315) (lf 12818677772) (lf 565315) (lf 565315)) (node (lf 137454927306954) (lf 891810587452260372) (lf 137454927306954) (lf 137454927306954)) (lf 3195219)) (node (node (lf 8043618171440365453450) (lf 7896071250339426730030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6241738765) (lf 1099000916571226162) (lf 6241738765) (lf 6241738765)) (node (lf 9298276040563618513076) (lf 828760191998033970) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878307490117713936)) (node (node (lf 100067236438150) (lf 8855364996966898057270) (lf 100067236438150) (lf 100067236438150)) (node (lf 135804116164807) (lf 74770817318920) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105000128732) (lf 108857557303356) (lf 139105000128732) (lf 139105000128732)) (lf 927820693310341136))) (node (node (node (lf 1409392645) (lf 8855274910680699322396) (lf 1409392645) (lf 1409392645)) (node (lf 66524279119913) (lf 8855446079352376918102) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925349) (lf 945857082320945164) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 5570453523) (lf 981886979388424232) (lf 5570453523) (lf 5570453523)) (node (lf 56630687899719) (lf 122608700391444) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943791) (lf 108856349261844) (lf 16040943791) (lf 16040943791)) (lf 3408225)) (node (node (lf 14765236378) (lf 6863008549512073887796) (lf 14765236378) (lf 14765236378)) (node (lf 13893197967) (lf 134155384815676) (lf 13893197967) (lf 13893197967)) (node (lf 9150697582724241866934) (lf 7748524321546269409330) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 123151745310760)) (node (node (lf 16040452263) (lf 9298023806540972556346) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956297288) (lf 74770817564680) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2023647) (lf 909834884116725828) (lf 2023647) (lf 2023647)) (lf 9297969740255699828752))) (node (node (node (lf 11208417415) (lf 9150485866255372320796) (lf 11208417415) (lf 11208417415)) (node (lf 1126004372998078618) (lf 882780300131205128) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 107759387836428) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 5838659591) (lf 1008916274136809512) (lf 5838659591) (lf 5838659591)) (node (lf 1646665) (lf 860288695038050342) (lf 1646665) (lf 1646665)) (node (lf 8255332403) (lf 120952453791764) (lf 8255332403) (lf 8255332403)) (lf 3178861)) (node (node (lf 1564827) (lf 8855301945472603127860) (lf 1564827) (lf 1564827)) (node (lf 131955221397648) (lf 1099000917779185732) (lf 131955221397648) (lf 131955221397648)) (node (lf 8389615707) (lf 1098976173398622258) (lf 8389615707) (lf 8389615707)) (lf 1008913531800387648)) (node (node (lf 100617462112403) (lf 9298059838636526469184) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810525) (lf 74772696760328) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 111057922883658) (lf 17249050849) (lf 17249050849)) (lf 8043681215233716191248))) (node (node (node (lf 5033517067) (lf 9298275991627431346204) (lf 5033517067) (lf 5033517067)) (node (lf 516143) (lf 12818137100) (lf 516143) (lf 516143)) (node (lf 7584129065) (lf 134148203937804) (lf 7584129065) (lf 7584129065)) (lf 3162439)) (node (node (lf 12349259912) (lf 1135026961187029032) (lf 12349259912) (lf 12349259912)) (node (lf 1663051) (lf 107764957872170) (lf 1663051) (lf 1663051)) (node (lf 112434676557187077582389300) (lf 1098969576329019430) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3449251)) (node (node (lf 15100813469) (lf 9298167918430513791028) (lf 15100813469) (lf 15100813469)) (node (lf 8929206034056095482002) (lf 122609640079442) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 882806689282687032) (lf 2072701) (lf 2072701)) (lf 1135043458626453624)) (node (node (lf 64325524332597) (lf 7896134315027861192776) (lf 64325524332597) (lf 64325524332597)) (node (lf 14832853149) (lf 97859890479116) (lf 14832853149) (lf 14832853149)) (lf 3416479) (lf 819740897712603164)))) (node (node (node (node (lf 1138821) (lf 8855247889082935050268) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925142) (lf 8265123242996786741326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450662432) (lf 97860561813516) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3522845)) (node (node (lf 1224988445433233416) (lf 1116991671687872552) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1614019) (lf 134148203995148) (lf 1614019) (lf 1614019)) (node (lf 7584194661) (lf 990889780730806292) (lf 7584194661) (lf 7584194661)) (lf 3424599)) (node (node (lf 33537050976269) (lf 8265042160611307880494) (lf 33537050976269) (lf 33537050976269)) (node (lf 7315431437) (lf 1004411580903374904) (lf 7315431437) (lf 7315431437)) (node (lf 7986896951) (lf 945853783786094642) (lf 7986896951) (lf 7986896951)) (lf 878307490923020316)) (node (node (lf 31338833174537) (lf 8855446061760190873654) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553951430) (lf 990866690986311688) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007727) (lf 115454627168316) (lf 1007727) (lf 1007727)) (lf 1116971880478474256))) (node (node (node (lf 13221568645) (lf 7600923335263932383260) (lf 13221568645) (lf 13221568645)) (node (lf 12953526455) (lf 9150593986731289870426) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 107756703416332) (lf 1990887) (lf 1990887)) (lf 3359023)) (node (node (lf 14161240211) (lf 1135009369000722472) (lf 14161240211) (lf 14161240211)) (node (lf 98531217821732469624815622) (lf 115455096930324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974385) (lf 134148203708436) (lf 1974385) (lf 1974385)) (lf 3514795)) (node (node (lf 221199) (lf 9297978767246163886132) (lf 221199) (lf 221199)) (node (lf 15101190345) (lf 945863686705791044) (lf 15101190345) (lf 15101190345)) (node (lf 8121131065) (lf 9002902918560800620594) (lf 8121131065) (lf 8121131065)) (lf 878307492130979886)) (node (node (lf 1974447) (lf 9298059835337991585850) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357895706) (lf 7305712368694143107080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 990899676335767620) (lf 8658067577) (lf 8658067577)) (lf 7084387473004291375120))) (node (node (node (lf 22541129293829) (lf 8265069172313467502620) (lf 22541129293829) (lf 22541129293829)) (node (lf 68723839311931) (lf 909801897895477256) (lf 68723839311931) (lf 68723839311931)) (node (lf 909415) (lf 108858899480588) (lf 909415) (lf 909415)) (lf 3375425)) (node (node (lf 1499287) (lf 963883575726948392) (lf 1499287) (lf 1499287)) (node (lf 48933166964745) (lf 882796792805621798) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662547) (lf 1098999263142838292) (lf 16443662547) (lf 16443662547)) (lf 3375473)) (node (node (lf 1826967) (lf 8855337974269622157364) (lf 1826967) (lf 1826967)) (node (lf 1728595) (lf 122608834773062) (lf 1728595) (lf 1728595)) (node (lf 8255266907) (lf 882806686598266936) (lf 8255266907) (lf 8255266907)) (lf 963880284506996808)) (node (node (lf 1089973376620331187) (lf 9298086860234290741312) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8389369947) (lf 7305793433487435923464) (lf 8389369947) (lf 8389369947)) (node (lf 17249018049) (lf 990907372917162066) (lf 17249018049) (lf 17249018049)) (lf 9298059812248247402512))) (node (node (node (lf 15944059559947) (lf 864786790262095912) (lf 15944059559947) (lf 15944059559947)) (node (lf 1564847) (lf 14965768204) (lf 1564847) (lf 1564847)) (node (lf 7583899689) (lf 801731996492808212) (lf 7583899689) (lf 7583899689)) (lf 3293511)) (node (node (lf 3959660571) (lf 1117024657037197352) (lf 3959660571) (lf 3959660571)) (node (lf 129207314800843) (lf 134148203995178) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250566708) (lf 882806686598234154) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3375485)) (node (node (lf 15101075617) (lf 7084387493895012302902) (lf 15101075617) (lf 15101075617)) (node (lf 16443482309) (lf 120952655151192) (lf 16443482309) (lf 16443482309)) (node (lf 114852675792889672658419804) (lf 909828287046959160) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 7084252365015470014480)) (node (node (lf 12416622771) (lf 9298086864632337252424) (lf 12416622771) (lf 12416622771)) (node (lf 139103322218653) (lf 108856348934156) (lf 139103322218653) (lf 139103322218653)) (lf 3326217) (lf 927827290380107804))))) (node (node (node (node (node (lf 90117) (lf 1116978477548240924) (lf 90117) (lf 90117)) (node (lf 1499191) (lf 8265123239698251857992) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 828753594659684364) (lf 778327) (lf 778327)) (lf 3490065)) (node (node (lf 1140973575) (lf 1080959575597105192) (lf 1140973575) (lf 1140973575)) (node (lf 11806492703664705601592) (lf 122608834625548) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 111055640805396) (lf 1925227) (lf 1925227)) (lf 3539277)) (node (node (lf 12550643867) (lf 9150395804158429397038) (lf 12550643867) (lf 12550643867)) (node (lf 981897982089117834) (lf 1004410480989077554) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980582645) (lf 107759387836458) (lf 16980582645) (lf 16980582645)) (lf 3359103)) (node (node (lf 1876149) (lf 7896071254737473241142) (lf 1876149) (lf 1876149)) (node (lf 1761367) (lf 122610311331932) (lf 1761367) (lf 1761367)) (node (lf 114852675792886373586534460) (lf 891820483057057852) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9297861653864642740240))) (node (node (node (lf 1597575) (lf 7379517370382741323804) (lf 1597575) (lf 1597575)) (node (lf 31339772813353) (lf 9150593980134220103758) (lf 31339772813353) (lf 31339772813353)) (node (lf 876645) (lf 990889780730806284) (lf 876645) (lf 876645)) (lf 3522847)) (node (node (lf 1319057) (lf 981884780365135912) (lf 1319057) (lf 1319057)) (node (lf 4899512325) (lf 14965620756) (lf 4899512325) (lf 4899512325)) (node (lf 7584210991) (lf 891813885987192852) (lf 7584210991) (lf 7584210991)) (lf 3359067)) (node (node (lf 85837127537679366701088780) (lf 8855419035764380090414) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1495254456089526284) (lf 107764957872188) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16712130775) (lf 7305793456577180106802) (lf 16712130775) (lf 16712130775)) (lf 100059182333987)) (node (node (lf 10994736874783047434250) (lf 9298276005921082507318) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332287348809) (lf 882780298318872584) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105567) (lf 134148204101692) (lf 2105567) (lf 2105567)) (lf 9150368766067990708240))) (node (node (node (lf 4765048839) (lf 9150449837458353291292) (lf 4765048839) (lf 4765048839)) (node (lf 1116998273120780468) (lf 9298240000213807661152) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876069) (lf 7248248844) (lf 1876069) (lf 1876069)) (lf 3227955)) (node (node (lf 1243008891726479364) (lf 1008911876090232872) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 127008023109831) (lf 122610311200788) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105585) (lf 1098986069003108372) (lf 2105585) (lf 2105585)) (lf 3260771)) (node (node (lf 1319067) (lf 9150422829054728552500) (lf 1319067) (lf 1319067)) (node (lf 16174932113) (lf 990899676537126980) (lf 16174932113) (lf 16174932113)) (node (lf 140754200477940) (lf 9002920932959310135346) (lf 140754200477940) (lf 140754200477940)) (lf 1116999922186387510)) (node (node (lf 1466419) (lf 9298276008120105762874) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 801715507710803976) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034785) (lf 909835982286176326) (lf 8658034785) (lf 8658034785)) (lf 7600923328666862616592))) (node (node (node (lf 9740205152082650513412) (lf 9298122869240100470812) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 68723839311925) (lf 74774039224328) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 111057922768908) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 14429642887) (lf 1008923970718318632) (lf 14429642887) (lf 14429642887)) (node (lf 5973286921) (lf 105014501408806) (lf 5973286921) (lf 5973286921)) (node (lf 16846315699) (lf 7231952430489609371686) (lf 16846315699) (lf 16846315699)) (lf 3539313)) (node (node (lf 6509830173) (lf 9298086853637220974644) (lf 6509830173) (lf 6509830173)) (node (lf 12470404365078690807826) (lf 1098987168514957382) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980598971) (lf 101162318004280) (lf 16980598971) (lf 16980598971)) (lf 1008923977362178134)) (node (node (lf 33538930286643) (lf 9298140903429819285568) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057693) (lf 909801897425715208) (lf 68725987057693) (lf 68725987057693)) (lf 3162371) (lf 8265105194513416765456)))) (node (node (node (node (lf 90119) (lf 9150368772665060474908) (lf 90119) (lf 90119)) (node (lf 93696104730989123407757334) (lf 9150593976835685220424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 101158828195852) (lf 1827031) (lf 1827031)) (lf 3227925)) (node (node (lf 13892722831) (lf 837768490630152232) (lf 13892722831) (lf 13892722831)) (node (lf 12953526433) (lf 115455096930316) (lf 12953526433) (lf 12953526433)) (node (lf 7181262891) (lf 828760191729549332) (lf 7181262891) (lf 7181262891)) (lf 3490127)) (node (node (lf 12550627467) (lf 7084387489496965791790) (lf 12550627467) (lf 12550627467)) (node (lf 7315480645) (lf 122607492595762) (lf 7315480645) (lf 7315480645)) (node (lf 16980549861) (lf 111057922768938) (lf 16980549861) (lf 16980549861)) (lf 3473791)) (node (node (lf 88859811084653856798556166) (lf 9298023804341949300790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834326425623) (lf 74768132964360) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754468946164) (lf 990899676335603772) (lf 140754468946164) (lf 140754468946164)) (lf 837748699420753936))) (node (node (node (lf 872488965) (lf 7084387479601361141788) (lf 872488965) (lf 872488965)) (node (lf 66524279136297) (lf 9298276019115222040654) (lf 66524279136297) (lf 66524279136297)) (node (lf 942115) (lf 882806686598234124) (lf 942115) (lf 942115)) (lf 3309863)) (node (node (lf 5570207763) (lf 1135007169977434152) (lf 5570207763) (lf 5570207763)) (node (lf 1026930679425286276) (lf 14965768212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194319) (lf 101162317971476) (lf 16175194319) (lf 16175194319)) (lf 3277149)) (node (node (lf 120957017759898) (lf 9150666020136072118318) (lf 120957017759898) (lf 120957017759898)) (node (lf 12322920488879339913230) (lf 12818677820) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781975) (lf 8117450195821876772914) (lf 16577781975) (lf 16577781975)) (lf 109955995164712)) (node (node (lf 61026049810471) (lf 8265006138411358617658) (lf 61026049810471) (lf 61026049810471)) (node (lf 12691900407449987498056) (lf 1098953083653881864) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056415) (lf 7748542345840383574084) (lf 2056415) (lf 2056415)) (lf 8264952072126085890064))) (node (node (node (lf 13355786375) (lf 8043681221830785957916) (lf 13355786375) (lf 13355786375)) (node (lf 138001260109979) (lf 74773166129160) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 945863679390810124) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 1243022086335799300) (lf 927851479636181032) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 8486430125394151096454) (lf 105014500868134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986896979) (lf 111057922768916) (lf 7986896979) (lf 7986896979)) (lf 3211625)) (node (node (lf 1826977) (lf 7896071253637961613364) (lf 1826977) (lf 1826977)) (node (lf 16175079569) (lf 122608700719172) (lf 16175079569) (lf 16175079569)) (node (lf 140754200477880) (lf 9002956961756329164850) (lf 140754200477880) (lf 140754200477880)) (lf 927848738507571264)) (node (node (lf 92487031301390908245950482) (lf 8265042170506912530496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675162) (lf 891787497708158984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657838145) (lf 1098987168515063878) (lf 8657838145) (lf 8657838145)) (lf 9150449830861283524624))) (node (node (node (lf 900799099506311300) (lf 9298167905236374257692) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 532543) (lf 6375505932) (lf 532543) (lf 532543)) (node (lf 1108016365720617126) (lf 1098993765584617484) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260741)) (node (node (lf 101165808402568) (lf 1008926169741606952) (lf 101165808402568) (lf 101165808402568)) (node (lf 13490512009) (lf 105015306240042) (lf 13490512009) (lf 13490512009)) (node (lf 68727597867109) (lf 91266713354278) (lf 68727597867109) (lf 68727597867109)) (lf 3309941)) (node (node (lf 1319069) (lf 9298140896832749518900) (lf 1319069) (lf 1319069)) (node (lf 16309215443) (lf 122609103372362) (lf 16309215443) (lf 16309215443)) (node (lf 16846250171) (lf 7748515317645549535288) (lf 16846250171) (lf 16846250171)) (lf 1008926169741606947)) (node (node (lf 64325524299827) (lf 9150666030031676768320) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103322218715) (lf 1098953083654602760) (lf 139103322218715) (lf 139103322218715)) (lf 3285391) (lf 9150666003643397701648)))) (node (node (node (node (lf 286739) (lf 7379508363183486566428) (lf 286739) (lf 286739)) (node (lf 101717107859607) (lf 9298276015816687157320) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600517664) (lf 7248101388) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391773)) (node (node (lf 7600842263877932630150) (lf 981883680853491752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 581699) (lf 7248535564) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 909824986230177812) (lf 68727060930667) (lf 68727060930667)) (lf 3277139)) (node (node (lf 1286173) (lf 8855301942174068244526) (lf 1286173) (lf 1286173)) (node (lf 7315480589) (lf 122607895019576) (lf 7315480589) (lf 7315480589)) (node (lf 2023543) (lf 7231952437086679138354) (lf 2023543) (lf 2023543)) (lf 963877532305375248)) (node (node (lf 126456052433063) (lf 9150512902146787754038) (lf 126456052433063) (lf 126456052433063)) (node (lf 118211661586583) (lf 882780298318807048) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754468896988) (lf 1098987168514752572) (lf 140754468896988) (lf 140754468896988)) (lf 981863889644093456))) (node (node (node (lf 4630618117) (lf 9150422815860589019164) (lf 4630618117) (lf 4630618117)) (node (lf 66524816023593) (lf 9298167937122211463254) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 101160975794188) (lf 1990885) (lf 1990885)) (lf 3260715)) (node (node (lf 12013723795) (lf 1008908577555300392) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821735768226848834) (lf 108858027065364) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911023) (lf 111055640952852) (lf 16040911023) (lf 16040911023)) (lf 3440993)) (node (node (lf 14765260957) (lf 7084369478396991160372) (lf 14765260957) (lf 14765260957)) (node (lf 16040714439) (lf 891820484734795844) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 891810588660383794) (lf 2039929) (lf 2039929)) (lf 136347495235619)) (node (node (lf 1071961176664227982) (lf 8265042167208377647162) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 74774038790152) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 9002920942854914785348) (lf 2023615) (lf 2023615)) (lf 7084369458605781860368))) (node (node (node (lf 13355901063) (lf 9298059818845317169180) (lf 13355901063) (lf 13355901063)) (node (lf 137451705688218) (lf 1004410478170505224) (lf 137451705688218) (lf 137451705688218)) (node (lf 2007269) (lf 1098986069003108364) (lf 2007269) (lf 2007269)) (lf 3359035)) (node (node (lf 5838921751) (lf 1080973869248479272) (lf 5838921751) (lf 5838921751)) (node (lf 48933166964805) (lf 1004403883113906214) (lf 48933166964805) (lf 48933166964805)) (node (lf 7718199347) (lf 7248478228) (lf 7718199347) (lf 7718199347)) (lf 3244397)) (node (node (lf 1826971) (lf 9150449850652492824628) (lf 1826971) (lf 1826971)) (node (lf 131956429406352) (lf 945864779774967878) (lf 131956429406352) (lf 131956429406352)) (node (lf 8389615675) (lf 990889781804892210) (lf 8389615675) (lf 8389615675)) (lf 1080971125838446656)) (node (node (lf 133602945179827) (lf 8043708263219759530048) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510321755) (lf 990866690986704904) (lf 6510321755) (lf 6510321755)) (node (lf 17249050817) (lf 1098989367538155594) (lf 17249050817) (lf 17249050817)) (lf 8265042144118633463824))) (node (node (node (lf 13624270987) (lf 810743593928343592) (lf 13624270987) (lf 13624270987)) (node (lf 1581247) (lf 105015306240012) (lf 1581247) (lf 1581247)) (node (lf 8121000009) (lf 120953527566348) (lf 8121000009) (lf 8121000009)) (lf 3211591)) (node (node (lf 101165808402568) (lf 1080987063388209192) (lf 101165808402568) (lf 101165808402568)) (node (lf 6107553867) (lf 107758515421226) (lf 6107553867) (lf 6107553867)) (node (lf 13724936103172250681396) (lf 882803388063301674) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539321)) (node (node (lf 1319057) (lf 9150666023434607001652) (lf 1319057) (lf 1319057)) (node (lf 14832787653) (lf 990907373118521426) (lf 14832787653) (lf 14832787653)) (node (lf 68727329366109) (lf 9002893914660080746552) (lf 68727329366109) (lf 68727329366109)) (lf 702640709391581200)) (node (node (lf 64325255864341) (lf 8043708267617806041160) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053766813) (lf 101158828015628) (lf 139103053766813) (lf 139103053766813)) (lf 3178761) (lf 837755296490520604)))) (node (node (node (node (lf 1204357) (lf 9150395794262824747036) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651826838) (lf 8855419053356566134862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821469) (lf 882803388063301644) (lf 17248821469) (lf 17248821469)) (lf 3359007)) (node (node (lf 1224996691971784716) (lf 1135006070465789992) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1630403) (lf 134155384815628) (lf 1630403) (lf 1630403)) (node (lf 8389533805) (lf 97863783038996) (lf 8389533805) (lf 8389533805)) (lf 3178841)) (node (node (lf 51129237020685) (lf 8855337970971087274030) (lf 51129237020685) (lf 51129237020685)) (node (lf 7315628045) (lf 101161445818424) (lf 7315628045) (lf 7315628045)) (node (lf 7986798679) (lf 97862440943666) (lf 7986798679) (lf 7986798679)) (lf 963877533110681628)) (node (node (lf 3825541159) (lf 9150593966940080570422) (lf 3825541159) (lf 3825541159)) (node (lf 999917328870719638) (lf 74774038544392) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457138689183988937637950) (lf 120952453791804) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1134986279256391696))) (node (node (node (lf 1613957) (lf 7896071240443822080028) (lf 1613957) (lf 1613957)) (node (lf 16711622839) (lf 9298167939321234718810) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 108856349261836) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 14161436819) (lf 900825483422728232) (lf 14161436819) (lf 14161436819)) (node (lf 98531217821735768159698950) (lf 122609640030228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211053) (lf 891820483057057812) (lf 7584211053) (lf 7584211053)) (lf 3539297)) (node (node (lf 188431) (lf 7084387492795500675124) (lf 188431) (lf 188431)) (node (lf 16174932169) (lf 945863680263340100) (lf 16174932169) (lf 16174932169)) (node (lf 8120901689) (lf 7748542335944778924082) (lf 8120901689) (lf 8120901689)) (lf 1116999921649516590)) (node (node (lf 1581201) (lf 8855446063959214129210) (lf 1581201) (lf 1581201)) (node (lf 121510733439179) (lf 7453286321284087955464) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 107759388000324) (lf 8658067569) (lf 8658067569)) (lf 8043618164838932889616))) (node (node (node (lf 40133315338245) (lf 8855364982673246896156) (lf 40133315338245) (lf 40133315338245)) (node (lf 33539064504349) (lf 945830694914506760) (lf 33539064504349) (lf 33539064504349)) (node (lf 843847) (lf 1098987168514752524) (lf 843847) (lf 843847)) (lf 3408193)) (node (node (lf 1761431) (lf 981897974504865832) (lf 1761431) (lf 1761431)) (node (lf 4899528713) (lf 1004410480183771174) (lf 4899528713) (lf 4899528713)) (node (lf 16443662515) (lf 134148204101652) (lf 16443662515) (lf 16443662515)) (lf 3408241)) (node (node (lf 8191210140627507527822) (lf 9150485879449511854132) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026216531) (lf 990900776048754758) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255135803) (lf 891813885987225656) (lf 8255135803) (lf 8255135803)) (lf 1008916280780783688)) (node (node (lf 1089971177462849682) (lf 8855401031261475225664) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6241869853) (lf 7453367386077380771848) (lf 6241869853) (lf 6241869853)) (node (lf 17248952545) (lf 1098993765584830546) (lf 17248952545) (lf 17248952545)) (lf 7896134284241535614992))) (node (node (node (lf 1140957195) (lf 900815587817930792) (lf 1140957195) (lf 1140957195)) (node (lf 1581121) (lf 107764957872140) (lf 1581121) (lf 1581121)) (node (lf 8120770601) (lf 91263491948564) (lf 8120770601) (lf 8120770601)) (lf 3342663)) (node (node (lf 6107144219) (lf 1135039055815114792) (lf 6107144219) (lf 6107144219)) (node (lf 120410416439435) (lf 134155384815658) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712114419) (lf 5906071594) (lf 16712114419) (lf 16712114419)) (lf 3391869)) (node (node (lf 319523) (lf 8264979114614571089974) (lf 319523) (lf 319523)) (node (lf 134155184259268) (lf 7248535640) (lf 134155184259268) (lf 134155184259268)) (node (lf 114852675792889672658419772) (lf 945857084065988664) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 7379400270195359711248)) (node (node (lf 134702591025331) (lf 8043744296414825070664) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353181) (lf 111055640625164) (lf 16980353181) (lf 16980353181)) (lf 3244301) (lf 963856087935942684))))) (node (node (node (node (node (lf 155653) (lf 1134992876326158364) (lf 155653) (lf 155653)) (node (lf 31339772796967) (lf 8855419050058031251528) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 91263491948556) (lf 778319) (lf 778319)) (lf 3522833)) (node (node (lf 3154255887) (lf 1116988373152940072) (lf 3154255887) (lf 3154255887)) (node (lf 96718788228421268288241696) (lf 111057050353676) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 5905924116) (lf 7315742795) (lf 7315742795)) (lf 3359055)) (node (node (lf 14698127515) (lf 6863008546213539004462) (lf 14698127515) (lf 14698127515)) (node (lf 1053955576127045770) (lf 1004411580500721714) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712114405) (lf 1098986069003108394) (lf 16712114405) (lf 16712114405)) (lf 3383707)) (node (node (lf 15302295684) (lf 8265006136212335362102) (lf 15302295684) (lf 15302295684)) (node (lf 48934106587207) (lf 1099000919389798492) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245789) (lf 909834881834975292) (lf 139105067245789) (lf 139105067245789)) (lf 783705503087001616))) (node (node (node (lf 1204363) (lf 8264961085922410414108) (lf 1204363) (lf 1204363)) (node (lf 66524279136309) (lf 9298167932724164952142) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 97863783038988) (lf 942181) (lf 942181)) (lf 3162407)) (node (node (lf 1204243) (lf 1008906378532012072) (lf 1204243) (lf 1204243)) (node (lf 11953940559313576148996) (lf 97862910623764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449731119) (lf 945857082320945172) (lf 7449731119) (lf 7449731119)) (lf 3391835)) (node (node (lf 85837127663781805736280084) (lf 8855446057362144362542) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1495254456089477132) (lf 107758515421244) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16712130743) (lf 7453367409167124955186) (lf 16712130743) (lf 16712130743)) (lf 105557411561507)) (node (node (lf 10994736881380117200906) (lf 7379562422871689527354) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526963769431) (lf 891787497707831304) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105535) (lf 7453376426261984362564) (lf 2105535) (lf 2105535)) (lf 6862999522521609830416))) (node (node (node (lf 9597689991) (lf 9298023790048298139676) (lf 9597689991) (lf 9597689991)) (node (lf 1531963) (lf 9298276029010826690656) (lf 1531963) (lf 1531963)) (node (lf 893029) (lf 134148203708428) (lf 893029) (lf 893029)) (lf 3277107)) (node (node (lf 1243022086335799314) (lf 1080969471201902632) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 118211393151111) (lf 7248535572) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990771) (lf 108857557303316) (lf 1990771) (lf 1990771)) (lf 3309923)) (node (node (lf 1319063) (lf 9297996781644673400884) (lf 1319063) (lf 1319063)) (node (lf 16175079625) (lf 1004423676336767044) (lf 16175079625) (lf 16175079625)) (node (lf 1153058410315284664) (lf 945853784188928050) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 878307492936286266)) (node (node (lf 32439284441139) (lf 7600959383852160712768) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410684874907) (lf 9002812823478508863496) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034753) (lf 909835983628353606) (lf 8658034753) (lf 8658034753)) (lf 8043645186436697161744))) (node (node (node (lf 13490004103) (lf 8265123215508996046876) (lf 13490004103) (lf 13490004103)) (node (lf 68723839311901) (lf 1098953083654496264) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 1098989367538040844) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 14429905047) (lf 1080981565829988392) (lf 14429905047) (lf 14429905047)) (node (lf 12101460469257547055112) (lf 1098983323579875366) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16309182643) (lf 828753598149492774) (lf 16309182643) (lf 16309182643)) (lf 3178869)) (node (node (lf 4362346513) (lf 8265123228703135580212) (lf 4362346513) (lf 4362346513)) (node (lf 12470512451469747699730) (lf 1099000917913403462) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315739) (lf 1098979471933276216) (lf 16846315739) (lf 16846315739)) (lf 1080981571400237142)) (node (node (lf 31339638579221) (lf 8855446067257749012544) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389369885) (lf 909801898767892488) (lf 8389369885) (lf 8389369885)) (lf 3187075) (lf 8265123208911926280208)))) (node (node (node (node (lf 155655) (lf 6715425576528734748700) (lf 155655) (lf 155655)) (node (lf 101717107957927) (lf 9298167929425630068808) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 4026875916) (lf 1827023) (lf 1827023)) (lf 3277077)) (node (node (lf 11745222795) (lf 864790088797028392) (lf 11745222795) (lf 11745222795)) (node (lf 17248559289) (lf 6376062988) (lf 17248559289) (lf 17248559289)) (node (lf 16040943819) (lf 97860561813524) (lf 16040943819) (lf 16040943819)) (lf 3539279)) (node (node (lf 14698111115) (lf 9297996778346138517550) (lf 14698111115) (lf 14698111115)) (node (lf 5033730061) (lf 1004423675128807474) (lf 5033730061) (lf 5033730061)) (node (lf 139104664461493) (lf 7248478250) (lf 139104664461493) (lf 139104664461493)) (lf 3506559)) (node (node (lf 88859811120682653817520134) (lf 9150485880549023481910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215151126) (lf 74769609359368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606975708) (lf 107759387836476) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 864770297587630096))) (node (node (node (lf 1409359877) (lf 7379535384781250838556) (lf 1409359877) (lf 1409359877)) (node (lf 35737953542185) (lf 8265123247394833252438) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 891813885987192844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 3422740499) (lf 864793387331960872) (lf 3422740499) (lf 3422740499)) (node (lf 1630279) (lf 107764957872148) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 1098979471933243412) (lf 16175194287) (lf 16175194287)) (lf 3318163)) (node (node (lf 120957017759898) (lf 9298239972726016966702) (lf 120957017759898) (lf 120957017759898)) (node (lf 13893198023) (lf 14966161468) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 882803390747803698) (lf 16577781943) (lf 16577781943)) (lf 109964249595944)) (node (node (lf 11142328850567594852366) (lf 8855301948771138011194) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549291054346977352) (lf 747672308961034248) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2056383) (lf 909834882774548548) (lf 2056383) (lf 2056383)) (lf 8855247882485865283600))) (node (node (node (lf 11208351879) (lf 8265042150715703230492) (lf 11208351879) (lf 11208351879)) (node (lf 104466155454618) (lf 74773166194696) (lf 104466155454618) (lf 104466155454618)) (node (lf 7315693637) (lf 107758045659148) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 1237015) (lf 963880277192015912) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 860285396503117862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986896947) (lf 115455969345556) (lf 7986896947) (lf 7986896947)) (lf 3260777)) (node (node (lf 1269911) (lf 8043645206227906461748) (lf 1269911) (lf 1269911)) (node (lf 131956429406408) (lf 1098986074036666436) (lf 131956429406408) (lf 131956429406408)) (node (lf 140754200461496) (lf 990889780731117618) (lf 140754200461496) (lf 140754200461496)) (lf 963877535526600768)) (node (node (lf 92487031319405306755432466) (lf 8855337980866691924032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029609626) (lf 909801896486076424) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050873) (lf 945866978328461386) (lf 17249050873) (lf 17249050873)) (lf 9298023783451228373008))) (node (node (node (lf 1138699) (lf 9150666010240467468316) (lf 1138699) (lf 1138699)) (node (lf 516155) (lf 14965440524) (lf 516155) (lf 516155)) (node (lf 8121098343) (lf 120952453791756) (lf 8121098343) (lf 8121098343)) (lf 3293509)) (node (node (lf 10738647176) (lf 1080983764853276712) (lf 10738647176) (lf 10738647176)) (node (lf 13490495625) (lf 105015708942378) (lf 13490495625) (lf 13490495625)) (node (lf 68727597867061) (lf 1098969576328626214) (lf 68727597867061) (lf 68727597867061)) (lf 3252619)) (node (node (lf 10805813393) (lf 8855446060660679245876) (lf 10805813393) (lf 10805813393)) (node (lf 16309248211) (lf 1098989367538212938) (lf 16309248211) (lf 16309248211)) (node (lf 16846119099) (lf 882806687940509752) (lf 16846119099) (lf 16846119099)) (lf 1117015865977405536)) (node (node (lf 64324987412501) (lf 9298239982621621616704) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890977949) (lf 91262015406092) (lf 123709890977949) (lf 123709890977949)) (lf 3293443) (lf 783712100156768284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7600869292068403839004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669479) (lf 8043744299713359953998) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095537184) (lf 134148203560972) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3473693)) (node (node (lf 1187857) (lf 1008905279020367912) (lf 1187857) (lf 1187857)) (node (lf 614467) (lf 14966161420) (lf 614467) (lf 614467)) (node (lf 7584194667) (lf 945853783786012692) (lf 7584194667) (lf 7584194667)) (lf 3293523)) (node (node (lf 33537051025429) (lf 9150449847353957941294) (lf 33537051025429) (lf 33537051025429)) (node (lf 7315628101) (lf 882810542673657912) (lf 7315628101) (lf 7315628101)) (node (lf 8121147479) (lf 9002839868166017318962) (lf 8121147479) (lf 8121147479)) (lf 1116999919636250640)) (node (node (lf 126455515504774) (lf 8855401025763917086774) (lf 126455515504774) (lf 126455515504774)) (node (lf 135804116164759) (lf 891787497707765768) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056891) (lf 111056580591676) (lf 1056891) (lf 1056891)) (lf 1008885487810969616))) (node (node (node (lf 4630683653) (lf 9297996768450533867548) (lf 4630683653) (lf 4630683653)) (node (lf 12416639157) (lf 9150666042126304673878) (lf 12416639157) (lf 12416639157)) (node (lf 1876163) (lf 990893079265738764) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 14161207443) (lf 1080966172666970152) (lf 14161207443) (lf 14161207443)) (node (lf 98530627489893313900199942) (lf 122608834625556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040714415) (lf 5906071572) (lf 16040714415) (lf 16040714415)) (lf 3473761)) (node (node (lf 270351) (lf 8855256909476329340980) (lf 270351) (lf 270351)) (node (lf 16040714383) (lf 1004411581708681284) (lf 16040714383) (lf 16040714383)) (node (lf 8121147481) (lf 8117459203021131530290) (lf 8121147481) (lf 8121147481)) (lf 136347495456808)) (node (node (lf 1581231) (lf 8855337977568157040698) (lf 1581231) (lf 1581231)) (node (lf 104575551798932480008470554) (lf 1098953083654062088) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445859000902036996286) (lf 945863679793578052) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 8043600150440423374864))) (node (node (node (lf 13356032135) (lf 7896134290838605381660) (lf 13356032135) (lf 13356032135)) (node (lf 35738222026805) (lf 891787499385962504) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876165) (lf 909835981346619404) (lf 1876165) (lf 1876165)) (lf 3391803)) (node (node (lf 1237139) (lf 1117002666804314152) (lf 1237139) (lf 1237139)) (node (lf 4899528773) (lf 105014501015590) (lf 4899528773) (lf 4899528773)) (node (lf 16577896691) (lf 134148203937812) (lf 16577896691) (lf 16577896691)) (lf 3342701)) (node (node (lf 1237135) (lf 9298023803242437673012) (lf 1237135) (lf 1237135)) (node (lf 1080987069697294480) (lf 1004418178912763974) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8255332443) (lf 9003001997752602951730) (lf 8255332443) (lf 8255332443)) (lf 1116999922857476160)) (node (node (lf 102816485367955) (lf 8855365002464456196160) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725987057755) (lf 74774038937608) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018097) (lf 990902975944425546) (lf 17249018097) (lf 17249018097)) (lf 8855337954478412857360))) (node (node (node (lf 13624369291) (lf 819750793317302312) (lf 13624369291) (lf 13624369291)) (node (lf 1564859) (lf 105015708942348) (lf 1564859) (lf 1564859)) (node (lf 8121098313) (lf 1098999263142838284) (lf 8121098313) (lf 8121098313)) (lf 3227975)) (node (node (lf 12349341832) (lf 1117015860944044072) (lf 12349341832) (lf 12349341832)) (node (lf 7181393995) (lf 122608834625578) (lf 7181393995) (lf 7181393995)) (node (lf 13724918087124272316468) (lf 97862440861738) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3187075)) (node (node (lf 1581217) (lf 9298239976024551850036) (lf 1581217) (lf 1581217)) (node (lf 16443482323) (lf 1004423677276291154) (lf 16443482323) (lf 16443482323)) (node (lf 68727329366077) (lf 891813887195267128) (lf 68727329366077) (lf 68727329366077)) (lf 6641530507245635469328)) (node (node (lf 64325524299797) (lf 8265069196502723313736) (lf 64325524299797) (lf 64325524299797)) (node (lf 16980386013) (lf 4026695692) (lf 16980386013) (lf 16980386013)) (lf 3211529) (lf 864776894657396764)))) (node (node (node (node (lf 1597573) (lf 9297969746852769595420) (lf 1597573) (lf 1597573)) (node (lf 9076653868811560468630) (lf 9150566958536455831630) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304993) (lf 891810587452260364) (lf 15101304993) (lf 15101304993)) (lf 3408159)) (node (node (lf 1224996691971784712) (lf 837769590141796392) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1663171) (lf 105014500835348) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 1098976173398310932) (lf 8389501029) (lf 8389501029)) (lf 3211609)) (node (node (lf 51131384569877) (lf 9298059828740921819182) (lf 51131384569877) (lf 51131384569877)) (node (lf 1495254456089526340) (lf 105015709368376) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7986667575) (lf 990889780730888242) (lf 7986667575) (lf 7986667575)) (lf 1116999920441557020)) (node (node (lf 2751782921) (lf 9298167919530025418806) (lf 2751782921) (lf 2751782921)) (node (lf 1108007568553951382) (lf 1098953083653816328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105595) (lf 7248478268) (lf 2105595) (lf 2105595)) (lf 6641611572038928285712))) (node (node (node (lf 1105927) (lf 8043645193033766928412) (lf 1105927) (lf 1105927)) (node (lf 12953526453) (lf 9150666044325327929434) (lf 12953526453) (lf 12953526453)) (node (lf 1990891) (lf 111055640952844) (lf 1990891) (lf 1990891)) (lf 3506479)) (node (node (lf 945853788618670227) (lf 927847081589604392) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 118211393167559) (lf 6376062996) (lf 118211393167559) (lf 118211393167559)) (node (lf 8657969261) (lf 909834881834975252) (lf 8657969261) (lf 8657969261)) (lf 3162467)) (node (node (lf 516119) (lf 7379535397975390371892) (lf 516119) (lf 516119)) (node (lf 13893181585) (lf 1004418178778546244) (lf 13893181585) (lf 13893181585)) (node (lf 113643749955258445950812216) (lf 909824987169898546) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963877534721294388)) (node (node (lf 1974465) (lf 9150593969139103825978) (lf 1974465) (lf 1974465)) (node (lf 138003542139091) (lf 7748434226463977652232) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067553) (lf 1098986069003272260) (lf 8658067553) (lf 8658067553)) (lf 9150422809263519252496))) (node (node (node (lf 40134926016521) (lf 9298086840443081441308) (lf 40134926016521) (lf 40134926016521)) (node (lf 68723570860085) (lf 74773166751752) (lf 68723570860085) (lf 68723570860085)) (node (lf 843815) (lf 945866977925742604) (lf 843815) (lf 843815)) (lf 3440961)) (node (node (lf 12282159251) (lf 1008919572671741992) (lf 12282159251) (lf 12282159251)) (node (lf 5973286981) (lf 1004411579695415334) (lf 5973286981) (lf 5973286981)) (node (lf 16577880275) (lf 801731997163995174) (lf 16577880275) (lf 16577880275)) (lf 3457393)) (node (node (lf 1318945) (lf 9298059832039456702516) (lf 1318945) (lf 1318945)) (node (lf 63227757748243) (lf 1004423676470984774) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980599027) (lf 945857082320977976) (lf 16980599027) (lf 16980599027)) (lf 1117002671837872200)) (node (node (lf 1089973376486105234) (lf 9298122889031309770816) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 68725718605853) (lf 882780299661443080) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952513) (lf 120953527566424) (lf 17248952513) (lf 17248952513)) (lf 8043708236831480463376))) (node (node (node (lf 1946296333) (lf 927837185984806952) (lf 1946296333) (lf 1946296333)) (node (lf 35738222010401) (lf 107758515421196) (lf 35738222010401) (lf 35738222010401)) (node (lf 13282196226605658701896) (lf 4026875924) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3424585)) (node (node (lf 6107389979) (lf 1135043453861691432) (lf 6107389979) (lf 6107389979)) (node (lf 129206509461643) (lf 882803388063408178) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980549875) (lf 134148203708458) (lf 16980549875) (lf 16980549875)) (lf 3416479)) (node (node (lf 352291) (lf 9297996782744185028662) (lf 352291) (lf 352291)) (node (lf 14765670596) (lf 134148203995224) (lf 14765670596) (lf 14765670596)) (node (lf 114852675792889672658288700) (lf 101162318233656) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043483056850111528976)) (node (node (lf 16443154611) (lf 8855401035659521736776) (lf 16443154611) (lf 16443154611)) (node (lf 1135030266232520860) (lf 5905743884) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3375377) (lf 981870486713860124))))) (node (node (node (node (node (lf 286725) (lf 6862972507520915324956) (lf 286725) (lf 286725)) (node (lf 93696104730989123407855654) (lf 9298140907827865796680) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 1098969576328445964) (lf 1843423) (lf 1843423)) (lf 3178773)) (node (node (lf 5301739535) (lf 1135002771930857512) (lf 5301739535) (lf 5301739535)) (node (lf 11806492703664705601568) (lf 122609103093772) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 7248101396) (lf 7315742763) (lf 7315742763)) (lf 3408207)) (node (node (lf 12550627475) (lf 8855256906177794457646) (lf 12550627475) (lf 12550627475)) (node (lf 1053962173196812426) (lf 945853783786119218) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905641205941) (lf 108858899480618) (lf 136905641205941) (lf 136905641205941)) (lf 3408255)) (node (node (lf 1368103) (lf 8855301946572114755638) (lf 1368103) (lf 1368103)) (node (lf 48934106587159) (lf 134148204101727) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304224719069) (lf 945863679390810172) (lf 141304224719069) (lf 141304224719069)) (lf 810727101253877776))) (node (node (node (lf 873778601320824964) (lf 9150404801462079504412) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 35737953558569) (lf 9150666037728258162766) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 1098976173398310924) (lf 942183) (lf 942183)) (lf 3211559)) (node (node (lf 1812111379) (lf 1080963973643681832) (lf 1812111379) (lf 1812111379)) (node (lf 15369576645) (lf 101161445556244) (lf 15369576645) (lf 15369576645)) (node (lf 16175194347) (lf 101160975794196) (lf 16175194347) (lf 16175194347)) (lf 3473755)) (node (node (lf 85837127663781805736280076) (lf 9150593962542034059310) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1695823) (lf 122608700391484) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 7748515314347014651954) (lf 16577880279) (lf 16577880279)) (lf 105557613084712)) (node (node (lf 1433647) (lf 7600923351756606799930) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 74772696432648) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056439) (lf 891820484265033796) (lf 2056439) (lf 2056439)) (lf 7084360451406527102992))) (node (node (node (lf 10134560903) (lf 7600959364060951412764) (lf 10134560903) (lf 10134560903)) (node (lf 33539064487979) (lf 9298276037806919712880) (lf 33539064487979) (lf 33539064487979)) (node (lf 958565) (lf 891820483057057804) (lf 958565) (lf 958565)) (lf 3309875)) (node (node (lf 1243022085866012676) (lf 1116998268757737512) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8486466157489772093634) (lf 14966161428) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852679251) (lf 1098987168514752532) (lf 7852679251) (lf 7852679251)) (lf 3342691)) (node (node (lf 1319055) (lf 7379562419573154644020) (lf 1319055) (lf 1319055)) (node (lf 15101141137) (lf 107764958199876) (lf 15101141137) (lf 15101141137)) (node (lf 1153058410315284664) (lf 8117513246216660074546) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 963877535123947578)) (node (node (lf 92484965266054652776169490) (lf 7896107289032050409536) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029675210) (lf 828737104132898824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969249) (lf 990900775847395398) (lf 8657969249) (lf 8657969249)) (lf 8265006115321614434320))) (node (node (node (lf 13490004101) (lf 8855446047466539712540) (lf 13490004101) (lf 13490004101)) (node (lf 68723570810909) (lf 1099000913752653832) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 115454627168268) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 12416376969) (lf 1117010363385823272) (lf 12416376969) (lf 12416376969)) (node (lf 13490512069) (lf 1098969576328912934) (lf 13490512069) (lf 13490512069)) (node (lf 2007157) (lf 882796790993616934) (lf 2007157) (lf 2007157)) (lf 3195253)) (node (node (lf 6509830161) (lf 8855419039062914973748) (lf 6509830161) (lf 6509830161)) (node (lf 12470512453668770955282) (lf 111057050468426) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315707) (lf 7305793459875714990136) (lf 16846315707) (lf 16846315707)) (lf 1117010368419266646)) (node (node (lf 64325255864371) (lf 9150593972437638709312) (lf 64325255864371) (lf 64325255864371)) (node (lf 12839492374438441861148) (lf 9002956938666584981512) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3195139) (lf 8855419019271705673744)))) (node (node (node (node (lf 155659) (lf 6862999529118679597084) (lf 155659) (lf 155659)) (node (lf 101717107957911) (lf 9150666034429723279432) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 107756703268876) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 11745222791) (lf 900818886352863272) (lf 11745222791) (lf 11745222791)) (node (lf 1153027620231119008) (lf 120952655151116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 882803388063301652) (lf 16846250187) (lf 16846250187)) (lf 3162451)) (node (node (lf 14698373275) (lf 7379562416274619760686) (lf 14698373275) (lf 14698373275)) (node (lf 7315628107) (lf 105015306715186) (lf 7315628107) (lf 7315628107)) (node (lf 16980549813) (lf 134148204101674) (lf 16980549813) (lf 16980549813)) (lf 3539327)) (node (node (lf 127005875364007) (lf 9298059833138968330294) (lf 127005875364007) (lf 127005875364007)) (node (lf 103367511432038939215052822) (lf 801715503818178568) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754468946140) (lf 1098986069003108412) (lf 140754468946140) (lf 140754468946140)) (lf 900799095143464976))) (node (node (node (lf 4630585349) (lf 8264979100320919928860) (lf 4630585349) (lf 4630585349)) (node (lf 66524816023605) (lf 9298140915524447191126) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 909828284765110284) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 3422773267) (lf 900822184887795752) (lf 3422773267) (lf 3422773267)) (node (lf 47834058006599) (lf 107758515421204) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943823) (lf 107756703416340) (lf 16040943823) (lf 16040943823)) (lf 3375457)) (node (node (lf 120957017759898) (lf 9298276001523035996206) (lf 120957017759898) (lf 120957017759898)) (node (lf 16040714443) (lf 134148203995196) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 9002893911361545863218) (lf 16577650871) (lf 16577650871)) (lf 123151745089571)) (node (node (lf 11142328850567594819598) (lf 9150449853951027707962) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248486510664) (lf 801715503818424328) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2023663) (lf 8117477227315245695044) (lf 2023663) (lf 2023663)) (lf 9150395787665754980368))) (node (node (node (lf 13355835527) (lf 8855337961075482624028) (lf 13355835527) (lf 13355835527)) (node (lf 137451705688242) (lf 1004393985495842824) (lf 137451705688242) (lf 137451705688242)) (node (lf 7852564549) (lf 990899676335603724) (lf 7852564549) (lf 7852564549)) (lf 3473719)) (node (node (lf 3691175955) (lf 981894675969933352) (lf 3691175955) (lf 3691175955)) (node (lf 8486466157489704943750) (lf 1004400584578973734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255332435) (lf 1098993765584617492) (lf 8255332435) (lf 8255332435)) (lf 3309929)) (node (node (lf 1269903) (lf 8265006135112823734324) (lf 1269903) (lf 1269903)) (node (lf 123159128375440) (lf 1098986069003329604) (lf 123159128375440) (lf 123159128375440)) (node (lf 2056315) (lf 97863783350322) (lf 2056315) (lf 2056315)) (lf 981891934036115520)) (node (node (lf 102816619602099) (lf 9150485886046581620800) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956382669815962) (lf 945830694041911304) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050865) (lf 945866979670638666) (lf 17249050865) (lf 17249050865)) (lf 7600959357463881646096))) (node (node (node (lf 2885787659) (lf 9298239962830412316700) (lf 2885787659) (lf 2885787659)) (node (lf 516151) (lf 105014500835340) (lf 516151) (lf 516151)) (node (lf 8121098341) (lf 7248478220) (lf 8121098341) (lf 8121098341)) (lf 3342661)) (node (node (lf 12349341846) (lf 1117012562409111592) (lf 12349341846) (lf 12349341846)) (node (lf 110514207752328) (lf 12818284586) (lf 110514207752328) (lf 110514207752328)) (node (lf 13724936103172250681444) (lf 909818390100131878) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3424633)) (node (node (lf 12953329821) (lf 9150593965840568942644) (lf 12953329821) (lf 12953329821)) (node (lf 133605361344659) (lf 115455096979538) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298289549712696230074) (lf 8117450199120411656248) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1117024662070427760)) (node (node (lf 33538930286613) (lf 9298276011418640646208) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353243) (lf 2818736140) (lf 16980353243) (lf 16980353243)) (lf 3326211) (lf 810733698323644444)))) (node (node (node (node (lf 1106053) (lf 8264952078723155656732) (lf 1106053) (lf 1106053)) (node (lf 7010591510958326464662) (lf 8265105228598277226574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 828760191729549324) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077)) (node (node (lf 10035172900632860393480) (lf 1080962874132037672) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 680003) (lf 134153237331980) (lf 680003) (lf 680003)) (node (lf 8389501035) (lf 97862440861716) (lf 8389501035) (lf 8389501035)) (lf 3342675)) (node (node (lf 33537319477269) (lf 9298023799943902789678) (lf 33537319477269) (lf 33537319477269)) (node (lf 6241689613) (lf 882806688410271800) (lf 6241689613) (lf 6241689613)) (node (lf 8121147447) (lf 882803388063383602) (lf 8121147447) (lf 8121147447)) (lf 85766403588124)) (node (node (lf 126456052375686) (lf 8855419040162426601526) (lf 126456052375686) (lf 126456052375686)) (node (lf 135804116066455) (lf 909801896485683208) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056879) (lf 111057922768956) (lf 1056879) (lf 1056879)) (lf 1080943082922639376))) (node (node (node (lf 1122437) (lf 7379562406379015110684) (lf 1122437) (lf 1122437)) (node (lf 136901614297269) (lf 8855446081551400173658) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 101162317971468) (lf 1925351) (lf 1925351)) (lf 3326251)) (node (node (lf 12013756563) (lf 1116994970222805032) (lf 12013756563) (lf 12013756563)) (node (lf 98531217785703672605851654) (lf 111057050353684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855513644349823500462) (lf 7248248852) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145)) (node (node (lf 221207) (lf 9150404814656219037748) (lf 221207) (lf 221207)) (node (lf 8781650092016033906830) (lf 909834883244310596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131097) (lf 891810590002561074) (lf 8121131097) (lf 8121131097)) (lf 136352529055784)) (node (node (lf 1433745) (lf 9150485882748046737466) (lf 1433745) (lf 1433745)) (node (lf 104576584825608357357961242) (lf 7231925392399170682888) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 945863681135755332) (lf 2105473) (lf 2105473)) (lf 9150404794865009737744))) (node (node (node (lf 1122313) (lf 8043708243428550230044) (lf 1122313) (lf 1122313)) (node (lf 35738222026781) (lf 1004411577682149384) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 108857557303308) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 1237127) (lf 1135017065582231592) (lf 1237127) (lf 1237127)) (node (lf 5973286983) (lf 882810541465698342) (lf 5973286983) (lf 5973286983)) (node (lf 16846332147) (lf 120953527566356) (lf 16846332147) (lf 16846332147)) (lf 3285391)) (node (node (lf 1564823) (lf 8265042163909842763828) (lf 1564823) (lf 1564823)) (node (lf 131956429357200) (lf 108858027212870) (lf 131956429357200) (lf 131956429357200)) (node (lf 8255332411) (lf 1098976173398786098) (lf 8255332411) (lf 8255332411)) (lf 1135014321366990912)) (node (node (lf 837769598330101906) (lf 9150512907644345892928) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 53332555816989) (lf 1098953083654209544) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018081) (lf 1098989367538319434) (lf 17249018081) (lf 17249018081)) (lf 9150485859658302554128))) (node (node (node (lf 111061010333835) (lf 837765192095219752) (lf 111061010333835) (lf 111061010333835)) (node (lf 1564855) (lf 12818284556) (lf 1564855) (lf 1564855)) (node (lf 8121098281) (lf 134148204101644) (lf 8121098281) (lf 8121098281)) (lf 3260743)) (node (node (lf 1269787) (lf 1135030259721961512) (lf 1269787) (lf 1269787)) (node (lf 6107521035) (lf 122610311200810) (lf 6107521035) (lf 6107521035)) (node (lf 13724936101522781798452) (lf 97863783039018) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3219847)) (node (node (lf 1843361) (lf 9298276004821570879540) (lf 1843361) (lf 1843361)) (node (lf 16443400389) (lf 1099000918718709842) (lf 16443400389) (lf 16443400389)) (node (lf 68727329235005) (lf 909828285704781880) (lf 68727329235005) (lf 68727329235005)) (lf 6862891436130552741904)) (node (node (lf 11363716799950966136882) (lf 9150512912042392404040) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101304989) (lf 107756703088652) (lf 15101304989) (lf 15101304989)) (lf 3293449) (lf 900805692213231644)))) (node (node (node (node (lf 1138823) (lf 6863008536317934354460) (lf 1138823) (lf 1138823)) (node (lf 1515577) (lf 9298140911126400680014) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 909824986230177804) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3473695)) (node (node (lf 1224996691971768328) (lf 864791188308672552) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1728707) (lf 122606686879764) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 101159096746004) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277145)) (node (node (lf 51131384569869) (lf 9150512897748741242926) (lf 51131384569869) (lf 51131384569869)) (node (lf 1495245658788495372) (lf 101162318291000) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16712130803) (lf 97863783120946) (lf 16712130803) (lf 16712130803)) (lf 98959536488483)) (node (node (lf 3825541129) (lf 9150666024534118629430) (lf 3825541129) (lf 3825541129)) (node (lf 1108007568553853078) (lf 801715503818244104) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105591) (lf 134148203937852) (lf 2105591) (lf 2105591)) (lf 8043564121643404345360))) (node (node (node (lf 2617319431) (lf 8265006121918684200988) (lf 2617319431) (lf 2617319431)) (node (lf 16711622837) (lf 9298276025712291807322) (lf 16711622837) (lf 16711622837)) (node (lf 1990851) (lf 5906071564) (lf 1990851) (lf 1990851)) (lf 3522863)) (node (node (lf 29139004465171) (lf 963875879145439272) (lf 29139004465171) (lf 29139004465171)) (node (lf 127007486189767) (lf 14965997588) (lf 127007486189767) (lf 127007486189767)) (node (lf 1657395039200723052) (lf 107758045659156) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195235)) (node (node (lf 778255) (lf 8264979113515059462196) (lf 778255) (lf 778255)) (node (lf 16175079631) (lf 107758515585092) (lf 16175079631) (lf 16175079631)) (node (lf 136905775554745) (lf 8117477217419641045042) (lf 136905775554745) (lf 136905775554745)) (lf 1116999922052169780)) (node (node (lf 1974417) (lf 9298167921729048674362) (lf 1974417) (lf 1974417)) (node (lf 121510733439131) (lf 801715506368626696) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067521) (lf 990899677409542212) (lf 8658067521) (lf 8658067521)) (lf 9297996761853464100880))) (node (node (node (lf 9740205138888510980100) (lf 8043744272225569259548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 68723570860061) (lf 990866691188293640) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 111056580591628) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 14429642899) (lf 1117005965339246632) (lf 14429642899) (lf 14429642899)) (node (lf 48933166948361) (lf 1004418176765280294) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577880243) (lf 7231925408891845099558) (lf 16577880243) (lf 16577880243)) (lf 3482023)) (node (node (lf 2214830097) (lf 8855364995867386429492) (lf 2214830097) (lf 2214830097)) (node (lf 63228026183699) (lf 108858899685446) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599019) (lf 101160975827000) (lf 16980599019) (lf 16980599019)) (lf 963883583041880142)) (node (node (lf 1089973376620322962) (lf 8855419045659984740416) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8389402717) (lf 882780301003620360) (lf 8389402717) (lf 8389402717)) (node (lf 17248821441) (lf 134148204101720) (lf 17248821441) (lf 17248821441)) (lf 8265069165716397735952))) (node (node (node (lf 9887580933094851559428) (lf 981880382318559272) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 70922862567481) (lf 122608700391436) (lf 70922862567481) (lf 70922862567481)) (node (lf 13282160192310947151912) (lf 107756703268884) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3391821)) (node (node (lf 10537361555) (lf 7084360467899201519662) (lf 10537361555) (lf 10537361555)) (node (lf 129207314768011) (lf 882810542271004722) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104664576181) (lf 909834881834975274) (lf 139104664576181) (lf 139104664576181)) (lf 3506557)) (node (node (lf 417827) (lf 7379562420672666271798) (lf 417827) (lf 417827)) (node (lf 16376283332) (lf 134155384815704) (lf 16376283332) (lf 16376283332)) (node (lf 114852675792889672121417788) (lf 990893080339775544) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 8264843985735028801552)) (node (node (lf 16443187381) (lf 9150548940839411433544) (lf 16443187381) (lf 16443187381)) (node (lf 794719) (lf 7247921164) (lf 794719) (lf 794719)) (lf 3408145) (lf 1008892084880736284))))))
set_option maxRecDepth 524288 in
private def p22555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154c2be86af0e0a194c0f6824984da09221dbc401076d0e36201838c871f100c1c7432b880a0caa1b3c29706cd10561ff841488230ffc208441387fe104a254c27509510a3e139828e9cbb101c72e4e3b881638ea728c2751ca13a4611e8e4a9c4b11a47124e8f82ce38b2703c5cb1c0d22a624588a89c4f13947134dff82e237fa701c26d1c0537ee1498dfa9c1f1024707462d84ea18b26d0c3f31b4106ce13c81b2866f103419b43c788120f1a181c29d06050c0614e8300843709dc10d421d84ee0872127c275049d093613a824c86e30a7c1b842cd85360b321d0c40b07410e7e205839e873b102c1ce421784ee085a10cc27704310b3e14d82ce85970a6c16542c785360b1a164c29b05910c1614e8304860f0a74183439988160e621cdc40b0735107e203841e879f10241e743cb88120f2a1e4c40907910f3620483cc811f0a6c0474e73847639ca339c40b0ce51b2e13b86ca9d1b18041774e8b81b203b20d8c46903613a2601a82a49d0f186c1524e85815639b2326c6f10c993a0e2f481ca9d03040c0944e7f806a39f627a866d854a19b43754e7b815239b273cc60f0dd539de024805505dd023e02a8469059d0236047808d004d0a9614882a49ceb10ec01181949ce709dc29280d9043139c61fa841e9cdf05ac7298e6900ca009a6f3c10b1bcd399606d8e648c33199430c44a98ac6093a20cc3ff0831129e25484a708812ea613b80d9042d2e6635986ef8de21bba5c5ce6f1732047408f8b8a97332ea408c8b989cdf2e845c8811b17a53196185831918c939b61488035018e186c1524e6b853e0a641bf4e69820204a2733c5cf0b153996205852b05820e7a731c17701dd3986177832d059d397e20381770ba2107a128c27504a139760bb841e9cb7121c037842d03461b1c31bc6570c6d396672a8e578092065a72ac46708c616d20e5c17f0395394e0b580ea9ca3158c1284e018b9e3802147c5d3051d393e22d80410902393603186cf0bef1ab42fb4e4b84e605d41474e49810a06ba129c27504a5391e13a856304a53916081812e9c8316e4276857c9b4f12cc258844098e705f403781a498c30bbc19982ce989f0b8416d8da6861331841848c4f061631ca184cc611c820c246284e4385c211241524e41861e31866318c61062a312271fc5a70b3a152a71ec5bb0af938ee06d839c9c730c441868dbe9c6f050c0a680ec9c6b09d426b84db049d22a60be807103491b0631484d906f919b6356866c81e7050c0a680f28c731154318c03b030918a622985108c1f1ab4307461b8cde184632b86108c0311a4454451984e6177c0bc828e835b174c2c740cf82ce171c1ff84a304e2021412286af0d6a1c1436f861b0c721c0c30086dd035a06bc04d809d097e117401f806f0056121c22281a50c6a18c435686ed0bda1b043148015085a063406785190282166c07b854f04a506b62518271010a06b2719c5bb0aa2126c1ec857f1c6312fc37d86fd0db538be2df82849c5b0ffc2e384169c5705f42648247039237d40d04e2981ea181a320c29b081a102c16740f58dea1902078c0f1028a03d2713c0bb06e1082613782089c0f09ac70341b180aa06c40ca4e25841a22a2711c7050c7138861ff84170246387e3588e1d8dfa184a70dc0db01e515762af855d08813866139828e9c2f04e404d4e158ac20fcc2c74e1381f60ee2708c4a3031206ba707c56506da0f2a706c3ff02d2381c20b8e0b8cc21ade35c86b69c1309bc1138e0782d20a22702c0d902ea08e40794e038ab603f41244e01894e16d26ffc40707ee107a2c6c5030b1904ce27280bb03b504c60988143026537f60f680a9019137ee22f8043057117d637b85f48a9b158c2da45498a9a167c2a44df9890a199a6bec16b01dd30ce22a8bed9ada2fb46be46d38dda1b4a5fcc57509ed2fb618c8c328d9714bc07282188d270284035467981560322339c52f01ca0e72338c297098e02ac1b3460d8dae183230ec1410d4a1bf430e4645997207fc64f462d8ad6093a2f5c3970a6117a632086f50dc90aae14c82e7065a0aac21883048b27103425a83368b2316442ce85928bcb1ab433c44858bca19c2190c6710dea1b2202dc6f50c59016606d815a8053121c2428cfe801317ac349400780b20214190845500b6021c015802d00ae00a4003800317de2ffc5f684870346061431785e90ce600045fc805508d2065c11a80d901e1000600480010c4f116c15b4625890217c62f486ca891317ac322442385320aaa190c02b005e00b45fb418b8bd219ca02cc059005600b45f74059810a016c02c802f0056001c001800108ba062c31286270bca17a4364862f0346108c2438489091611fc24085c1097e1b6c2f8867f064137de37a86249beb190c6f9c6ed0c6137c622e84809bdf027c6f6c6b51bd71b7c30040e381be038c01340e181c203740134de981ae03540134da18ac204141e54989810a0272454c055032d1be632987050df10a1e13582868447088c1178221045a22a2111cda11312088c4634da1844a08c444f4d798b46168414d829d066d35a66d08d79063235a26d0c313061a35c26c2c3191b0931066208c43062e3682620c319062a31025f0c2d505c20b745f04de78b4a16741294de58b4a168c026805102b537766f28c6f062e37726f2c319062a31b26f1c1690509) (ReplayFast.packedGroup 6 0x40c0b881289daf3b5c78d8e448c2737ac3094e4582de38bc0b8897312a639144a18f1512ee174420f4f1d8d4a1a1a78dc16f07ee38ba76bc9730f5e0214717816f02e2177c44c847912b60ce44b0841f09460fb41fc896912ee3b7c24d86850db212fa737c5df083d38560818e4682df05bc3d7896f02ce38bc0de81b912a6226448185cb010a385420b87070d5e1ad47118deb013a01740cc895b0dea0cec76b493782d638dc094473f855a015c177416f92de25cc2e38e2f02de09e40da889912a60d4c1ab840d012204c439f83d10e0e087c113893702d603640ad80ff01e6019c737416f82de070278cc59f0b4e163a0b7c90312de25cc3d781671c5e05bc44c8f091d1e393e1e883d31c9d3c5e0b58e809e2b172424d855304b23c0c1e883d91c9d38561ef83d312ee25a42e78e149e1f149c2da4edf85e63a7e25283288acf159c12884df89be16d2749c6610d6e10622b5c56b04a539c61b483cb0b4e0e72727ce4f025d38be3d7881b1c5e39c4261833f12c23a7c0af807d010e026c6f5865f0bfa1a14252832905e625a40de89531d9e25dc2b083eb0b1d39c6717881b1ce20f441f283db12ee25a42e885610b1d39c64b98e2f0f5e206c03e8e93036a254c2e4815f113239c46f5865f0512087c113893702ee3a9e06c80ee9ce3057c7538e711dbd3a4e7178e9312ee17443d7881b00fa057c4818085013617fc70e8f1512a63c3c4a1856307ea163a78ace9312ee38bc0bc8f138ba21c12749c9730f5e206c03e815f0b76126c7888903036a254c1328e931d9d3c4604284a31c853c3e07c8257024d3b3e1328ece9c5f1ebc40d807d02be25bc1f08e2f12e606f44a985cb082e1ad40dc8f0e9c5f0f8403e815f0b8e3a3c36286b10d6a015c70e8deb1c2e38bc4a98f070e0e095c4bb821f128603cc7234e2f82be01f41f08e8f0d6a37ac04d80851c5d3c3e4818deb1e193bae12f8eea9e1b021404d4f0b87c616f420b4f098d6a37ac3578e23010a128c37a819d01393c1e1328edc80b3102c02c4f058b7e3c0e143857f1e031ba432d4eff82d2398277ec3691c753a5e2e38e971d1d3af62e48ebc9df704e47734ef99c4617f277bc55b05e60ee277ac08906553b760b08edc9de715b41e74ef18d6a04e46f5809a9ddf0da41e74eed8a3a034c1c74eeb81f20f8c0b186b11c3a01f40934ee981b20862758c4a11d613b9e1438eb701353a4e75e865b0b323a4a75ecebd1dcb1b8c25f4ec3893616ec1f280fb0aa20bcc2bf8ec307713b8e2bf86198c321c0230ac1270c2a026a770c4fd0b113b7e02e895a9dbb0f8c7304edb81fa0ee276cc14702aa03b276bc4a512c13b5606c821a9da701240ca4ed19d2e105a70bce17024d3b3e2df82869d9b04141e64ecb89420ca2764c46905993b1e07d83dd1d8b15441dc4ec38cae1bfa70fc1631c3d04ae0b5812a9d8316bc1cf4ebf82c6105a75ec1611d7717241434eb98afe166425f4eb78c0619826d0c40b06d2368275ac5cb050d3ace01b81849c3f3a3c70f81269cc3172c7304eb1810e0ca2757c1271c3e105a738c3391ce2026a371c6630dc53ab62f186669d5705c420f4ea99c9201aa753c07d013d3a9620b86b70dc13a8e34285fc9d4306fc23c89729d3f06e44814e9d894a06ba74dc127013e18566f586149d3315441db4e978afe3a5637486b09d271ba42bf4e71810e258272dce5b050939861438e5b8cc21adc20b4e4f820a25a2724c045008e056a6f7c5ed0c3d1b166f78e8e828305043624e43813612fc71cc6050dc538be0da89029c57113c73e4e2182d603b2709c2bd073d38362a886ec9c13021c04e4e018dba12fa6fec0bb09ca0772067c275019d378e14e8e60931305f472d470f85b6393a386c1631c411c2e0f58e2a8e1300b4063470784d63832382c4071ce11bf61898e388df700bc72146f78abe380237ac2711c911bc61358e2e8ddb100470946278526189a36fc5cb1c111ae601a8dfc8d5b14842a1458d8b9a16320e3c17f038d0a261358288834305f40d041a582fa06920d1c17d03451aa60b28988882f0ffc20b42b385260aca15cc2930571082e137820a831b05ec0c641af84e206ba103c26f040d07360bf81cc839305fc0e4466584d6378a142c26b05090a0e1358282850309ac1404365852e0d9215ac29305690ade14982b685770a4c15d4361852e0d821b1c29706c50ed620083b4877310041dc4329880a0ca22f7c6650bdd198e33286628c7f199431f46058cca18120a0c6b90281185e35c86168d171ae434546578d721aa2301c6b90c05005632b80148bf3195c2fc46498cae19222f6c6ad0bd91a8635686a08d2b1ab434a46dd8dbe1b72344c6df0d1118ee36f863a8c971bc432546998de21a6233ec6f10cf91ba637e86fa8d4b1bf4352467f8dfa19fa32ac6fd0ca91afe38286be8d471c1435146858e0a1a12329c7050ca51b5e36b86e88d571b5c355469f8dae1a7a2fdc6ed0bf51a7637b869c8c471bd431145e38dea178a347c6f50d1d166e385859a8e071c3c2cd46c78e0e166a362c70d0b351b0e384859a8d7f1c0c2cd442d8d8610b235ec6bf0859188e35e842c8c431b1c216461f8d8a10b20a0c6210281184e30f81408bdf188c0a040158bde00522f6c5ed0029179e2f380148bc7178c00a412582c60ffc20b86b10dfa184c07c81250df6)) (q (ReplayFast.packedGroup 6 0x2b0a249c49308f92ad605881cc953f102c206845d08b62a7c0478ab48bdf17bc1944ffb8816103422e845b15b6023c59a4ae188161034570808f16b12ba6205840d15d2023c5b24ff983fe3aca7fbc04308be0ada320c04b0c810ba6205840d00960ba41644ff595a203b27f9c43d06e13fc626d81dc9fdf00ec22a8fed85ce108a7f5c40b08123f627f4c0c71fcf39e427b4fe582b2052c0774fe38c36030a7f0c69d0cd13f7e0ac814b01d919562ad86551c053f762e482829fb70e9c1d488e29fb30a7c7134efb80960b22755c5d107f23aaa4a9c3e500fa057c2dd82651df6254a7ebc56d021e094a7eac42105493c0e2df85511e053b2602a8ec89fa717542a5454d8b9e15327e8c0a9099207b40638e299c5207327e7c2dd08923f3629d819b09013f2e2238acc9f9307346fa8f749f8f003415c4fc59efa0d8233cc1f5023219e27e1c561078d3f06277849b08f93efe29b847c9f7b078427a4fbb88b60b6c02082b69f7307d45fc81190dd6183c33c4fb7841a065a7dac5630b153c9622e8f249f67116c16d84809f63189c7be83629f5f08340ed4fad8a1a162a797c52f1e5d3eae218842f065a0b2c7d4c01f06093e9e085824c9f4b02a40634f798b96105a379c16112a5003e00781cc8c93198c3794621839a19243104acb8de6198c1444a898b8a0a22537c3bb060529a67af8fa515223de45658a7b14d2078454480ab006a29dc5378bf89f4b2a5c7d1c27504ee136c0fe81d89f4307e47af4f799ef2113c53d4f798892070c7bc81fd16992fe62638bf89c87126c7214f9f8a7213d27cec2db1f113e6e22b81928007091c0014f9988b611fa7cbc24715e13e5626c84409f27179430f4f91890a199c1524f8f8a7205ba7c6c43d0a213e2e13b82731ed53e2602080629ef309d413b8b4d1ef22bfa7c3c5f700c53e1624386229f0710dc182481f903e3d647b04f8195c63dfe73c870895c7111c0f68ae29efb002433b4f7b8b960f4c3834ae58316179a571c4c915992b5e22d82b2859b012c1664ad588a22b4601c82ed08452b3629b84f4959709d413b8a9d817613940ef47038072108a001c003000a06946fa81cc8c7f18fc3814a6f9cf2031a414c0c71cf213d240fca9d14de2b5c2d682750b4a05240a88ae315aa04a456581191052207c56881ff03f22b942c58acd0aea091c41a482995aa2b8c56b85ad04ea1694139882b048e2b340fe8ae50b1615d4422481f95aa2b5c2d682750b4a207c11387f3048e09645668f7b1009207e56a8ad70b5a09d42d28277103e091c12c8acd10523dee0fe858a9ef3136c0ec494584ae25127bbc2471eeb121c6394f7385be0a927b8c811101e096440e4f6d8a6e05ba7b4c2db08b6010415c4f6789a602c41b24ad79ed23d7c566863915ae3d9c5728a9d1eda00d47b884c90396191c30780c69ee33d7c0f68acc9ed73dac1214f6f899213d27b6c27504ee029405481d715993d9e7b48f6b1ece09dc139816f04862b44114822b11193dae2d285b30a853da60ab814908a6061401b80ec9ecf3d7c5668f61153a07b45728f65806e3d8e22981849ebf09d413b8f5e9ec3055c0a480ec9ebf07640eb84331ebb006c0c24f5b847e03ba7acc27704f23d5e02481909eab128c25f4f5384da154c35f4ee79dce251c12c893c9dcf097413189a489c7172426fc1651dcd089627184de838b145c0e28225040d15fe2a9857e9ea301f40af81269d3f022474f4f4f801210b27a6c0db01d93d2e2e685030a8d3a562de8e949e930fdc2eb8eaa9e8f3adc1444f4581f2154c1244f438a5a08727a0c5bd07aa105a79fc16710353cf60b384189d430f9475046558caa1b1a750c25f1d413cee25084be9e730dd41e74f378a6e14ec6c04f3588ea23ca799c11d023e2ff2798c47511f93cbe07283a09e5b15447684f118a2a14f26eac0ff025136be18486fd1b5e0c646ea40b5817202d40ad4dd19ba231bc1868dba9e170da41cc4ddd9bba36e276dc0d31e213ad60b48eb49c2f156c76d4e0187ca126c2dd81631e16380476847af82be16ec03e87ae8c2f057c30186171c2d3cae03e815f1e163ca66f6809a8c27184c04d4f2786d20e72792c03f03193c8e0b18f0a9e4315442bf4f1f87be0f9443446898d121ad2701c1c51c053c6e072839e9e2b036c1cf4e95882a3a542be491f810e021448f4ed18b7a3b421e4c29f053a0f22788c51d041117be2f7868c9dc73a8c04e4ed78c32049a750c0f90aa63b8c0934e018d6a1664700412587c60492709c0db1c25393e30786349c8b0da4339456784ea159a717c465059925de1ac837e92e704141f6812e92df1a6435949618d4a1ac24adc16b0251254e1438903824e226630b86609037021c04d47af89363c420b7c16f037e25cc0b787af068e256c23c88988f5f25bc0b787af02d206ec4a947af92e625bc2e3816f0f5e254c4b0881b02da393c20b87070d5e388c481816e92d303fc080802692c31ebc4a985c702de0f8420b87070d5e388c481c1b7120622642518ea10336256c0d7833d011225823d7c1bb02df38bc0b787af1287130c6ff47af9c5e05bc0b887af128605944a985df1e36107a4a1c16f128616dc717817112e616ec4bb83f9083d250e4a18ed7120606d4722494382de38bc1fc89771dae240c0da895307da25a42a883d112e6126c78182591286) (q (ReplayFast.packedGroup 6 0x406c20b4fad8b5241547d684a6a043010c8105077a0ee098c1328774a0ef1e0c13087b08c331864093507580de41ce2438dee956b132455a4ee18b5216847704d758b7227a26b6cd7505aa35b2838c25b135d41be12d89a4850b1714142506d907e26ac12f89e8a0d70964416506988c20b3a833c30d19813cb624d8f2ca0cb126c768504fa09e25444d6825b1081418e2e185c513c9265628a85171329418616e82e31791417e13389eea0bb36241708bd0a0b7118416344b7885e12da68ac1e91a2941664f6884104be26b282bcd65193e07b4688505589fe399a81fc25504c2098c41a476d89b640fa3aec75d0eb71d6c82a83a50eb11d763ae876ca0ab0ea43ad503d8b8a17245074c6198c21184177475d8ece0e8c3ae475b8ec60e9c3ad4e7d87520e944e344b7886212da44cc50b1cf904860b08261207a2264090505384c2098c438505184c20954419504fa09e206412b8940a09f098412a8830a09b1234182504b91ea0e8c47349fd93fa28d41d18a0e93fb0ea41d289fc86f70a7c14c837aa07f40fc1bf504987c21c32823c50f0b1541161fd858ca07b058413082849def08d481e4e41887210f425b46c7880a3bdc2ad86c68c3318647204abb82fe2aea821c14d04a11b1e35286c6a083139c1bf4d97a0821102621cd9718863632820c29f05360e6281fc29f09ca110281ec1d31dd140ee1678053043903f62ad80fd076d0dae1b58e3aa06f16f481b503982c61de281bc3df082140d618d8c4c8d131a2476f50339dee40c678e8edea05f11542298dc09d9b0fcc766465588021952816c5c3083140ae012802101251b2e0e786caa053034c1c650278b4216bc2a1465584de1952812c5c311f1408e0a183ca998b32fc16a8cc49cb717d42f34d698b96396a627c5c708312f866278be0985f35a461b8c2b061630ba810c45f0575407e072821aa03b016c0d1501b9bda025a378c16104ca1bc280cc6a50cb5405e07d8ed71e413eb62d485a11f5904962de8124a02b08ac4c35013918a08a445350119bfa0872807c3a513b5403602a8194a01701448054be197c22f72315c62b0bca37ea805c213032d40261898328a00f05a42e58e930cc9401629c8ddea00702d41b84b999732106261ecc3d061630e2621c30d1885375e6e08dd7061a31da800c04b05953ffe26480a903993f3e05b81da95770a5c55d4f9f888e3e7a5fcc1f517f13ee62258fb89e5b0f547964f59846a3a9a092c25d024939667ac8e589edb059c7b64ae188922b82318c1ed0c61153613a854c9e8b11747e74679806219e276fc0891dbd3bde07e8ef69e1b05947864e6182ce3982708c2711c213c960ce8f249d9f097c7a2497382c23b3a0b8c17112e51bee14886fa8ccb172c3324e918ba63a420d1c06f090e068a7b9c44f1ee53ff61dd83069e3714bc78d42098a2e0822195c4170d120caa7fdc05305913fd623082ca809f013c0ad4ae9874a2ba27e3c25504ae205a7b6c0851e523a3a383c5cb0e0d3d3e04384a1065539be0bc8e6e9d0701d41e183069cfb16842d485889c4f17342a14b6187a63a3a594c5090a912bd60b38f4095d3170c7884ae185aa3a2256fc15902963fd256ec68f06c92b6e1c28f6695a707ec0ed4acf847203ba566c4d906e115160ac814b0a8a03b254fc45303fe0612320cf4f06c918c605484c91d062b8a0e8cfdf03a215160ac814b149e03ba174c2eb1f0907460e8843b0816103457484470a8a023c1748f8515c22b6c168853715d218c4205840914da0dfc01a8e271cfa07b456746318816102426384c915be389c567454595d207442178eb30a8a2b4c53681d1085e3acc0fc8acf015213240f08b2915c22b8c37280f5039a091c57a454583c22ba4223821f0a7208047f58adf052e131c27a86e508422bd45618b6083a3168c2d8864115ba01243188acf1fd62a7c56f8ad314da00dc72b8ed3034e295c574854503e614e4263816f03a2074c566844709ea2cd4372829908aa016c013844100da120c0d18af4959b131c0558449006a20a2318c64115ba01240ac85b1038618c410c81968c63190456e8e5714da293c57481ed149e2ba42238630949f07fc7b2463195ba132431880f50dca2b34570442188ae117422d8fc7149e19042108a6c953f190454f442188ba116c7e38a4f0842078422b8eb31eca10cc57481f303da2b4c7b68ace9f8f015c7ef4f6d95ba083610681db00423eda567c40b081a2b3a210c45b08ba10845704e7f83fe18e2318c203041a2c1405481ca8843116c22e863115d239fc7fd842114d939fe22d845d0c622ba47b68fe508ae05640a580ed046a0ba472b8adc953f2b740248fb6884314dc210842705ba39fa318c45b08ba108420584090c622b7c1bb84d9153e3fec1b882dd16ab029473646319f8e2d5422886309f8f07fc7f24b5588423fec16e8e85153d2b3e582808f159d2b7e205840d15be023c5aa4a5788a607f47594a4f8816103452b808f149d3db6273845b08ba168c2d885431eda2b82569c40b081a2c640478ad29f7b12147e34f858816103477d4ac785ae0b545a046c582ce1b12561c17d088a3e12536caa314d92aee05884d30c412a8e55f8ac71ffa2b0c56485371546121c0be8a9f088a3ffc1b98abb052e131c31186e51f7a18e27fecac71ffa0de47ffc31915613ff65638ac38636) (ReplayFast.packedGroup 6 0x105c4b083b884fb158c0d642698b7641f20f1c2331c0d072e0c4808509461bd477c809c839302c40e541ab8b5e266c10d41a98ce618020a0c969025102be01d8455084502b64858aff100e292440f827504d209dc1398905162a081453d8a6116462d1c578897903c63ddc13e827f035606a43198489038e072405780ad09a213340a0490592162bfc55680a9120a07840ff8b4d0992242c57f8a61168e2bc47e48a7a920b2ab44858aff04ea05240a88a61164604a453d81e90232203a403c905100e3e8457f480796462ab413a814902a209e4530880714f52416482890b15fe29867cb8b22921729a45a38a611645241658a827504ee09e413989051216089c43b4a6184ea09dc54e8fa316722d347dc8aac900f04a408c880685233e145a2829105c22d7453042919f0a2d1453680350842112414882a50cce15145c28b0d15ee2b0c5c150db82fa01bc2f150a582f642927c2c45515bd2dd60f0863896bb0b4416a8f8516b92c3626484c7161a3fac5ba44fb898e0d9a0b6c50509f61102097c16d025d136626c8e3a821b043486d50e380e60c12870c0db1c413b5e76b857c850b15f478082848adb435c22082f907990946087856d04a1437e1208e4a8e031c043318286a1bb09040e050db8212009a86cc23f01e1151e11f8546879f053c1e74ef3821e3bca86bc5650ad2110286aca31037e1f8a869c49b1691431e86390caa1a31014200840307fe28b415e8a189f3f07cc7cf50cf8baa3d1a866c5d71e8d1a8635083aa9fc30a947f083aaa197131c200840306c142fe00490bea193100c1ff83ad217e431e347869aa18b3df485f50c38d3e19da56bc40508062b5a860c69f075942fe200840301560d8a85ec145073542ee2918e3a989f010415a41cb89a6072a030c02b00c125be627896f071d42e62eb8e5c819702240654d6982d235a285bc037009201aa85ac2770a4a16d2859c0552165315e62682d518ad42ce23482caa16314ac1cf50af844a076226bc4e109ba16d21d0c5270b6a13841d044d589ae13542da464982ca171432482889d3b022474e50ad894a062437a508f8b9605a4847451f8a42147c2204f3d82ca3cf2855c0d902ee08ec077501184763b527a3c5230a853cf67a3809c9dcb171c79e4acb8b8608bc5658ae89d27036c0774e118a460e7a1b7c36f079d2b3623285b48f6b3b9c3da47e98bae107a3f0c475112d1f761c08acd06f91eee0b282868f6b274412a89b88197129474f80cb035d18fe2028271094a18fc0d7479f9e8e026a3bec4a11d75031625080c48c9f012c035415d891e0c0209fc561027e1fa40ae85030b3a169c2a3415d8ac205743e2813f04821fa231dc50307f6164209fc56102ba1f140de856102ba1f1409f87e6838b039478d867318c2404209fc5c10ac21e7c25185630f7609b42a78e910f520a3c11c87930f6a062428b81c50c9e193431d86c3027e3842147c175051d18f61fd83f98a1e16420aec15d04f607020aec5610f3e05743f485a70507140c713415d8ac2158c3dd826d0a9e171431e815d07a21c1c3f2833f07f21f743be8e9304ae0a0a31ec56104661e4a0aec5c50ac2158c3dd826d0a9e05743e8834506761f943ee83ff1c0e12943f0415d8b8a15842b187bb04da16742a7863d0fca0cfc3ee8e930512057420f4e93894a10143f0c6610cb21a2c35f8ef50a2a145c15687e11e361ed231ec5c502d2381c1d48e9281971a2c31e40c58b923b94141400581960014062432982720ca2854c0ab0152349a853c2590fe5422e14d90a6934f20e44d3825f13b141b63fa88c904be22b2437c25910dd418e845906ca03f171c2de89ec97f3112c5fc4fb980623ee26bac5c31ae93dce2e090628e0b05dc3824ef5894a3bd2017c02f1ee53bde2948ef69d9b1584766500d8a5e407a630c469201917be20285ee8c4305fc310497fa11a3182450c8a1215208ac119897e919b3f6c46650a9931a089c4e74ff586663fd2853c46108810e4e1c983709fa3091c7e850479c4638424cdc049214519b622780350cda13e2458c0fb01f222c24c2c5a90b42411a4bdc985044e08cc4cd4825904a095c4bd4ea58b8e3a9425f48a19176235411488a08dc71b8c849509da13a2312830c8bb0e0e234282ed06120b93aee3718eba930b279c1158984a123230c452822911e92e5616a8b948dc71b8c84850a5808637ba851c4630329428626384c91779427e26384f6a13b22d412b8800a12b095c84a509ba02623e2825c8c30ffe095c45948cd91aa23441d288cc9fb73f6c8254f359e6a23d284cc0351c55425e13686c6a12b03e437950938b920a22103c517040d42462e484bea11f3a4c7034e0b82d2172c20c8e0b1d69423614d829905dd422e845825904ca20ba845c9bf04ae21aa844c0bb06fd421e33f86b09f9f3f3c12c826510653f3e43882571385365e1298fcf049d0dae1b58d96a10b0f7c20b4b998b860e945cc8ae8a1071ddc3e64eaf829a055403b8de89b5f123419783008b130fbc2c446fd82ce3aba184c3091b5e1bf418d83171b613abe03e83e11d5d42063e682670f4d0636021818c9dd73bac4bc507984c641e23bbc7770ef2097c3dc507f87d239ba83ec49b0afd41ee12d825d108935d62e28d749e2318ec327477784b209943bb46498c923c4283cc25d135941563748578a037)))) (q (q (ReplayFast.packedGroup 6 0x14dc00981b70372349c647814106ae0eec1b8811910a2106c7a340e580f20c642408bb7062634942498d23008234a4171802b01ca3e1c31a40e5863201e41898d25007a33cc6948481176e124c69180410526061c171802b00ea01cc0568b0302b60184243817d004a007c036844512d213ec3208fbb1196064421c867b03160bec0728371002a0d7c35e448180f20c641898d25007a01d40568b0300320284754435d865a3fea030c45d08b6337c2498d22807b01e418c803d19be01845db819d007e00ac679845d088a2bf45808d2905c60d742f3847f090212f425d853b0a6a018c2f9805b1bee3dd47928edb0c9a1b0c39585571585179e03c831900c22edc69482e3007a337c0ce803f005639321aec079063201845db8d29007a337c1898d2506ba0aec19684ef869e06fc1a6435d86360c6403c8d2b1a5201845db83131a4a00f466f82bb065a0fa418142bb863201e4171819d0056348c7b4867b0bf23e22030c07906320c6c69583131a4a0284030830307d20d3a030c31900f20c4c692831b1a5600f466f8cf300de11740bd8327065a348c021835d05260eec7fe843d191e00c415d869b00c219ec00a80a506e20dd41c18d291a5e0b5c29b83ae85770a4c24285e3057602941c1837086bb01e418c803d19be0c4c692832d1a46010c1938cf300de05ec1498c8f006242a42f3818b00c3189c16b8d28807b01e418c83131a4a124c6918187063634ac27780ad160600f421b8e551d060c1420d84c3064e0cc41ab8095014602840ad8de5176e0b6c0208fbb06ba19ec31a85f909f601840c8819f0426344a01ec07906320c4c69284931a46061c01e863506ba2edc2f6c0a1216d0d762f2845b0526111418d831900f234ac1898d25005601047dd8f69064e032c1818cf3077605f403789891a4e0d742f6403d830e0c6403c84fb032a064c769803d00422edc4b48cf300f20c641898d250926348c7dd818b00560b6c22d8293088a0c6c695817d00de121c2f386bd098a25e44cd835f1e360dc21afcd271e5e0d741af89fa9337131414e83bb05f2349c22084c708a634ba4bcc3030776349c797835d13e125a6189831900f2032c4b444fb80f20c6427d4969834633ca320c31900f2007c0ca84fb99e6069c0d144ef891e0f041834493865a42ca215d0c10ced0db6039833106050aae1e0815c80f30aac03c831b088a32641bc8373193a325c64a82d700270e1422d82930a6e131c1b68013001a0ae433b848503161b5c36486bd092613ba155c07906260aac1738c908557324c64882a99f560cb4211801700323e0c165407986360c4c154801900f20aac0188445015e0b9c5248a7b1a650aae155842313360dcc6988fab1a750aae155837312d10aae1738d3080f30aa400c803105560dcc03c844b015e115421589791a8910ae22d82d108960a4c03680ab098e0db41768bbf19ea01040be907286db131c22d844b070a14dc1b286910d1e17c43728fc080f30aac1b98379055235446a58079178a0bb400f80190d250aae154801906360aac6aa845106ee108c27d8d4d0856351a155c31b0556115427d42ab80ae139c18d82a9003211543208d4c85530c6c1b684310556015c154837306ee35546a6803b0c8314dc0c285911a3a04c408c857521b221c2154c0af0c820c6c6a38d4506f2352c225836d08620aa44bcc537030a078468c81190aea001473c84f88c830aac1b6848300620c6c14b80ab0c8225e40208d4d088a116c1bc8d5119ea131c0be806f1bdd25e63208fef1a651906155836d086210dc189831b12f210ac211801700f22924165832d1a7e0de46a1407981560a5c018804105b201e2215c0ab052e00c416882e71492010403cc3850c8210ac21382b90cf618442fc8015018601e402f4a499a6a0de469c497980622a72320c0ab006201041c2836512f21a5a155c31b06da10c427d837306f2120c1898ad1177a2eec5e28bbf052e02ac01d844b098e0aac5d78bb902fa0e1422d864089f72b445e0436d8636115427d8ad106da2f041b98bbc86db0c4c27d845500620db41b98d451a760c14193832d1a62010416c803b14923eea1b6c31b062613ec22a8d3f1a8e0c1c182836d064e0cb46a68a611a692ab6307800494c3010416c8031053200ec2208457056e292633d86110bf2061402f81e100fa001227dc45506260c6c05584fb1a7e0c1c1828ad107660c9c1968bc11a6a3534485c04105b2292227dc0ab08aa0c4c1bc80af05a213ec56882e7178a2efc5dd8bb9098e0c1422d8385064e242c1b244fb815e0b441bc80ab06262ab40208a61098e2bc469e8307060a116c1d98327056e3df427d4af181560e141b28f7d1ed12ab605782e706f200c469c8d33153b111453dc53716ea027a530c0411a8635441838305070a0b641d983271f6129261c28fb0933734fc7d58d349217242c34849798c2217e4061807d00bd25a61738d3492c301ec2f1490b83160aca482c525202120a675b8098900f099c2768582824f03e412f81268deb0f7480b45d98bb2437a1dbc16307ae38b44b083b68de73dc481f907b10551b362058f0e8d3b08940ef46338b76390a268c3811ffa0dfa09ac4470d3e1a7436686e70902109c7cf409f898e02ac4144099813204d404f44cd8b7e03ec1ee86f289130f4c179827e8773021c7718f4e84ff) (q (ReplayFast.packedGroup 6 0x99437944818de640fc4a2447f8a0e152222bc7f7024a22ba166c4650a460b320ccc29b05823e540cc44298a4a3d2a1dbd059076e20c413289c0876f095c43743af88623e321c9c5af0b42152a1afc26713610d3e2e98fb4869b10a40e642ff87760ff215cc3fd07760dfa109c4c9039904563c682290f11029e08a80a70191003e123800f034906a62e6858b0b4e389a0ccc5230739039607d83b680f3058c1eb841680c308ac499404382ce40b201ece870009000601e82d1063201e41898d2500862edc1758d291a46116c0728d27070a018400082b90566003419383010766066434b8362833300f416880790632010c5db82eb1a46116c69480e51a4e0e1400082b305fe18dc4b4400180f20c6417f8cdf033200040568b03062634940d4807302b6010c5db8e490cf618dc10942ff8332000418c8079015a2c0c1898d25035201cc0ad803d00862edc1758d231a520394693838505a20d320d4c061033201e418c803d00862edc1758d231a520394693838508b6000416880ad16060c4c6928305064e0cc4159815b090a1b2417f81a919bd0bfe01e82d100f20c640218bb705d6348c22d8d2901ca349c1c283131a4a01841828327056619ec31b8199000202b4581833102b63924109c4fb01b20642030c079063200f41688043176e34a41758d2301ca349c1c2845b086e33cc10983b300c2337c76981a7034618d42f28695057200341b1406186260c6403c8d2504260bfc17c803d05a2010c5db8d2905d6348c18d8d2b01420fa4030421386260c6403c8d25086e02b40008043176e2c0c0cc803d05d6348c69480e51a4e0e14168836d02b6084c66f834d9bf60c840d4421381b2395a0d4c31900f2010c5db803d05d6348c22d8d29088a0b447e680e71a25066603c8319007a0b440218bb71a5211141758d2301ca349c0098d2f070a116c18d8d2b062634941e180751d060c0c21b843119e60c9c159867b090a18dc36481a3034e3b4c66f8fcd1ff2344a072c31900f200f40218bb705d6348c22d8d2900020b440568b03063634ac1898d2507760db405a83751a5e14dc07280751d060c0c21e832706e20e0c15986770d3e0eba072c07906320c4c692831b1a562c0c056800107760db405a83751a5e33cc01e8043176e0bac691845b0526056c06d80e706e2323c68984c515861b947cf4043800200f418c8079015a2c0c18d8d2b0626349402b80431a4e0eec1b680b505de0cb4181830100ea10f41c9815a808701e402b803d05de01e418c829706b200ac01e82d1062634941968cf301ca05f40378cdf033a00fc0cc80430bc506662f9806281cb06a404740a39f8a3da2021d0a9191d000618c80790002010c66f805500920bbc01e4043863201e4051831b1a56107401e82d1062634940218d2305d60cb45db83530056111425c80e48087061c000801f063201e4051831b1a5610740a3803d05a20c4c692845f1a52111402184850d923f34689828b00c20cbc19d813583660702030c35306060c1482684b909860eec24181991a4d010e6fd8ff7070a0c9c5378d26800301e418c803d00c22edc1758d230002337c021845b088a34a41688135064e0adc24286c91f9a084a09ac0790632000466f803d00c22edc1758d231a52028c18d8d2b083a0b440568b03062634941a98cf30972130426184870332349c1dd84d706060094647837506e203a469783831a2614dc0cd8135075d066622d8445015a2c0c00983851a5e37ec26a8675090a1b4c364849f1f3211f42b8819b0a66344c0ff8628800301e418c80a3007a02b4581831b1a560c4c69280010332065419d84c3086e39541e08300800301e418c8061176e00f41758d2308b6111469480a3063634ac20e82d109f618d4317860f0bca17c4000832706a612e423e853b042703a4689400188b60adc00082b3001a0e146938c8f06ea34bc07480c703e6344a0ccc34d0321018603c831906263494051831b1a5610740308353065a348c020832f064e00ac0a3803d05a2084c7fb867b0bf20d3c05182d10332344c14581c083330664031434f830e06ca109c07906320c4c69280a3063634ac20e806106a60cb46918041064e00f41688cdf042606440cb84fb08ae18d42f282b6842701e418c80a3063634ac20e806106a6337c109834d828a06540e0846705160862109c07906320c4c692832d1a460c9c27d86350bca3eea030c02b00ae00f4168831900f202b4581831b1a560c4c69284b909820cec261844500c2348c0728cdf011e3a3429786730b6a0eec0ae40e588ba00fc0ce8e4d08fd018603c873f007b0c6403c831b1a560c4c6928445007a0064679817d090e018469480e5083a084c691829305ae028c1a78357064e12e41a68bb71f7619d4242818b0da61b2435e849f08fe11f4274819f1a5e2a7c689434d81ca028c01e82bb803e00640354213883a0cb4051834e81cb01e418c83131a4a00f40398075003e02b4581831b1a56056c0728d23065a3fd41ae82cb072e10dc18083c10b6a106c261834c81cb01e418c80e519be12045db8d29063634ac15682130a6e34bc1ba8d27070a0aea109c19d0056111438740e580f20c646948481176e0b8c1898d25007a01d403980ad1606056c012801f0032111414e831b1a56124c69180e5033e344c54f900b042634bc68b84390322) (ReplayFast.packedGroup 6 0x15f62e18299053e0dfc3b4855109ce15f437f86b700f1144e03e8299053630ec61c834505a61d62252cdab070a36921dac07d1ed90dee1bd808b0bb21cea1c3c2f304e23b7c25280890d0e17bc35283870769124e1798e0c887708e413d837b1cea2ea2134c5510b7e15f20e4c1530b69008e14f8299004636d414e8dad086a00740c281e1039207f46c48d2909a615fc68041c98532008c6de80230532362414f8db5092636ec7dc8cbe80470a742898d95053a144c13485931ba6293c6bb829f1b9a124c0198023086a10ec00e818503c207f46648d3d01560464064860701ea07241018205032e33ba2c9c29b053a144c6e184930066113c2c982d50549164e289829f053a3734249866f0c2219e4664457f8162091c0e68df51151144e1868493886a00740c2829905360a7c2498c5718ce11240f08e8517f9124e14c8c4c89030b546c84411892612021e4cdd1079210446d644fb88920a921e4c30b079110461898c4c87930c6462f426985320a6c5f08269211a0d0c3968299033e2fb40ff8e6a868710d400e818484d30a6414e8bdd17c60c2c5f4418d843e03c2097c45f0319049e2d3858a811709a43a8812f0e32058c27d85e706f61ce41f084130d5e1a14208874f1dbe1d2c04583c906861d4c2cd84fa8117049c3ab83c9053609a43a884fb0bce04bc38c816307c2104c357868506f61ce4208874f1dbe1d2c045829d066e16a46bc85030b151046093857f0ead04be1bd873904e20a6c1e485930e960d0c3a984a304d21d442e3829d024e1d5c766874f07a613ec2f384110d5e0ffc0458337025e1d142ad86bf0a261d542d490448b27049c3ab83c90b261d14097c3fb025d164e1bd8739053a049c3ab8ecd0e9e09a43a883d3206504be081812e89f70f243a4833d024e1d5c27d874f0aff0fbc31a44fb84d21d2c3a881270eae0dec39c83d305e63b7c81986870d0a1d1435286af09f6385438c44fb8dda165403c43c986f60704093875706f61ce438880850cea0f44134875102ce0f243a5833b0e92179c20986b51bd60fec38c807d01350f2638882690ea2059c33a83d1024e1d5c2e7837b0e720f243a78edf20661a143a286af0ac6105c2c585c30a061d521e4c1270be509a633a812707ea1d5a0a7c1670135049e0a7857f0ea2049c38c83d107aa0f220a7c269024e1c641bd87390cea0fc43a7849b0ea6053c38883430e961a2434a414f84d2049c38c867509361d4c1f8874f0afe1d442de837b0e72059c20b86af0d0a3b7c3a584fb029e051c09442698b261d4c13486958afe1d441ef85bd206e105c2f381670e920d2438842698afe1d441ef85bd04d20a6414f86b10dd241042bc462782ce17e679484168b2715fc3a8867507a20dec39c84a30b7a09a425f86db0dd215e42738e6a8aff049c38c83f70ce909a614e829f0aa6164a093c2690bf2049c31383430ea5049e3a881630b7a0f941bd8739053a0a7c3a584170d5e1ac43428e1d0dd23b7c74f874f1de61d1409383130afd17e6134875102c616f41f281130ae20a6414e829f0e220c2420b83fd0d623bcc70e85f90e89189e134875102c616f41f281130ae20dec39c829905360a7414f87af093638b438886b1067a1ba43a4857f0e8a3bcc1fe8dc905aa36fa134c37b0e720a7414f826904be1d1477986270e960cfc3a987af06821c42313c74f07ca0dec39c82f320623832134c2690ea60cfc3a58299053a0d2c388807d0612189c17983e90e9d09a61bd87390f5e1c4413483410e9509a61bd87390f5e1c4424d83e505320a7414f8ec30e9e3bcc3a282690dfe1a2c77a83470e920b5416b8dba86f706dc1bd467585320a7418446739bd61ad420b4215842a065a320c1671d490dee0da837a8c6b0a7414f8fc28c5f3b2c78e86ec8c4f0a6414d829d18aa31241a2874905a6317a2fcc07d024d144e14d85128be70fbc3ab437b83720dea1e4c3c90e9d179e14f83a907461d5485d874c8b3711d43aa450785360a7c1c9c0db07350dee39485070e961c441c9837b0b361d4c3ab85bb05320a7424d8bdf17ca3cec18686e10c0602622cdc3930e220a6414d859a8aff097c2bf437b8a0e0a7414f837b0e9e15841e383eb06a50dee1c9871105320a6c1bd859b80ba0bbc3a445578ba21c121bdc7530a0e1d2c043837a87271d4c38885070e96021c02b83930eae155c3a7837b86f61d44755871902be0bcc04e8ea31d950dee0b3809d1bd61ad474783d108ee1d54281837a8aaf0a7414f8ecd0ac21c641e383d107d61d4429ac07d0d890e4e3a985070e961284202829b053a0a7c2dd85350e9e3bcc3a2826d0aa6155c1c9859b0eaa144e28985151e2a1d322abc5bb0aad14d63a985070e9616ec25085510a6a0e4c2abc6dd093612fa29ac75308ee1d521c9c5bb00ae141c3a584a1080a0a7c29a90bb07261d3411d874104de14742cd4507896a141a1c9c5bb053e42ec3a6840300ae0a7425085570ea2101c1c98e3f0a96126c85a85131e761d0436c86dd04de3d4c2cd85938e8a1544779874e8aaf021c0b3809d1bd61ad47478af51e460f443a783c90e3114d614e829f0b3a16842eb85cd0a0e1d443ab874b02ce021c04e8deb0d6a3a3c57a83d1078e1d3a283c29b053a024419b44fb85360a742558336879304141e444e98122164a25ec23b1d4d12ee24d8ea48927))) (q (ReplayFast.packedGroup 6 0x2c420acc0690542112401f8537213213141bf8069007e102c2048b5506e1054e0a98a8305d23f7a0a9cfdf05d2074403482dd089200cc15286690be23d1458c866b0dae2a8c7ef803f0b4616c4527854316ca14dc571816f03f22c120a5ca6d00d2112421082d3007e2b847368fbd0ccd032e0c480ca80d33e14034401385ae111c00940699682054c2a28b510a6e05640a580ef0a8a00fc2d185b100d2150c0b740698a8a0dfc1ac875f1562087c034840716a21d8401f815902963d6c11e89cf0a8e13d42258b4a8a8f02a401f875b0dca1bac07a860f039a001412b8d68880f00fc2d184070b62282c2a3895680d315145a884470a6e1d8401f84f50dce17c43b684b91fbe101c206806906a51dc622f862289a7134c0e64769889e1dc237dc4c7158516ae7ec837e82a70b4416e8768807f21bc3ad8291126600fc1ba8feb162100fe499886f007e1514588403f8b56054c129893303c2251431c8a6d006225944548b7715f6299c5a88297015605f4037803f1d5a1bea4b2cfe503c2293c31c8b5106322e224a2c5ab02a6094c4998a9b1153078422988a8926729b40fa8a7914da07d40f08639164e0c6459648a99eba3fc2437c86f126607ac0f48ac911522aa2499c86f155607b45898b311153293c7ef476f85ae1dba437c21f1fc9065e73b81968f77114c01b850903091df655686ea8ee307b473d476f870a1d947be8f668edb10847df4769958e102c2068b41166a0b8c77d8a528ecf0f543fe403d806a00f23b2c3851bf51d8e1d483a514011d7623a847910051d5e3ab88528dab184436a403f807e01040e8475b881a10243ad83010eb91d8626384c90ebf2cf47f58b028ebb1d7454a831116d51d7618d830f150d1d6e2188adf0eb62d2c18d8a7e8eb70c5418b8a948eb30f7c383461d81f61004043861d09251d5e83588368eab1474814475387be35a21ccc4c9089615d424384f70dca016c07a800e86433da40cf832081bf0e6406f839a8ea304cc779474f87be0f644b2474d8b7e42523a5c3df1dfd1d262dd849b1ea91d1e02b80f08e8b126c371474382ce02142e3868d0d0a181435786d90136105c18d8f54876b0f841da474182ee03b239fc71d01d9013e029804e8e7b171c75f461780fa185a2bdc5bb09da08bc2bd8f011fb91cee0b580f30251149e07d816304fd0e661cc8f1b0a4e076a15bcf93056d0a761ec84a105391ce62dd849b1e4118ae2a883d50d7e1abc20a44bb87d2107c0a28f2688c30f7c25d412f8c5604ba0b6c4611599007600e816c8adb00742b64737803a435a086c01d0219050600e81408a3f007428f472d803a3aba395c01d1f591ca600e8da6894f0074253455d803a1572070c01d01c11c7600e8de881c700740714027803a009a220c01d08811c6e1ec84a1093616ec2a8829d0dfe15e238cc25d1c05138627083bd06e1188605484c90c411c4e2918fd2839305440e4468788661c4a2c4c5bf0d0d124e1ec8492882309ec208436f8ac21622084c10906dd1c562e5901e85530b9c154408d803a0232389c4390ed91c4612a907a8e0b34b4376c0011835087606c821c8dbb1984140412b820a0fc409546d387a204c2364c47702dd1b1e06d8e108d87140c2a446a581f21bf234ac16521251a260b2877c8d0f09643dd46798b3e3972317c2f30c5d19d628a826c8c6b0f8477f45f38bbe37fa2f7c4b1036516562e28f3c8b07036c0ba824101dd16062c185950b0106ae25681aa8bcf00d40558fe3054900e601c806a8b370ff43ee4593a1422f142698be68afb117c852451384be2552283c16302c2057c3e344cd82c60f8403e901a894b0b5416d8bc8887f113c152443b84a6077a20ac5bd08290e361c681371d3110d62b18e668697375c6328db30626314a136c26d0b820d2a1bdce5b00c50d2e25086c686430c847d94343843e2ba2194c16915950a7e37e807d03de1c3214ec68b0cae0bcc1948ec4850b2b7437241fd849a093c0a1859d1c31008e82a86b0803b008c00e86748397411c2fe410384ca1332045c23b0851007600e840f0a0e072c1d2875b02061c6c04587690686143c735408b8ae20a1412f826704ca1d1c39e808b02ea08f470c8e6b01de16740fe9042820700740e583a50a66141c20783d107f60fc408187690aa21d820e5c507003a103c1a1829d0eba1cdc73581fd03fe03c4034871503960a7c38e834982d604a4157c14d01dd072e0b3805701160dec0de843b0ede072c3a1429f803a0a741a18e6b0a1e1dc41e88298853b166c1a1429984ca3bfa00ec01d0a0e0a643b1401d87ee0fd41f482990a0e007438d87690ec2022c132834b0e26144c4a98764803b05dc21a801d0bbe386411e818485370abc77a429985320a6c14f843f06920a7418984a5189510fe14d829f087e164c1868c69070a3162252c385188d0a7614c829b053a0a7c252434986320c2c1a4443f85320a6c14f8db7070a36a21a4c29b053a0a7c62a838518b90a163b187690b720f4414e829f02c60a14779874701f2154c37e871306923b4424d8764850b1d8c1e8828486971da41a587651d860d043af42858afa1d82081c7690ec616f421f84350ece1d740b581291cd6053471b810309ce144407780690e8e087c11e87130116059c12c82848b371424735459385360a7414f8dcf070a37122bfc23d0a31) (q (ReplayFast.packedGroup 6 0x6ca5f2c56b088127c64f882ee97c7046401e466f8cd613e629b866e89e713e421284f2811f023c1774bdd8a4a3f4a5e2c0b704a52f0605981dc9387096c13389c2972f2c4c1db8b9708ee2d725ddc37f07760e025dbd09305123dcc520493f927e09644b84b5d96ba26bc12f89ee97472e8c4e88267106d15be2a084090add2ebe4e7847713992e9646b88bb04b222ba5d1c26304c2214a4d5c9ab04ba27a2489c987118a062448947b59dce1ed44ae4b9796260edc23b8fce972b1ca40d94b8993ae24544f09033135d2dc621b8e570bdd15be2b7896496bb3f3c4214145829a0512591c38116e20dfa537c5af14dd02ce0598b2285830b042ae4b558a4a150a536ca6d16a926c65ae8d6c933b26744d88313063232f25c2c45b09922b0a5c1c48d06012dfe446908f11292dde1bf838109a20eec7f94223816e02cc11181d896eb05bc3f0888f08ee25623f0c47b0fc12dc61df837096d7382471c8f3a95bf3acc229854892ef174c56f448d891a25da1d0cec107412d9653a831916392d7616b82dd1acd2d661f0885294db11ec53689ea96ab29b44624b518b323c125a6c32d1f0640025a5c5d70a8515a68268305060615a44b24ad398da0464668452d8a5a3b4a4d2c265134929ee0a4812890db36e416a8dc68ebb1d74436847b100129b623c8475118d1ce61c0837f07d20dc2343c477106505160a281288a4f0f5c293439983d60e622f5c4650bd5055e0ab8a6c89af00d426b456587b21ce221ec43d0d0d12be2e08a7a879f12bc1e744db89b62b4a2a6c0d90a9904262b2810882b7061c0ad41998332384214fc3e1053d201e2dc8806838b14bc0e240038992000c7e84b479b1234046de8dbb073234a25a2cfd71fb12cd61bf838107e20dc2598cb31166a098c132881696830c748438416967b417c4214b3986020c0c21b801f03292cd64a78267107d2cc643589e904c225c2596c3fd077e0dfa593c5c313dd2c8e05b814a8ebf1d7c0c24b198fee235c13288ba962b210c115882096272c54589482f905e2c644a7825b13552c667e38261127d20be41f8fc7105d2c56836826504ae22e2589c805214e1fd249dc26304c221aa388d07102dd144e289893a86bf1c441af4b1192aa124c4a649b984ae26e2586cb0d172e0c2c5cd4b0d86320c345f24b0b86fa02d43ee44e189c20e02582c813128e09944ae4b03877a0dfa57fc3df07c2211257ec5bd0046105a366c6cd02a52bee2e7858e95ef01d41814af5845a08cc0b74af18a060a0c2d38e6695bf15840a948998b52163a253c899094d056e40f815a894f3b842534add80a603b2566cbc9033a339a565c8d711a20f8c3fb40e1829a01dc070463f87a60f843fe45e987be17a22d1c10d0b450226044863e944b073c5124ac991d60f6c3ff45e987ca1ffa1d0c3a121621102295c5e91edd0b0629582c0844709d40a5404f8446013a563c8030fe208a43fa405380a6036c1674abf816a0dfa558c71d01dd15f6149857c955b22ec70588d0955722ec84788d095532a1c54dca9b18792a8e47b8e0b11912a5654a8da2953b2a5454d8c1918721da44ce4a9b8626361254acd8d196e1da468f4a8799d606745ea40619ac630a418c8d58809f013c0b7823300c128e645588c9045223f2270c4e106fd288e51c8a23137a40cc49345298a520862541c5291dd129fe0aa814701dd29ee2e185b9148529e6204840b06fd29be2d384910a5129b6059861a94cf0dbc1834629881218a2530c069004a024a026c04d0321294e0998db6940328041708b94949322ec80388d0944b08d47744a01988e0b6c5c940df8266037a366c6cd0a561102266c139099927ee16e82d7188d0b06160846a93e30cec04743218a720c824e0cf37200926c68338cca933b2fdc5ff830b17f5266e0b682ca9313262417082d5174926265d182db197514a62968529088125e625984b1003a409a4bbc48f02a525a61bc854892cb14fc2a08152872f014c1cb4933926614e429d8d9e928b0b7416b8d8290df3f9c06444a5894a21bc6c149339aca14dc6af421588ce085211bc2370a9124a62e6858a9153231c1d288be90df0b845e5476d866e0d4a3b0c0e901ce052a3afc01b0c351d6e07d85511dad1bde39b83c68d3b430c1d5466f8d3e0eaa30dc22503b518460de82428ba324a44ce80cb144916d62b081108b630f8c1ea884a8217042c083c107004d0e5e1cb8e2e8b4701d4183456784ee03640a543cf85f215a41e783368a9b08d472945478ba20fac20f44e5a02608cc80a405182ee3a4a026c051009a052a05dc0bb09ca3eba2a2c4471be103767a180dd06e1135e35c861b087d1356175839e809f088c444816f0452223201fc03f009d05b601f816c884300fc857440d807e1a721d0c03f0741102e01f84d6881300fc26a4407807e3aa2174c03f0a99089601f8224816b00fc05a4291807e159a0e8c03f0ded056e01f8e5482b300fc72c4153807e16d20a5c03f02b501a601f84d7200500fe0a5803f05a201a4150840d08163f7c77d8ac716b100fe7f2814b157e052c01f815902a62dc20acc069054225da01fc15900d200fc3ad829106ea3a145b8415980d23f7c2278a4f16fd054e034875b05220dd47f58b7f0ed22c2a0a5c15302960e1403482d314da2b8433786110a8a01a45368035007e05645bb8feb1f4a) (ReplayFast.packedGroup 6 0x234c24d88d6870f05841c348cb9196234c46787f68e131c244a249f19cfe02840784945919a0e9c23b8870874f282451883a7148121c623c8a0a8e1327f423b84790e0e273a25cc9e513ce11dc461448b91e6126c47b4089811224921e2c79709361e6a06ec3dd07c623aa05cc36d15ee0162049c06920560dc2014c3c50b9e0dbc21a81bd06fe0cec01481b90982251453c8af1048607141b88025004202e4049856701d20bbc06e8465059d0f160de8029091600a40de89450986130453c81b906fe0cec1e290cf166a05ac0128021012602d21e2c38107e2251453c837f04860f140b582eb00ca3c6c5308b348917251426084c307020dfc1a282d107fa0ae41de815309722d54099848a8dab363c68b81ed195d12e61218211091709441af8a9d06950f160b590e11db2062455f8439166903761778fd913e2037481d42ff878a0c0a0a0c58b18962f92014c37f070206040c183450676130c0a0848b0052315417f448b9cca0da461e83fc805306e419d84c3098208d458a8181028208fc0de8345070207e40c181e10972087c16883c90696267454e88710ae2162c62c84e105d602945c9896b09161c2422280290daa127a5c9c4491cd921c61e88b2d049a21c20a0c93702d60502438c8711625122e6818d2d1b6233046e080038916000a438c8710eed25ae5ef8bdb06262e4a06fcf1b01bd186e1ef896a83af075c30d4c7998f607b466e4c5f83d607d463c44b5896a0d4a602cb91033a301241dc843107e0e9441d474f8e9e317a50bc3ff0806101450b44cd899a1bf2522c0650e7d267e2cf899e92d70f4c4f1474f8e9e0f4c4b549a799d6253a2f4c5e919ea20124c1c3750179041e1268fa7020d24466b488a890e3418c5ae83a502ce170c20b86af0d76388c3318e07134e2444856898290c73c7c43883e114891d4e1f08aff074a1d4c4314d0187be0f9440b4b4182ce2d0267ac3e111ed33ce2eb854a9117222c44d825911190dae2d9836a969b0bac5a64ac9881e2b224bbc27312ed327e1e883088c2b057c30a462b880218aa15bc293056d1d7e7af875e8eb70f743ad461d82be18722bdc2630af518860f6862092f725ec84849c1843e2702614c0870c252f1647783d711e9076610c811f023a2fca096c1db178a076207fc12d01fe04141b84219993e358408d8c2881c3038410c40b783b6076405b8e46828301940a04cef9482423c4f5402780ce019401345b38b3e16ca675c1670f4d2b7656e88b904b620123bec1190ef914d61f0853499cf059c81c41e583ca415a415c93302dd19d6415883d107220ec33a88408f7f08cc11587b28f0738dc7234777a1061ddc3df82570f052cf659e816e99bf01f44224cbd8c2e198265dc15f00fa03ec30a476d8eda0d5a65cc7ff10060e943fd476d85ce1db2127c24f0f95251613b8f6a890325142408d88993b006c7d784391f6d326648b8e9f13b1075e13a81d68ea31d440ec445791ae115c4684c918b323a924e1cc911b3e33540f48d509067270c438825d1065325e0b18418992b23f447a83e31005324e03e87ec992332440fa81ed1a35324664b81eb1969322e00c818498db200c03e879881bb10e47ec80dc927b24f44a38257102526e63aa88be934b09543f9430787a60f84425424b87f604c2107cfd71f4e0c1a0e4c20f0422092c0e4814a8eaf1d5c4dc8c6d13492b761338adc98db091412f875698d327345088265109d2cf68298b3c8de7284c1338850876319ac34f83b08a27090c0bb8e8a811f0ce4047435f8a261bcc208835e968b38dc12645138822144c3794add84ba1fca257c23b0c01062656e82ee81132904510899910d212bc0c48088959312bc2de85c7148d20b612a882c946b2d146fe49bd8c7e2b224cfc5a108d5265639680ec843b08741214869932a267c28e8a348843128c250887c882b3a0c20a41098212075a19ac9bd13ce095c434424b8296092c5e042c18b520b02059c1d70842076405983351c81319e5f381c098cb3cc447d49b9937227424dfc5b5038124fe49f89ab9356098c12a89be927f24fc4a74c5f8e9e25c258ace77032128960ed80d501d925f603e80988c671284319490d82321d723dec90d117206244be47819b12339c6c18d170ede361a2d9c5a70b5e16cc36642238446076a2dacbe70c0213a2127c7bd04ae1e020e7c1cf144a169c12741938326056c2b18187103e064c0c8804d02b6007c01085b4958f222c3f78257111907ce0f98ac6904f1fd403e878c83e72c541198227104d079e4b988bc83cb07940f981e71919079665c81e51a412f962ae858a85933bb445f429185222f92163c2c7059210dc7d44c5d80fa425220ac3310295008e2de802308292e8e83b90810ef12c165d18b0498b3143c7338c4b187903860aa80e0988f311c62c8317063235fa62ccc37062a30d262ace6706de0572620cc411872363418d8d8a989b07ac0fa8c8a9897169c235476787c61d9a624c1b918c113f627e850b0881311e6b88d6f063630aa61ec55d1ccd15f626380ab0af908c611888bb111e08bc46a4bfb91ea230c117889496bb3f3c5ae4bf78e72390403448cf91ae3b0c46744d9a1662fda1d0c0db0d9a0e842d784d921152f661718bd88bbb05d42ee8e18822b04543cc423195ea273c118894697ef40341638ffb08ca086a5f3c4b50122))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa03dc3a302d601343c381671226104c3598699004601ec0b786af0d46025c4488515071a244204bc2d1074605ac026878702ce244c20986b30d32008c03d840f1d26087c2678243037a2dd203dc4bd11121d542c188908047044c26580050c1e1bac303804d0f0e0e8c0b3891305a20d640558911004605bc85d889106b6092c44d836709ce13d41bf84430e0624da011c3a3009a1e1c48984cb122202ac08980050c0e1a3c0b384130d661bbc0b585c300460d94263849c80470e8c02687871226132c48887210e3e008c068813b0156044c002860f0dd6181c0b384130d6a37ac09e82a30bc601ec1708096827b0e2c06685150b86104c35986ef0cfa0b942398057027a427c1a18e528047092c08984cb000a181c347827f0ce2008a13fc89b009a1e1c1d181671226104c35986990a2a0e3c15884cb02260014306866b0c0e1ac433f87210e3e0d6c570802309d6188c17a8497063904f620986b30d321abc351838d06b6154409b813d04fe18ac17a84590c45132e1d185d1112a244c668851b06f2132a28dc3a30a7a146a2e8cf490fc114f61d182d1009a331415d8b4d0ba1146e65f82e1174d133e11c8b7e899701341d1840f05a20d5c412821f037a2dfa24ec4cb06b614f4448821f1d25008e08980050c0e02ac1d1804d0f0e244c0b3816b11360d9c26780231d2a126c44b81bd1d02222a1b3c5bd0d1e1c8438f836506ce154401184970936127444b8623037a146c446826b08b218aa489c3d3122304ac44947e185a237fc2ed8b7487470b441d1816f0fc22dd21d1c91111363d2444a83a3112205ac2c1c5831d26223410f875892233aac2e688950746140c7a388908fc30ea44a18894842309040b781bd0fc1075e2cf821103ad243610f8746823b047400248dd85da00e2469c0370d25232e16f803c9163355c0008c2691331154568487185c20b8c6de486f90de099c132888c90df1fbc13187f490c700d40198c00905320a434a483b989a3454656482d865a0bba248c55f0921049e2cf81268447054453d4089811213a20e4c1c904450836219842f041920966538cd50a923e3a37dc0370c9d147e14b86fa805306fc014447f99e611fc28f481d89de250c1a847819c621602179c2f31d611d9e26480a910dd1d162dd849b1e751b8e25087448d171b8c33086030d16402404d47538ea6171c812475391e6170447a473f890e069239cc76518611c3e287836e8ceb19d46ee45a18b422262384cc1f0732304233ac675206a36ea06ec7090ffe23dc471836901b91c2638483e307ae23a41b488f08e131fec40283690ecd02666f680988ceb0c5c18a8c6e89770fa41b484bb083e169c811465583da3ffa035c01b004201aa2e8cbfd19920c3465f45b794f21ce2091c15f00fa048a164c2c9113d15f623c8a468a5b14b47998ad28a5b32d461f811b1b351386728825107f913765c7800117850e461c8846509ba14c2252c5a10b52162a245c0d501dd085e10b852d1dd106ce5828e51127a06cc130882c89072c344b54457978a200a21cc20511390e5e3ae87f710a211dc427435d80ea0c12026c0a100990a0e2f38d7a809b24dc026426d889211142238dc08323064466041b3a0de20da0c8c1f51b810606680826c809b028407880a1009905ce12d865481af0f0c57b40899d9206cc5f3905a809b022402682ef037605cc076804d067a3d3406b82cf085e10e421b808901aa06440ff818106fe1cb40dbcbbb06e1064607680d901aa38dc7a684830486061412684e100320d7c18280c59536310a026c1bb050605cc07680d51db23d847a6821f011206fc0db804d047e07fc1c0848b07a20312026c17301da38dc7b080d9036e01340df80890506035476c8f4d0906090c12684e106be12940c890b906820fa4245837511961e045438319180906462528457150e301418c8acc818b0644062870920c10a0e0b980ed1e9a02241cb8ffb06ba3b241a081bb01da036471b89950302120c121824d05060d7c82e8aa908ad0646500857d094903160628191155628042bec90d1311115e22b888e89170e040df834107d2106c24544e18a06138449444b985f6166a245cbf706fd120e07680d9087a2892044c0a101110e1e29d870e811303c40508937011109b640e83e112e10316062908f028106465248f35200e29b20a0ca6d175d0316062887119dd031623d84771411022631c823f01423b640b980ed01ae38dc2b381b7032206ec0668f4d043e27c40df8455007607e439f824d0e5a01b405782f1067a0aa41a380c501120fe44c283ef07a205042db826d09061c1c5c4867502c6105c359864d08ee0e1a241ca23097211dc4128a2101962492136c26d09061c1c5c48477201d120e5118477144224940658998811306fc5cb81bf180a2a1c136831b01122b24383883b02c6105c35986af0c9a1a1464c8e01070f21a4489820b130d0226044849b0ba1022604489bb0aa6290a136cbd1033a33a2062c0c507f20fbc1e883730602120c1c3909d20961c1c1364387891632e448888b111c6230c44088dd070e23aa245cd9d187e36645e88cb51b3e33a46c88445005615f2062cb1311a632e406288630ea60f9447b40c59222230c47988dd09160312469c8d31b3909b644f88ad171222f446088bf0a3a09b2469c48b1546401c24d88c4919f) (q (ReplayFast.packedGroup 6 0xc08b811d063212046c4411d80be000c0fc81ff1b3a363416f8a9480bf083c001800103c2017c2408d9c80bf083c001800103c2120422584550076108c08b80010992083c001802d015205fc173805f1b220a4c020907519f5045e1078003000207842408c3e80bf116c6c84003823a017c0018117015e2f2418c8b9080bf017c08ec003176607fc0018beb041e00045ea81e100da2e6a08bc0010006083c0ff81e1022e2fac5ea84c91766091c32a80f50dca3f2c5f441178002000c10781ff03c2017c5eb844b022e2f4c2b98b91171600c43b3411780be000c08b8bd106e62f3c00081ff17ae132410781e1176218c47e582030dca1a3c28f8adb08ba2f2c3008bac822f07fc001805f17ae0004168820f0ed22f2202fc0010006083c0f0805f0aea112c1cc8b8d014f00c408c876680bf07fc001820f000207845ce830b176900060fc81ff1162000c10781e1023a00045e1844708fa34b46a7845911950006000811d03f207fc4588003041e0b8401d845508460dcc173805f177a164c5df8bb901562fe41c2828480bf0b8422a803b08460b44173811d06e607e40ff88b1000215d410781e1005a0e6c6a28b09160e34c429b804109e61b9437584850c1e17dc7b48fbb014e001402f8389022e0464614439b83f207fc458839b041d0b860fc800309ba0b840fc86ec85c30b840fc81ff1162083c0f080010aea19b429b8496823b0474000c1f91a3e000460c411d83f207fc458820f03c2127408e84951aa512760fc8d4f092f000461044958002308a08ec5770a6e13cc73c811c88fb0dcc223802d1a9211f46a7449195c636ea038c24700e21cfa240c0a91f0111f629b809e88e711dc46b44599a3e0464612421398ca235a064c1611511000e44c80030192084c61c81f9183200dc22c820e842703240018037041e07e410984731b1a116622c876888e707e400180c90426083c054803103f207fc0f08319168e031c30786eb15c5084e0008d1e8193000c01b820f03f20784064857504260e6400081e11836308405084730a6e19b2239c2d105a6193c60e42138aea084c607847d1811084e2ba844b006204643b380008193000c01b820f03f2032467b8d0d1a06304c08c84d705a20b4c349804b1a0d0326001820f03f207840648c51184a00d47e840c9806e04640368d2d1a9e113c050803d05a20b4c3278d3680db046401880a90992091c71480c88007000c0fc820f03fe078445880a9042601b46878c77048e00c408c80c90c0e016c07a834d18e501b60368d0506323052036c0a9048e0c2c6298c71006a031c22686070c1a016c335873f054a01b41698b4d18b50c2e054803102323ddc72780c8800707fc001834a842731146c783191b45000e10781f903c20314239830b015211f42ba8481048e000c1098c630c8e046430786b88903304c1868d0a88fb113c01a839c86170c2c6a0830d18490c2e18c830b0e1111ce2398c1b1a5a0c4c692447388e6340c67f8313181d11ce1cc80031b611166050829585a2193c240420f852a07e40ff81e108b232dc64d8c87048e04cc223820f06e633346698ab50a6e14aa107ccb71936321c1238bff0266335c2c881310aee047c1888835041e332a232c7f30d0e20c222cc29503fe04cc0fc81e119a6326c66084c90a6e0b74715803317fd0a5620f83190529107e20f829583fe04cc14a81f917e20e645f7441f88ca107c14a81ff02660e6463f441f82fe107c22c81ff02660a542ba844b03c20e6415480af05a213dc37386d70be2321464082930a6e116c23e8495085911960fc8000883f07fc09981f90992107a22cc1ff02660a5422c839908ca0c4c5f7446583fe04cc14a84590732320a22cc1f9083f00045f8400f80b603d4264800e852b2fd40ff813303f23234264817f0896078463e8413195e1164243841f18f61174232862319620a541548cb288cb0a4c3b844598dca3dbc29b8cb4883f016c0d181a718c232c4149845b1585104e18c8bf48747128c0d741d184ee14bc0e8407f8aba163a005c02b0182182c30485fb0bea017c005807e873b02a42648fe8800707d4001439b815607d47bf8bf88113024404441d78b5e075a17fc0a111b901d603a82fe871f05a40268ce6871b381c5db438b8b9e3152107c62d041d0e1e1f487e886cf04e437e436580ae1cea1adc17707d2107a1a1c0f90c29086643788c91136098440241d983b2086461a811919510b2e1ce839b08ca0b2a13fc27f0b8617144e5427f9416172c4e7413399b609fc0998cc285eb383c2b6427f84fe0bd45d5427f99b6300413f8746863b067c1c3427f888a087c22a803b0c7209fc0f086451912091c2438fed198e116c55d8ccf06e60c6c66c42f599b6300417a83191986115438142f59802336c1768319198504ce18c8c00821304cc3a88ef302110b960208ae51ed10ac615883e507be2132158cb5914190a8e2588490838301340e0427f8c7239fc0fc88b0844b013486e421182d639a40e4c16b12b637540138e36827b05ac07780f100ce39a438e40ff87a60f6447b40d19876311460c8b851819025e11281c880f7042c72340238046174444a4023809a1e1c0b583a305a2103c0b3891308261acc34c802300f6226c1fd8dd9103a0d5c25585cf012e3a4c10f821116fd025e1fd816b11221d5444482770816) (ReplayFast.packedGroup 6 0x1a440c590bd0806052c07180371ed2294203ac06f06362d0c1f4806f00d20a4c59b831b16861074202840108060fdc1fa8075145e285442f849b067e0d0415b407587260cb405c406980de01a418d8b4280d30a4c59b8015004201a4277832d04ee2cfa034c293166e0eec6d7836d0042106c20e8b3f00d201d4196827783ba2cca03ac07504ee0e540a542b780fa1f9a149c31300dd091620284032041080e1898319166d077620183ff05ae107a020c40508060ffc16c804108560ad2037c06f169201560578015802a01545a4806f80662dec0ef802080ab008420182e705da2d7c53184470642004458f401585a2008420183ff002a0b9c176806f02fa14dc1d5869b090a2b5c18d805482fb05f433b840307fe14dc56b83ab218e2d4a0bec40307fe13e2037c44b08062d5c52e832100222c6a02ac37316b5005618c802105a2100c1ff801514a20bac599841f167d0056015802108960b44202840300aa2ccc1498ad708b60c84020867b162e18dc0008b2515e63ddc0be848700de3dd458082b7002a091426280a503b9015601082d105ca101459f853700aa15241898b37065a237a02ac53705ca100c1ff805515b2151435086ce80ab389423480550c022c040ca8203034e2bcc243870b16490b96015844b033a067c56c8b1700022c94579817d090e01bc1728b331c4a31843008b01034e080c38542e588060a4c56b845b05ca179430f80a5098a13247d78b00883f14dc34e8ad6877b0ef40a941df88060ffc0ef441594b20c4452f4413889e10fc7158669084e1892206cdf915ad077e16e866f087d00860108b86809313bc155841b04190086010804916da0aa4209412f80960bac469404980922d3c1868a9880933fbc010cb6300420b5c5be402180922b9c010819b16420044209402195ae0124573845f088a1034010817b0cf618dc0c58293080604bc1018b2f15322be47bb84871eea22c435e8245098a077a206c40d082a2992024c40d14ca012420ac2ff08272d3c18c8a98881b10142018041056a19dc34f83ff075a2df2205c21f0691007e00b801f148910260b2879e880f08fc09e43a187ee04c21cecbe105ba0b5c5ec439b81b6135470d439982be1d6a0c4c33905d606221c4c4e721990e162dd8ea080ff3c64235807e849303e4124405f80be1d8204bc05f012d0d3602f85b68173017c05c409380be024a059c05f01650b8602f841485bf017c1d042c780be15ba142c05f178109e602f848c84ef017c5c1427580be15a2139c05f1615088e02f86cc841f017c314420d80be266a102c05f12c901a602f8068807f017c01f416d80be05b20ffc05f081907e602f840a839b017c20441c780be101a02cc05f00b102d602f80b482a7017c0a9414b80be052a05bc0b7095106960b284a1010e1a2c34a41a18f5e254c43c419183d207ac0994141828229b445d415189fe143422041499bfe0d4a094c0d91af904762ed835a81bf0cb416340d188860302065c001041a0612063c001040103060008eb2815b030465780af015a0bb45d040ad996e030465780ad0e8d03062098cb6815b107c31c407187b618ba036c4ad0969017e03680af00bd01b602f82ed1ec1017e7b0805f015a05240a88fa3149e04a45b2807100da0c645958b0f048e207c13a8277033610e2038c81f04ea09dc53b8a7314e229d4102824703362272036c81f04ee2bbc5758aa115da081408c819b0fe1017e02f8a690b4a16b42c5881f04ea09dc13c8a7714e62a4454b8a710aea091c3de405f815a16942d6858b103e09d41398319165601b458e819b00bd01b60008f8a80bf088c589403b81be28d2008c0010c71003e0078f17000200446968dfd00760dfa008c05f1b1a340c123800f022633040548c5100de00c4060860700b603d41a681a4801f33046818d8d0002003c02f80111a5a091c407811918a10046007805f1982000401d8dc104da004201dc0010075017e6608d8d000207a40c88d2d00772a7c00d8ff0801f00040078dc1205e3d9454f8e35003600ec11d87830a2100ee26d8b44801f09146608d8d0002111c0fa800f1a5a0046008803b0a6e36ea01dc16f013e08ec5294011998200c4628400f8caa03d437284908017000431c8028800715d422584c9048e121c32a800f0c861b443728df3093e13c439f846d00221882000c1e1041e0004005803b0896000c016805f0aea0e7201dc00b00be083c001800103c21204637806d1a19002e08e80d100be083c001802d000207fc0f0800b05a202bc01d400b841e000c08e80d100be00b400081ff03c2002c01dc0a918a60464060860700b63ddc682400b88aa00ec21182e7041e00040548003005a078406386090bea181c07a848500b6017c0ff800b182a316c123848700e23eec7ce81a10196071a005c0a9005a031c303817f02320c2c0058d09052601044b0411d81a2083c001802d000202a40ff81e1205e370401d8423018e181c1738dcb0526010468790db18ed034602f820f000600b400080a903fe07840688ddf05be39b406384250c0e03d40e682471a1d0346150800303fe21c4107800103c2113473d405f83fe017c6d180d1022f363c18c8c4481a33fbc0ff805f1b46083c001802d000202a40bf81f903c2364c1498041018e181c2f18d93052633f403780d080bf017c0f0820f0002))) (q (ReplayFast.packedGroup 6 0xb6e10f81bd118e1c1c1e982d9825623ba16bc5bd21090b5647c88fd118e200c132816107ca126c5a88ebc85a706d444242cb8ca61ba47678e3d058700040e184e704010ade1768ad105fe13bc15d843108a2299c02542b58e52428a159c49b07090abe4fd8c56819f033c7474297905a0c22149c2f50fb909162df870104d1071e17183c88143028444c82bb038e2d3406241c781ce03a405082bb00d6226401b8a4f0182234c00081c7086210cc02284d106fe2c8c3638f1b073e090c12281bd06a109de56a854881c329bc07042458b5e0e4419b40698a32177402a404b809601a2111c223009a03c405c81c6844700dc078420d8de605ba085c06500ce042a0e9c1d3018d080e1c78507107d07c637f856483bf07c40f7813283bb02647ab41a38e8e2f1c6198ad117d9008619c8020832b05dc7a6418b81b639c207fc5cd06dd01d607f807511e1062614685e0822b04543df87990f96089c3db417d995606240c58ca106e602bc653837905ce05f4099418b99560c645f9418999562fcc18d8ca882fb32940098ca282e3172c2de8b2682db16142c3815282b7388c856411f8b323aea06fc07d0811035e05c843b040102e60a182ae813305d406c8ace812b0264021407587be23aa037c509047e1522034c045066d01264c180c680832b1c02087f504b622b2020c261134900fe0ad8194805737b477240098012184a00ac0090d7d00360ba8f4c801300ac01f806f001201d455e4009802a00fc03780b9005600cc202840108060b4c004836306c200342128f9105690026015803f00de0b4c05c8033080a100c3488009031619ac7ea82b2802b00fc037801500820dd40158075157100fe03480410092107420d802b05420cb406b82ab007e05b40c4820c80df00ac05c831916bd01a605c802b061a0c645b44055809a0d5a024c095009200ac05c83ff061a0c6403e8055037e01a419d806f0fa5015605c809500fa00ac18c804908060ffc026806900aa1f8a04ac04907fe0254051c04d0efd025605c802b07fe012418c840510b2100c4308095014601561ab82d1057a2b1402a8b5e814702e40158319061a01241ff840510b20cec037884c80d310141ff885900fa1f7a024c131009201a41f8802b017210041ff8a03061a0c64037cb69065a2d7c1698b7a80d30fc486883ff0802100c516801506ea0e4a024c40508020ffc50c83f1008300ac05c8319062e2e02015c0b900560104034804905a2005422883790e060ddc03786791c7501be16882e305ae295406f841480d3005422882d106f21c0c52e8b7906220b6c5b382a916ad012600a804106f202e420183ff009204c4430807d009a1f8a024c041002a114401582d10846005c1bc870306ee02e402485a70b6601bc870806880df0f2c1e3814d05f20b2a034c40107fe219403e804d0fc90126020801506ee38ea020cb4900822d0c18d80b880832d2401580b90406010452882d100922ccc16b8b3e80930cb4025804880830b8c59f402b80562d2405c802b008201bc051811f02e20cec034840107fe0fc41fd8a3b093628da0b8c11f017200ac020806f01460ffc202840114322d2418d83f11685047e05c802b008201bc051840508020ce41a28eab169205c450d849b143d028e557811f06720d1420284010146215c42d8b490636126c5a183eb10b9047e202840107fe047c50c8b3f06d2432459d411f8676005420083ff014621944338b490636080c24d8b43065e0be41e0886b0b0e114c11140a382322c92037c0410172100c1ff806f0146218450b833d00fa1f8a051c40508060d1c19c885500fa1f6a037c04100561014200840300de028c19c83ed1429028e200840307fe28b450b83f3067628cc8698a3080df00ac3698b42808300ac05c806f00822d0a037c06f0172028c202840107d2212c4f9834100fa1f42051c06f01720ffc426807d009a1f4a037c40107fe01a41fb83f1140501a60158b430172010618d8b48805700541bc8131002a114405c8ad100d20b9c08f837906ee00ac5268a5514b6431456b402b805601045ab90c916a5010603780410cee42fc5b7402b80560054228840108060ffc55e8ab315822ae403780a3034619dc21284c5154a1a7c355831d07560f9c55385330ae207ec288411f802a0de405c801506ee047a034c01506f20ddc034811f82fa2b0408f80ac8347101420080b112162acc1548311156d05f608d8b7921922dca034c01506f21144202840108060ffc423884d1092212c03482c305521bda05cca6b02fa2a34335869f017229f420183ff05ba0eb20bec0b914fa00d454680e385ba13ea05cc01506ee11445458a8d15a2292c17190c880eb0b5402ac40d15c10086155841b02a5005600a8a9300aa008403a8a8b06e62a34547830f150a0aa40ee8a8080eb0154057801500aa008417382ed151a292c1ac82e302f901be2028403189d015600a802114fa29ac01a81df15190056037831900aa0052034cf0b0b3e12ea00ac293004201bc22580150802100c1ff8b3700d22cec14b84c721961a5c34880090c6e062c03a84ef065a2ccc1228ad901721dac5168af31e5e121c0d1842d034e3e6a05cc293166e01d400a802100de01a4277832d06620c6c5a183c305f60fbc18d8b4308060ffc1f880b91466218424d807d21a902e65998b3b2196) (q (ReplayFast.packedGroup 6 0x35405e40bb83f602ea061c11701ae23cc06188fb025a01343cb81b5110604ce0428f2a822f04b406188fb022e2312096c80108160b6446280c311f6035c3ac88f2822f035c78388f28187030c068c5030351030e026879701ae23cc0b387530496030c74888c501a20f4477f8417213a1aec0e786632136381a068c3f90187092c40080d70ea6225c06180d1022e01343cb88f302ce01d403e814c822f096c13e88b481a3030c026824b1002035c3a980eb0f2e23cc0b383d107de23b403e841701f61acc35a829f0dfa41243778deb03ea2ba447281c912f9030e125880101ae23cc462826101a2030c1e88d688187231406b88f30496200413080d10cca198435b80eb0b223c64273832911ca3bf406188ec81af01d41d08557100223ec06b812d022e23b2096c04d0f2e01f4462810311f5045e02680d7118a1e5c08b8fd71169045e03e874c81af035c2bf889681af01343cb81b5110602142ef8e5d0aae41fc1e888fb11da099c65d40d1843e08bc11080eb0852229a061c16107ae3de2059c2fd06a502a64e7826510a1024e78b87b5047e0d2202dc2171ead00c663883191b7900160da81dd0bb205d40da81bb01a202a4008828d0472045c06880c108660044000800501260c6463840059a0a314c002860700b63ddc1a580b3116100160998031023200140618191014a076c458409381a20b7443180e30cce121418c8c07062a31d4049812f18b5024e219842f1bf63fdc3b28383064e31ac29884b7077a024a054c1751c32167c76a80d70b3a00dc0c28433025a22c431c826d00d20b442ec813301fe02a40b78e6d03dd035e0ba848b1c32167c76a859d01ae01a410082ed087907be6de853b1ae5034606880370d2601142f68cf103de0304008805f086240bc63b83171bc23a0c1a541ef854e15246c0819b01d5034615980d105a211246c081331b4631dc0f78be281a304cc00080d1063a22c46d182d118ee04642f382eb0076376a18ec0d102660b440548e6d0322368a159c2ed1b81032e00080cb002e3272134c3e50c2d0796339897c83bf0f6413441c980ae00320a6c4171de21bf2090c2670391047e0cf819d041503fe0ef81e4817f057c03e82b280eb02fc12580bf074202fc0958074817f013405f811f100a0f6407f87fc823f02fc1f283db11e203fe05f85e907a203fc4028e6f0ee61fd40b290b902ee047407588010936047c7ac81f30dc61fe419c84750fed047e3fa87ef10de047c2bd40ff817e17a41e883e50f36048444d8e6f119242e408e80eb11f608bc07f4121817e17a483f80bf07ca1e6c2f483d1119242e40bb811d01d63d6447d8a3901ff0694470833908ea235a05fc55701fe0c74461814d07a226f4026879500fa1584398872f0b1a03ac2e2832115f60fe42c88f1911e622545fd84e71dfa138c41488e30272020404180070c9204847ed80bf06f50c861e888c304c20fe444a431d8aae0f444de83118ac206b20a6c0ff0aae1ffa07fc3d1081e18fc1f080ff029a0da465c859106ee19d20a6c5910ac20f2c0a1814d01de087c07f80eb009a1dcc0b384e717321fec78c8e3a861f25cc80c8ec683cf23840f387f8839316f41b38f2a828b380c37c856482030e84187894f028a05ac7ad89e71186256c08081c908f6272a187c3a102d63a0409883fb1356256c71b8101039202841a4430d8afa284a17ac3e50de2099448142d5a0f20b520c5c5ab018d0416082818a83db06440f680ac85b3084416c42e788ee25d216cc1bd0742015216ac95104b22502169c16902ce1f2a153cf371382068a0e8ce6503a20dac27e82a7005107e6290854a83bf077c41d40ff8a0603fa049c1f901250a6e13d838c842f036410b428793fa0e9a011c04d111a1e1c4478023113605942df82190fde0a1c14cc3e5197902ce0598fd706da36bc04b40eb853623f407588f505320e840de880311f215fc0b782670b7603ac47a83a1100601343cc815f0532177c1ad88ef093631b437a42cb96a23aea14cc0eb11ea155c14c429b81d6155c47a4299853203ac47a83a105a90a6614c880301d60e8447a429981d623d41a288c70532237c0df8799022631b407588f50bb623540dc88851e1a17f4342829b1dbe239c25d88ee853303ac19f88f481d70b6420780eb192a23f440182d3116e0a6417388f9059606ec3cc42cb8aa6097c0928e8f02de1abc16586b085cf06f414cc8c705b2103c0758c9511fa0a6440142d385b2103c0758c9511fa200c1698299118d0b4e169888505b2103c0758c950e6a1ccc0dd8799019e06f447c42d381d60b640da81b905a903ae16c8803081e0b9c3a982f5009a1e6416988c71c8e3f5c0a1814d11de115c03c87070d6a087c6f5897d00ae03aa169c04d0f320b9c16988f885f73a8c79f42f5916e0b9c47c82f5118e06ec3cc82d385b2200c1da82d285eb0b6440180f904ae0bd4026879885eb103c173875305b21bf440142e785b2200c0df8799037a231c2e582e7116e095c35242e7837a231c2e581bf0f320b6440184350ac6143c57d816f07de098447782e581f61bf216dc29101e7042c07942d9849623f416d88f905b206ec0da8799110a059c251846085c70f7c83242db837e1e640b3824b11fa0b5c35a8deb037a231c16d81b9110a0d9435442d9918e0b64205870685b30f841e982d91005) (ReplayFast.packedGroup 6 0xd2403785ed0096295c5d4824d1132295c0008037009a1bec2f6850f018e0dd404a82b71361025604a8757034634446ae8ce10ede356a063c0c7012a1d5c03040c7809a0a544d882af16ba418c0f983a90235012e000822302ee02e444c84c10986031c01b8693008e013403586fb0306012c78d90b103fd012e01b8693009a01ac15d8b77009613ba064c04d0df618e40e740a98a92013414a821908f62cf2045cbd51722022c18d8bd2811702a45e48b9117a20c4c5e682a906f20dcc04540a997220c645ea408b979e2f2c0098bd6803b013400e808b067e06f43e089c5037a03bc1d0883700fa206c2fe86a30aae06f41d0883713a2124c18e408b8116087c0de81c48117007404581bd0152092c4e840a9811606f400e8349046a251c11d89cf009a1f0407789cb09da2e644e38349046a05ac7408104811706f400e89cb106e02a46f586b5011609fc064408b803a3c8c04589d08193273c64b80791cfa39144e440a9803a20dc02689cb0f8201f4198814e803b06ec0a9821f009a08ec054833f003a1dec3e787d70192198432b85570fb2124c08e87d0803b02a42ab81bb015209ec0a98235160a087c0b282810cc2013419f823b0c0606342e2801d03be13b40b285db1cba04741e8824504d2212a0efc269102502a60a98235047606ec10f80a9009a1f4c4268a0b12ae0324130866103be09a450641df82a608ec0548a0b043e06ec42680c90cc208d44ab826103be280c02687d307b6185a0efc3ef0ac22bea0ddc3a10152054c0dd824b141906ee1d0823b1416087c02687d302ca2a2432d86e9046a255c13184ed03be04ac5014153869209ec1448533012a171411880a9009a3b547748287030e070c0b28a890cb2388c329822d109a054c4fa8e9d0375054e0b284ab00fa102409c82f5141a173c17481531366153c12b8248845b0cfc1164289846202a47e98288846302a40268525050e08c4144c2c514150a1e16287d284630d2413d8525012a02a40b2822d15120cfc330884d0c0608be3a3897c845b0b1427740a9845a1c1c1e880a9046204c425385cf045d08c6116870707a23c64054422f82a61584183422d84f6087c0e2cbdd012902a6054840b038902a6116804d0b960074783840f04f602540548707211e0e942d88e45109108b60e2821f009a172c00e8f07081e102c5ee827b045e089c41141c5809a172c3ac801d803a1f620ddc1b91231063642881ab13ed04160dc81c4803b041446b818d043e08b400e90d912b906360b282890cc2180c0c68a0d03761c1c503812b0561063619f83a113f206ac429410584f602540c68105140e250c0ddcf7b141904160c68a1304f602541d08a0d211e1c1c3b183d1020906360b2827b012a0a24330860310a601f478681b9123903be0b383170742272a06fc055046203bc4e683a1109e037c502813387ba04ca077c18d01be28147a4884f21720f441fa8a11026627340dd80ef00fa1f52099c16102060c3c13283131e05037e09983e9217241fc1d080df139904ce14389cd0266284413bc3ef062104ce14389cd04ee2824095884f036a04cc48d428784f60a1c149812b18d10a4e1f785610b1a04ac06f42879412382c1498a11050e18d442742879b4218ec14342938e96282213bc04d0fa9037e06f884e845f234445d8acb16323bfa0fcc1b9042d06fe117822b04662602054c9cf0152282a08dccc5023621b200ec277003a0b142ea81f90a921c4c0df84ef017201ac2828292803b0b142778fd30a920b341ba83490baa07e42a482fd079e007217ec6c307f90b161a2817704450ade0df809505fa04520e7c04f1361045e08b83fc81bf09ec06f8a090c6a0f8413082570e0e25644da81cf1141037e061804d0faa40f45078233056e04e406f42b7809a1f5403e816105ea08c62ab8a10835701f440d418da0fe05e40c68f131421063650285df031a37fc427418d941e06ec3ea818d0afe25620c6c5b904ce13b403e839881df146407d855107ca06ec3ea815f0afe09044ac8a0f04ce186204ac329114208c410f80950d960d0429781bf0642036478a8e931cc6136419682c501e205ac13f82ff066e327c62e4095837e0ca41908231067a063402b80ef04660cbc46888cd012a01f43fb816b1d0218f45d240ef8462228406c821f031a06ac19e8329141603bc0b580a91426173c28783f907de0adc0c54341915e08cc4db433d9142036410f8e62866f1fdc11988508653228406c821f1cc606fc3e089cb02ce09fc4e783291cfa106435a8deb114208c445d8337106e153402b809d066302141984337833e25f2194c8a1043e0ca2198c1b9121d0cbe4668aac865340346248f1a86431e3c11987d6815302a476e8850863b04744e4431782be059441b431587820ff217ec1f300fa0aba163c04d06a500e6008803901e2007c17f4039809a03bc078804700710ade0268557056d0ace008896884f314fc2a08daf04f20b1a153cc9115f90a7e18083030862322a123c49b13dd02c612380b0852311d423c80ea816302c4269403183460a9c29c803084fb300c672831919c509ce36a8191116207d464741ff852207fa117c993044e275a0fdc04d06a107be1f490b883bb185c36e41c992ee09ca0d4c3e10c4d05362de83df0bf104b603e82f4822f2c0c59682b91ddd035e11381a4817b)))) (q (q (ReplayFast.packedGroup 6 0x4400c81bd00160314527814f003a0d1422984c109860c2406889371c6e08ec1af875f09c1002e0de802900220064062800b008a053c00e400b801600a200ec029003a03440498b04805303c40dc8349058a06f4051804506760bb402b8019185e0f241848c9f0a76019c032802901d6066c062803100f60cd4127891f013a17f46f58e230d6a105c2cb85cb035e2452018c3fd1fae2d72014c5490d8638fc02383fc803300a400c833b004900a6014823f0022006419d81bd038e00c401480d1065a01141ce8b05188100c601480d1003212ac19f833b038e0acc18a8205057100a60008019067602bc022832d073a0072012c04501e10066012800100320c142188185002e10dc0188011007e13bc0148275075e378c0e88610807f0094000811d053d00660128001053e004400c8a9f177500c60608431060a0d7404f402580620a7c0ae830315ee094c01281b9167203c41628349113200fc62383fd0a1e0e2a01fcb29008a0bac1a482c500ae060c0de830707fa166c1c08f1b14ae04340b840358ff201f411a403181e206e4022889905a20bac26180310026068c2248061188e0aac1dd8065007e05f413e8035054a199c24281eb02320c6414141eb8e7230b2018c1bd1fae06e40f584c311320d24162803700ae00c41158a571ec607e4387817192f604540f98171099908ae1a482c506de0ae4620403191320d24115836f16ba14ec018422b806e295c7b1870f021b0b141a480a305622d748318b13046608ac6ba8aff00b62ea4086841683d715242848ade83cb0f840f2410d90423bac4c54047821a011a01dc101107d004e12880f1185635c46ac8cf900263d9452b81e102fa0c2c68940139ab201146b881a305d6359c6b985490a6e0a4c0b781eb1a2600ec0098d6a852735c46b98575034614dc61581e109e61df40be4251913203c2084c10904a100be29b83b1005d052e0bb859d091e397474182e121c6052a0a6c0fb0011027e039805e80871b1c175819480570a4c190881102be00ac193804312a20cbc03e809f06360ca44aa409f86422044149807d0056010c4a88087129e171c0d4402b9292053404f8339008625444a782f5005623fc2518461062100ae0158321102100ae068894f0086254414989551e460f8c358867f093601f419182f1005613a204fc04300aa034402185d706b6027a0a6c16f029a010e17d8043067e2522021c29305f60e844088043035617f4351811d16210bee1908811129e010c4aa85bd05f6251c18e8f228087155c4a783211022010c4a3831705f5010e4a7829301a205bc1d48043063b1ad46f58293063a25f217dc32110220a4c19d894900fa0f840438626829b0bec4a8409f865e0a4c4a8894d12aa0c84408888d08f2251c04f8339129d027e03e815f07b2154424d85bb01ca053417f82a70d8a111c23b8007013d0cbe1498951129a252417986850db20cbc3a28954865f0a4c4a6895112920bcc34286af16c2253c34686051d5606ac4084071810e01c2194c0870c650c861018211128d0c7602e888c86370fbc72f42fb88ee2232015c29300fa0c6c4a382ad129e254414982f505f6252415e894b005605bc068895507c61b147b6805711fe2f9c25780f085f70bec7a7402b874a14544b7813b00550c6e4a8847911190c5e2e185bd02de0c460688954828b09740a2430f99260a1a0d5c15f035507f611e81fc81df059407741ed89ce07b2183c72b18b1029e0fa80a6800707d4001420385a2071e0228936816f38d405b414f838e120a015c02b029d028e157838f0146080a17fc70d0272189a051c165014501fe2d0807e803b0074308404d809a319a059c04d01650b4e02682d284070134101406d809a01b20a4c04d029104d6026813485fb01341e242f5809a269a127c04d049d0ba6026876c859b01344df42bb809a209a08ac04d02290ade0268ba2856301343bb42af809a141a09fc04d027d0aa602687a4852b01343d84293809a1e9a144c04d0f550a1e0268784850301343c3427f809a1e22131c04d0ee5095e026878c849301343dc4245809a1e2a121c04d0f3908d60268790846301343e1422d809a1f0210dc04d0fb107fe026878e83bf01343e441db809a1eb20e7c04d0f29071602687d6837701343d141b3809a1dd20c6c04d0f35054e02687b2823701343bc4111809a1faa082c04d0f41040e02687c6819301343e540c7809a1f32054c04d0f510256026879280d701343e2404b91b61fe447081031179011e79c83cc808b00dc2f6804d0df61a4c15d806b008e01140258f650c72061421980a900be02541d080c9018e241408240c78c72031a064c095074200dc34980450152017c0258185086618e47b28047009a01ac15d86fb0472041204ac0370d260114054805f0096061421986391eca011c026806b05761bec2f680c9012a08e416c810586fe0e0459183bf073e04442d38d96819300dc34980450152017c0258185086618e47b28047009a01ac37d80c91c222c8a064c1bd0d26011402f804d00d6031e1218f1b164502a601b804b030a10cc31c8f650d26011c026806b0bda2b7c1118069069205dc0638105019202a4093821a820b01a405c801d03b603fc0d9882a818f17b40268094809701342f68001044601a40bb804b012b319c1aa404b8002088c0bb80b900d2) (q (ReplayFast.packedGroup 6 0x1aec33181e3018501262e581db02ce105c1e883e1026209f2022c00300263ad433086b7008a03440dc404583b6059c16b401384f603440dc826505aa3c5c13e4003802600a4144802b03ce000c10f804512e2254c09e8816808b00ac00180d115ea225201fc0d116623c5c49f40138bb2079c36488948007079c14488950052000c009802b08ee05bc068897112a6084440b401383ce09043644003834603c4001801305ba255a01ec589005500de09980a88067155c57a889a8063090428c40218006011200ec33320d1006623d80de801f003c4f780c903d604ac42180bf1fae26ba007c00f13ce00640958843003a043c723401d83d6171c06489af0e221a9200cc3ef07f1003e1d088431fae26bc0f580c9017e155c4f7400385a2000c00c8021149e004c7b281e1001e199c07a801d02fa112401e81d902320dd46058c17016230c200ec89900c100660018453149e226400e8021006229fc00c8065069202e404c82171752159c77b8ee9150609340c78177056a167c53780b3004e02f41ba8f190066418c6204033806608cc29d852d08ee07ea019c53b0a5a1fd416d8e0a8033000c5278349003214641478175091600dc53f8ab10172016403b80af113212e200cc003149e0d2400e853300ae0a0c08a81f3003214d44bd4019806e000c5278a7f03822dc400e8533069207cc08a828300ae398c0bb872d05e20ce4180897d0a8e17f46f586850cbe3ac400c40319eca000a010ca57000500760018a57000600dc7b185010006293c05c803714fe00740ba8ab100ee38640da805b0a32114c010812f133d00860598440803b000c01b8f6308a6293c44c83490172007473980d90a523ba41268e6301c202cc0138021007e3c62010cb5d0092310200ec003149e02e41a4803714fe3d8c44c8057003a065c2338463049a00c42878b5d0066398c38e807700423102019cb5d02e100c63dd8002803b000c527803714fe3d8c22981c1026a1404394400f80261124744817c80072264001400585ce226a001c065006e0144073800100063f5c08385ab2112075c26a400380a20304218800500660dfc00082d11bfa0074062800104da00dc1a5800300be0294046803101ed000e4ce826d0ed2003c0018575014e303a02fc99d1cda1c1200ec051018210c4002801d006701cc268401d869603140fa899c800b0304219843100ca0dfc1c0800101d2039c1368211006e0b4402f80b50216168c5918285070613542d78215024e148c09a8b2d000a103c07b8273138607b429b801d1fc200cc60c40f782de14dc1e440518422019401b854900a208040838eb3085e10cc07f8a7f02de24cc07b8ee9032e045c0ba835f094a04d208bca7f01720dfc5588e93091606dc03b40f78b3e049c725835e80a34224013821107020dfc05c8a7f087a01dc5dd837100a2036c08b812709a903ce025821308f60bf2012c02501e6043407385d7215603dc0188be709d2052c0ac40f7848242ac300804c81e7009412081770072012c0ca810d073a3b24026404b806a283403489d101e603dc855804b131d03ce03489d10436002c34a86610c0603cc01a8a0d074208bc42940f381e603de5098473001503ce03489d10436087c01a8a0d0742214c0af90b9047e0f4458281dc80d3002c46b8069048211dc509404b844e235a01ac40f005100260ff84770389001e0688075000e232409e8009006a03cc77f4009800e04f406190ab00960ce406888c9031a23a447088ab010e069406982211136201406188c90b9209ac0c6816100fa137c0048b1301ee15ac23f403581a223da003c13d000e0b2c3fa4007827a00d405180c30a660b441828f0707c63c8c12b86b10d6a19fc6f582bb09363cac090897d064a0a9c0038412860b00d446182cb827a00d40518571018601d424d82cb01e72c4c0798e3f04a50c0e06184a10b76095c3fa808702be01f472142db85b62c4a025c1770a460e6a01ad0b9067242ac2b8813d07d200d403780c3094221bc0258303114602540d2822111250c0e71980c28097030c3fa8ec3118100d601a804a81bf0a44061400b8016037a026c00b009902ce00580b28187002c06142fd80160c32173c00b05cd0b5600582d4800b002c00242fb8016233a0c4c00b03110526005814885eb002c23242138016084a09ac00b02690bb6005875285d7002c1cb414180160502174c00b05f90b8600582e8859b002c43442c780160b3214dc00b05350b160058b748573002c3ae42ab80161c52152c00b076d0a7e005904e8527002c7b94283801613920e0c00b038109f6005881884eb002c49a425180162402127c00b12bd08d600589d48457002c4c842258016289a0efc00b03bd076e00581da83f7002c42041f98016261a0f5c00b13d5079e005896c83a3002c4f241c7801626b20dfc00b13bd06f6005892a8223002c0884105801604120dcc00b12e906be00589248337002c40441858016241a0aec00b1479053e0058996823b002c4ed410d801607ea057c00b058d027e00589ec813b002c51440938016268203dc00b1259019e0058a4680ab002c4b340478016248a01fc3f500160b1c02a850f06f23d94416403180160892014c00b00a90076419816e803306fc0f3400b8052000401480110032130426183090016114c00e8611041e29bc0b6401d8052) (ReplayFast.packedGroup 6 0x10e01a80431e92011485585d70d5a065c2eb804902aa00843a040498a8616bc09a40458aae139c2848045000642ac024807d00aa013c08e823503f206fc13780d30c3901560af89dd13b2262c4f1808704de034c0a6404f82be01f419482670b761d6c4e9404983be031c118871b00d501160fd884510721c6c41e4035806a05dc1c3800f007b11dc00340358742155c0ef81fb013e01f41f28339046a021c7eb82a50686071a003c00711860e8400388c30aae232401e8034806f1544038400780ea001c02287f4800f030c12b8e8f0d6a37ac00381ab1179001e02488ad01f2030c12b8e8f0d62387409183b510f2044c15d804f118200dc12d8041162619fc3598699006a0b4402a82f105f20c8c18f849900b2227c742832d000e0e4c70983bb1e31001e0038533115226e202cc0590122060c220818f1729016627f81d280ab00d40038533054613a415682bd057e060c45482c902a2074c220404f8e4a030c01a82d104ae1c9c02488ad1d1e1abc3518e1701fa03e43588e1d000e170429a805102460bdc0168083009d012606182571d1e1ac470e803505a2001c2e087250e4e3f5c460846d01f614d40288123005a020c040804901ca013e055837a809300b42aa855908de1af42fa8062806f030c12b8037115a3f5c46080491d1e1ac470e804f0fea03ec7a8404f8186095c01b88ad1fae23040b38e151e5a2322024c037115a3f5c46083d707aa1fd470a88c8806f030c00385c104ae00dc022c211006900de35287f4806b001c2998140805700ac3a24007806e00d400382110fe9001e0758007047e000c12b803701a2048446440378202230c2ab88c9006e00f619c803c806f00dc45f80eb118642ac44f851d01a642e41e885571192095c08087f50186043403e849b03422f9c163818705e20c8c34086830c9a1814105890d12f900de01b88c30042065201ec303117900de07586c7055a42ec06d838304ae030c20785c702ce00d415e88bd010e12841dc832b00ae388406880dc803314cc00c403384d21b8437f8eb880570a7437040139e461ac437486af0ca60f8c2a9825f024a3b3c71e82c30005001673783d10472177c0188557000a0ce400980c301d600cc47081ab005617f434282f31d6223c417881088067030c00182670c2e126c37f88068057030c2e085571156238445c85170942425c1ad88f0802739bc1e880030026008c0018e6f07a2004c23b80259cde0f440098e6f07a201f430b8651004a08ac28b811f027604dc30a40259cde0f4430b865100fa177c0188057010e185409b80fb001a0b341ad811f029d008e2ab800304ce11dc049809d035606d42fe815b00f5004e01885570026099c51589a300ce06d404381ab039624ba009c0310aae004c515807d010e185407d907f147d004e0188013044a01f4043861501f641fc0ae40138b76057c018807d09360ca437a907f1439001673783d1047205e4018855700ae000c076800d019a0014005806904ce004c23b898d13fe185c28e8651023d004e13382fb01d6201c30b86fe800b017401880de8007000c0118037074209f40af8005049e0ce4009802b00620b12002c023000a000c009802b0bbe00dc19381491cde09f41f4807d00aa124c3538deb1035008e0118005002600ac01b8003036a21cc2f987af0fdd008e0018013005600c436440058006004c015803102de155c0024013802600dc0018557004a05bc011803321560ce449c8963034a089c44d4033804600940b78013000642ac19c803d006e254c406881501ae1fba012c533002600dc00185570046009401981a50672258a012c0230006004c01e80250936011419c8814808b00f401b827b0006155c3448477043100960118953006d008e01e80370006155c0dc827d04ca0a644b940138006004c13d85570045004e012800b009200dc0b28003074242e4009804504fa0f4411381dc809300dc02e80030aae06e40b2816f15ea165409c83a1025a09f2012c2c50006155c1d08025006e254c23c8812808b000c8558274806f011400180310aae0e840d9817700560a541c38036808b0a040b7847703b500f61d08003809200f402281b301a20a5400185d91e0e00aa022c03d008a000c024863b052a013c12184a305b200ac0b48460809f000c0da802b02d200f431d8295008a3c5c15482590aa60b8a024c045007a05bc23b8280807b00f40e08045009217640b7800305b20ed423b87ee809300f42ec816f008a11dc439403d807a0344024403d807a05bc022847700e9012602780490079013e0c0803c809304ac3a7403d808a000c74786bb0cc601240da802b1cc21a5410f803d15ea0d2410c403d800601140da802b1cc23a3c35d8663007a012434a821f009e38fc12981430979013e01581290821012600180451d1e1aec3318049036a00ac730869501a22bd412580410172391a024c003008a3a3c35d8663043e1a54024403d836a0164001803d127200ac38380d1009d00f602c8003008a3a3c35d8663000600f44068f07009100f678b82d9007a24c202cc003008a3a3c35d8663036a00ac73087070dbe08a40b780d100b23c1c4458f170fdd01660b780d1113501260da802a808b000c024816f0b86011401581db05b209f40da8251010a014603e81a8809301142ec802a808b01140b780030092))) (q (ReplayFast.packedGroup 6 0x180411d80cb0002001c71b824d00060044620400384aa098417a40018002000a009c513015d00260e082d90026002406184a3002a00640118263100a059c23040238026005400c800902c6030c251802308c20632011c3b50185006600481cf018623dc16c87af0ffd005616c801300120a3c7488239002a1ffc00c827711d500662ec80eb114a145c00182ed0186128c0b988b3016e0d3a00ace91051e08e4009800905b20064131801507a20f5c01540158bb203ac13f851705da174c061873d0d5e005413b8094802b030c2518271002a153c2ad858b016e091200cc28f0472087c2ec80eb01860b640048085004600641da87168047030c0bd817f0e460e8c7888206803305d416c85d3051e08e40c9821f0012030c251827700320f447b68e8f0c82033c18986af076a1a8c3f98e170ff90066061874302ce176407585d3035a16442af84e70a1613f403f8b9905820ab415f8ef511b1004e2ef80310aae00241d08e5d067215fc1e880c301d610840018013100a1fe43a4849b09da1b6c38d86e90ffa16047eb8adc8027030c01880eb0b8215fc00185570026063417484ed04ce1e02009c0c30aae02140af87af00fa238404d85fd0d0a0bcc83f88f08013004c0e080190046009400481bd0376126c16c880b024214d403e8003033e08f461b4025838217640118019038206f40dd89270742202c01982670069008e00c8025004600244978557124d009600c81c10bb206ea011c0190382008c748828f0006087c12082391212009416c880a804b00640de85c7038205d41f0853500a201f439e805702720bfc35986fd0c9a07a476d8f4d1241008e00c81c10bb224ba00cc4770032015c0e0810500ba002c16c819b004e06bc2bf83391c0a000c0118024804f04140e082d90336006402b85c302ce0f84028841702761acc3268e05030a145c08f40198382006423b8105035e170c02182d9033500660138003006e13b42ab801903820e8423b81050336099c03e839920fe011a01bc55708ee01ea013c57f038100662e085b900f5004e0e08013110200642f987ec8033004c4408019000e00c4143815f0226155c44380c3061e0ca443e800f067221ea00cc2870186004c440855712a6221a009c1c1050e0b643f680130006006409088868033004c001800901d60b643f680c30b8e0a1c13b887f01f60f5c03c86b30d62193470e828f043e08e443a805105ca048c09d81e90411004e0098e91110d004e00482d90fda030c009887703fa05d411e81d51c32003c6f3887b004e03c2004c5d903810016005808b05d60014004400f806e006400783a10aae00e401d8001167900ee00c80eb0522044402e8021011500e6007817705a2088a01bc01901d6003c1d0855705a20a4407982b90afe0444001805d04ce1464050808a806b15fc001402b827e06b2007c2d10051001e01d803d02ce00fc007804500de000c00389e3037e0484230883d0b323c5c171825d1351001e01d803d02ce00fc15580450c36105c3578653001e01bc0018007013e04840fd8f1702d6071c25e871903f1001e01d803d02ce00fc15580450c36105c358867f006a001c15080390382051c0b5806d05c20bc45a0831f0936337a003c03d0076059c01f82ab008a186c20b86af0d0a0bcc0038f09006e003c0378003006a08441fe8021005621144ec891701f61bf41af8be707020df471b80f101760932015c121052e00aa022c03d007600fc155800f02562bfc03780030092048403e8051013e04e40228e1e8093059c57f81fb108a126c23085991d2e01167eb835e807b0114035803f025600f2022c04502360124101822c8093011408d803f018e003c0ef840700063c5c0b58249097a05140a94045807e031c2a8803b07aa077c155800f006a044c15780fb1c02122424d8527056e08c415382f10382139c11b85b4807f0344007403d8236031c0ef8113007638047eb82b0807700d4007803b01a227a201dc035001e00ec01e803f02060744019c5bb09360f94019403d80de003a01dc0350075003e022803705a200d4003803d13ce003c06482d313c201244f78f410d62387433f824708e2012c108884280970f542a880fb0242039403e81231d0a0c92024c03d008a00d44f3824b1086003c4f080fb0b8e032429a86fd00ae03c471b8e4700021c4201ec03d008b00d40ef81d1008a015c49b81fb0092000c0258121013d012e024804500ae24dc01a81eb052607443c181fb03be071c14f86a48093011402b800101e1011601b8045042207ea022c1eb006a074414981df0087059c0f24037805200d6003803508f200da01ac04300ae00dc01a8141074220dc2ab804b045a05dc86c8387160a272413481f08087010c01b80350aae001c23c822d009603bc2dd849b16d627147a4883700fa25f43d783e50bfe180c487867f0dd21b8419184bf05e2166404483890af1010e01a8140806f00d40a0803703de06fa01bc03502820e840fd80fb0aae027c1ee81df02be05dc1d98007006a002c02e8039006e01f474d8267000614240c540379e9207ec07d8557013e0f740ef807d1d36099c0018509219900d61d08043006a155c0038339008a00ac23b89ef13c2032401b89d6808b077c0fd809f046a06fc24986a71bd606aa021d0b905660ce4021402b83f6211441c802b1079) (q (ReplayFast.packedGroup 4 0x3c40108001000e09040074001800e0b640048007000600042ab80690062002c0f08005041a099c23b87f6800f0044001800103c2001c004c0030051001e76c8e370382155c0ca81770a2603b42b38979021a175c1c380d502ae0b1c1a6824d04f1000e01082110026090400980070006000400882ef051a0a2c0f08ed904720034076801f12fe025c0da8009002a083c0e685eb02d9005600a8191116207d462f819d173d0056045819d18f233b2009c01105de000c00081e1002601340e08ed9026a17bc259902700a63d8c229801703320b3a009c04d0002078400940078002001c146828b00223b64120800d003e25fc00a8f19039100560f0820f0701001e0e080030002078476c85ef002a001c2a08011026a3d8c22982ef0b52005c16f801c800f139c71b800103c2144c00380110d81001e10f800701460a6c32e864b03c23c64723821d038607dc14f905108ee010200ac0110701000e00882ef18c206d400882ef18c2069c73b8215036211a4065800103c2000c1e882d1043e001c383801901a200547b18453040a006c39b83752176023c2cd401581a22d2c49d801501150066008800103c2144c71b824d105e022c00a816d0312083a00ac0ad005a2a5413989c301c600bc3338c45203a33f2001c01105de31840da801105de) (ReplayFast.packedGroup 0 0x42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22555 : (runProg 6 (evenMask 217) (s22555,get4 s22555 0) p22555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h52 h74 h76 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s22555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5070 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5778,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6900 u70 70) u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3395⟩,⟨⟨(R u15 Z302 15),(R Z5218 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1627 u24 24),(R Z6067 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u52 Z2671 52),(R (R Z7073 u74 74) u85 85),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3674⟩,⟨⟨(R u79 Z646 79),Z5428,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1918 u102 102),Z6411,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u106 Z3001 106),(R (R Z7448 u85 85) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3879⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5600,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z6695 u118 118),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3202,(R Z7687 u118 118),Z3202,Z3202⟩,Z4766⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1395,Z5832,Z1395,Z1395⟩,⟨(R u49 Z2509 49),(R (R Z6966 u70 70) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3465⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5237 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1712,(R (R Z6110 u74 74) u85 85),Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R Z7108 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3730⟩,⟨⟨Z692,Z5497,Z692,Z692⟩,⟨(R (R u38 Z1947 38) u40 40),Z6491,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u127 Z3049 127),(R Z7587 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4199 u84 84)⟩,⟨⟨(R Z1045 u22 22),Z5651,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2241,(R (R Z6737 u74 74) u94 94),Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R (R Z7728 u94 94) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5145,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u76 Z1439 76),Z5869,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6988 u70 70) u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3553⟩,⟨⟨(R Z480 u12 12),(R Z5263 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1799,(R Z6155 u74 74),Z1799,Z1799⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7135 u74 74) u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3769⟩,⟨⟨(R u15 Z741 15),Z5529,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2065 104),(R Z6552 u108 108),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3110,(R Z7610 u118 118),Z3110,Z3110⟩,Z4428⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5706,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2329,Z6814,Z2329,Z2329⟩,⟨(R u63 Z3269 63),(R Z7768 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4849⟩⟩,⟨⟨⟨Z164,Z5179,Z164,Z164⟩,⟨Z1512,Z6016,Z1512,Z1512⟩,⟨(R u113 Z2632 113),(R Z7012 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u79 Z555 79),(R Z5291 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u52 Z1834 52),(R Z6276 u108 108),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2955 113),(R Z7332 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3831⟩,⟨⟨(R u15 Z761 15),Z5564,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2104 u42 42),(R Z6596 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3153 127),(R Z7639 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4676⟩,⟨⟨Z1288,Z5745,Z1288,Z1288⟩,⟨(R u38 Z2363 38),(R Z6851 u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3316,(R Z7851 u118 118),Z3316,Z3316⟩,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5099,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1364,Z5783,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6933 u70 70) u85 85),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3413⟩,⟨⟨(R u15 Z320 15),(R Z5222 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1631 u24 24),(R Z6078 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2713 49),(R (R Z7081 u74 74) u85 85),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3684⟩,⟨⟨(R u79 Z657 79),Z5441,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1929 38),Z6427,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u106 Z3007 106),(R Z7460 u85 85),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3883⟩,⟨⟨Z922,Z5606,Z922,Z922⟩,⟨Z2198,(R Z6712 u118 118),Z2198,Z2198⟩,⟨(R Z3224 u118 118),(R (R Z7692 u94 94) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4771 u84 84)⟩⟩,⟨⟨⟨Z35,Z5126,Z35,Z35⟩,⟨Z1401,Z5836,Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3501⟩,⟨⟨(R u1 Z414 1),(R Z5245 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u106 Z1753 106),(R Z6124 u74 74),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2837 127),(R Z7114 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z5505,(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R Z2001 u40 40),(R Z6500 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3057 127),(R Z7592 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4212 u84 84)⟩,⟨⟨Z1141,Z5658,Z1141,Z1141⟩,⟨Z2259,(R Z6744 u74 74),Z2259,Z2259⟩,⟨(R u127 Z3254 127),(R Z7739 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4821⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5151,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1470,Z5915,Z1470,Z1470⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6993 u70 70),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3561⟩,⟨⟨(R Z484 u42 42),(R Z5267 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1813,(R Z6168 u74 74),Z1813,Z1813⟩,⟨(R u49 Z2921 49),(R (R Z7147 u74 74) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3793⟩,⟨⟨(R u79 Z745 79),Z5534,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2075 104),(R Z6563 u118 118),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7621 u118 118),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,Z4516⟩,⟨⟨Z1257,Z5712,Z1257,Z1257⟩,⟨Z2343,(R Z6829 u94 94),Z2343,Z2343⟩,⟨(R u63 Z3273 63),(R Z7792 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4856⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5188,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1553,(R (R Z6030 u70 70) u74 74),Z1553,Z1553⟩,⟨(R u113 Z2636 113),(R (R Z7025 u70 70) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u76 Z608 76),(R Z5302 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1848,Z6292,Z1848,Z1848⟩,⟨Z2966,(R (R Z7348 u94 94) u108 108),Z2966,Z2966⟩,Z3847⟩,⟨⟨(R u15 Z768 15),Z5579,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2110 106),(R Z6623 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3164 127),Z7644,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4692⟩,⟨⟨Z1294,Z5749,Z1294,Z1294⟩,⟨(R u106 Z2375 106),(R (R Z6876 u108 108) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3320,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5104,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1371,Z5787,Z1371,Z1371⟩,⟨(R Z2475 u40 40),(R (R Z6938 u70 70) u85 85),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3420⟩,⟨⟨(R u79 Z346 79),(R Z5229 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6094 u70 70) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7098 u74 74),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3699⟩,⟨⟨Z669,Z5458,Z669,Z669⟩,⟨(R u38 Z1933 38),Z6448,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3013,(R Z7567 u94 94),Z3013,Z3013⟩,Z4008⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5629,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2229,(R (R Z6720 u70 70) u94 94),Z2229,Z2229⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7700 u94 94) u108 108),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5135,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1409,Z5857,Z1409,Z1409⟩,⟨(R u113 Z2526 113),(R Z6976 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3521⟩,⟨⟨(R u1 Z426 1),(R Z5253 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1773,(R Z6132 u74 74),Z1773,Z1773⟩,⟨(R u127 Z2847 127),(R (R Z7119 u74 74) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z5509,(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u104 Z2007 104),(R Z6532 u94 94),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3068,Z7599,Z3068,Z3068⟩,(R Z4239 u84 84)⟩,⟨⟨(R u88 Z1162 88),Z5662,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z6782 u85 85) u94 94),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u127 Z3258 127),(R Z7746 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5155,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1496 u94 94),Z5991,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2575 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3578⟩,⟨⟨(R u15 Z530 15),(R Z5273 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1818,Z6246,Z1818,Z1818⟩,⟨(R u49 Z2930 49),(R (R Z7163 u74 74) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3810⟩,⟨⟨(R u79 Z749 79),Z5539,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6568,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3127 63),(R Z7626 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4540⟩,⟨⟨Z1264,Z5716,Z1264,Z1264⟩,⟨Z2348,(R (R Z6834 u94 94) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3293 127),(R (R Z7810 u108 108) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩,Z4863⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5192,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6042 u70 70) u85 85),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 Z2660 52),(R (R Z7030 u70 70) u108 108),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3642⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z5306 u84 84),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1871,(R Z6310 u85 85),Z1871,Z1871⟩,⟨Z2987,(R Z7397 u118 118),Z2987,Z2987⟩,Z3861⟩,⟨⟨(R u79 Z788 79),Z5583,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2135,(R Z6656 u108 108),Z2135,Z2135⟩,⟨Z3177,(R Z7650 u118 118),Z3177,Z3177⟩,Z4732⟩,⟨⟨Z1301,Z5762,Z1301,Z1301⟩,⟨(R u106 Z2381 106),(R (R Z6888 u70 70) u74 74),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3331,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5112,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1390,Z5828,Z1390,Z1390⟩,⟨(R Z2479 u40 40),(R (R Z6960 u70 70) u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3458⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5233 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6099 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2765 38),(R Z7103 u74 74),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3719⟩,⟨⟨Z688,Z5469,Z688,Z688⟩,⟨(R u38 Z1943 38),Z6460,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3031 63),(R Z7582 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4148⟩,⟨⟨Z978,Z5647,Z978,Z978⟩,⟨(R Z2236 u108 108),(R Z6727 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z7718 u94 94) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5140,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z1426 76),Z5864,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2531 113),(R (R Z6982 u70 70) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3536⟩,⟨⟨(R u65 Z450 65),(R Z5257 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1789,(R Z6147 u74 74),Z1789,Z1789⟩,⟨Z2859,(R (R Z7127 u74 74) u94 94),Z2859,Z2859⟩,Z3763⟩,⟨⟨(R u15 Z732 15),Z5520,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2061 104),Z6546,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u52 Z3086 52),Z7604,(R u52 Z3086 52),(R u52 Z3086 52)⟩,Z4328⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5671,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2319,Z6809,Z2319,Z2319⟩,⟨(R u63 Z3265 63),(R Z7759 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4838⟩⟩,⟨⟨⟨Z153,Z5168,Z153,Z153⟩,⟨Z1504,Z5999,Z1504,Z1504⟩,⟨(R u52 (R u49 Z2595 49) 52),(R (R Z7007 u70 70) u118 118),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,Z3614⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5286 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1827,Z6255,Z1827,Z1827⟩,⟨(R u113 Z2946 113),(R Z7169 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3826⟩,⟨⟨(R u79 Z753 79),Z5548,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2083,(R Z6584 u108 108),Z2083,Z2083⟩,⟨(R u63 Z3138 63),(R Z7633 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4568⟩,⟨⟨(R Z1283 u81 81),Z5731,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u38 Z2356 38),Z6839,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3297 127),(R Z7833 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z4867⟩⟩,⟨⟨⟨Z249,(R Z5211 u84 84),Z249,Z249⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6060 u70 70) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 Z2666 52),(R Z7055 u74 74),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3649⟩,⟨⟨(R u15 Z621 15),(R Z5310 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1911,(R Z6347 u85 85),Z1911,Z1911⟩,⟨(R Z2991 u42 42),(R Z7424 u85 85),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3873⟩,⟨⟨(R u79 Z794 79),Z5587,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2179 106),(R Z6675 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3198,(R Z7665 u118 118),Z3198,Z3198⟩,Z4757⟩,⟨⟨(R u82 Z1316 82),Z5767,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2390,(R (R Z6892 u70 70) u74 74),Z2390,Z2390⟩,Z3359,(R Z5065 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5071 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1341,Z5779,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6920 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3397⟩,⟨⟨(R u15 Z305 15),(R Z5219 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1628 u24 24),(R Z6068 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,(R (R Z7074 u74 74) u85 85),Z2700,Z2700⟩,Z3679⟩,⟨⟨(R u79 Z647 79),Z5429,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1919 u102 102),Z6412,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u106 Z3003 106),(R (R Z7451 u85 85) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3880⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z5602,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2189,(R Z6696 u118 118),Z2189,Z2189⟩,⟨Z3203,(R Z7688 u94 94),Z3203,Z3203⟩,Z4767⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5117,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1396,Z5833,Z1396,Z1396⟩,⟨(R u49 Z2510 49),(R Z6967 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3467⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5242 u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u38 Z1725 38),(R (R Z6112 u74 74) u85 85),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u63 Z2815 63),(R Z7109 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩,⟨⟨Z693,Z5500,Z693,Z693⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6494 u94 94),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z3050 127),Z7588,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4201 u84 84)⟩,⟨⟨(R Z1046 u22 22),Z5652,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2247,(R Z6738 u74 74),Z2247,Z2247⟩,⟨(R u127 Z3251 127),(R (R Z7732 u94 94) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4811⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5146,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1442 u84 84),Z5870,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2541,(R (R (R Z6990 u70 70) u94 94) u118 118),Z2541,Z2541⟩,Z3557⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z5264 u84 84),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1808,(R Z6156 u74 74),Z1808,Z1808⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7136 u74 74),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3771⟩,⟨⟨(R u79 Z742 79),Z5530,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2066 104),Z6555,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7611,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4464⟩,⟨⟨Z1235,Z5707,Z1235,Z1235⟩,⟨Z2330,(R Z6816 u118 118),Z2330,Z2330⟩,⟨(R u63 Z3270 63),(R Z7771 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4851⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5182,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1513,(R Z6023 u118 118),Z1513,Z1513⟩,⟨(R u113 Z2633 113),(R (R Z7014 u70 70) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u79 Z556 79),(R Z5299 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u52 Z1838 52),(R Z6286 u118 118),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u113 Z2956 113),Z7333,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3832⟩,⟨⟨(R u15 Z762 15),Z5565,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2105 u42 42),Z6599,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7641 u94 94) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4680⟩,⟨⟨Z1289,Z5746,Z1289,Z1289⟩,⟨Z2364,(R Z6858 u108 108),Z2364,Z2364⟩,Z3317,Z4890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5100,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1366,Z5784,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6934 u70 70) u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3415⟩,⟨⟨(R u79 Z335 79),(R Z5223 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 Z1649 88),(R Z6079 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2719 49),(R Z7095 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3686⟩,⟨⟨(R u79 Z658 79),Z5443,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1930 38),(R Z6432 u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u106 Z3008 106),(R (R Z7466 u85 85) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3884⟩,⟨⟨Z940,Z5607,Z940,Z940⟩,⟨Z2204,(R (R Z6713 u70 70) u74 74),Z2204,Z2204⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7693 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5127,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1403,Z5837,Z1403,Z1403⟩,⟨(R u49 Z2522 49),(R Z6972 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3505⟩,⟨⟨(R u1 Z415 1),(R Z5246 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1761 u102 102),(R (R Z6128 u74 74) u94 94),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2840 127),(R (R Z7116 u74 74) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3746⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5506,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R Z2002 u40 40),(R (R Z6526 u94 94) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3061 127),Z7593,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4215 u84 84)⟩,⟨⟨Z1142,Z5659,Z1142,Z1142⟩,⟨(R Z2263 u42 42),(R Z6747 u74 74),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3255 127),Z7742,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4822⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5152,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1492,(R Z5955 u70 70),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z6995 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3566⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z5269 u84 84),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1814,(R Z6234 u85 85),Z1814,Z1814⟩,⟨(R u49 Z2926 49),(R (R Z7150 u74 74) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3794⟩,⟨⟨(R u79 Z746 79),Z5536,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2076 104),(R Z6564 u118 118),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z3122 u108 108) u116 116),Z7622,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,Z4524⟩,⟨⟨Z1259,Z5713,Z1259,Z1259⟩,⟨Z2344,(R Z6830 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3274 63),(R Z7796 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4857⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5189,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6031 u70 70) u74 74),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2645 u116 116),(R Z7026 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3637⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z5303 u84 84),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u104 Z1851 104),(R Z6298 u85 85),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2976,(R (R Z7351 u94 94) u118 118),Z2976,Z2976⟩,Z3848⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5580,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u106 Z2112 106),(R Z6624 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3165 127),Z7646,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4693⟩,⟨⟨Z1295,Z5750,Z1295,Z1295⟩,⟨Z2377,(R Z6883 u118 118),Z2377,Z2377⟩,Z3324,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5105,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1375,Z5788,Z1375,Z1375⟩,⟨(R Z2476 u40 40),(R (R (R Z6944 u70 70) u85 85) u118 118),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3452⟩,⟨⟨Z349,(R Z5230 u84 84),Z349,Z349⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6095 u70 70) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2755,(R Z7099 u74 74),Z2755,Z2755⟩,Z3703⟩,⟨⟨Z671,Z5461,Z671,Z671⟩,⟨(R u38 Z1934 38),(R Z6452 u94 94),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3018,Z7568,Z3018,Z3018⟩,Z4028⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5630,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2230,(R Z6721 u70 70),Z2230,Z2230⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7704 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,(R Z4779 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5136,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1412,Z5859,Z1412,Z1412⟩,⟨(R u113 Z2527 113),(R (R Z6977 u70 70) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3522⟩,⟨⟨(R u65 Z446 65),(R Z5254 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1786,(R Z6135 u74 74),Z1786,Z1786⟩,⟨(R u127 Z2850 127),(R (R Z7120 u74 74) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z5510,(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u104 Z2009 104),Z6535,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3071,(R Z7600 u108 108),Z3071,Z3071⟩,(R Z4245 u84 84)⟩,⟨⟨(R Z1181 u85 85),Z5668,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2295,(R (R Z6791 u85 85) u118 118),Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z7747,(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5156,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5992,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7000 u70 70),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3589⟩,⟨⟨(R u15 Z531 15),(R Z5274 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1820,Z6248,Z1820,Z1820⟩,⟨(R u49 Z2932 49),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩,⟨⟨(R u79 Z750 79),Z5540,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6579,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3128 63),(R Z7628 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4544⟩,⟨⟨Z1265,Z5727,Z1265,Z1265⟩,⟨(R u38 Z2350 38),(R Z6835 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3294 127),(R Z7811 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4864⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5208 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6050 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 Z2661 52),(R (R Z7032 u70 70) u118 118),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3644⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z5307 u84 84),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u38 Z1873 38),(R Z6311 u85 85),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2988 u42 42),(R Z7413 u85 85),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3864⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5584,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u106 Z2167 106),Z6659,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3194,Z7651,Z3194,Z3194⟩,(R Z4751 u84 84)⟩,⟨⟨Z1304,Z5763,Z1304,Z1304⟩,⟨Z2384,(R (R Z6889 u70 70) u74 74),Z2384,Z2384⟩,Z3351,(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5113,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1392,Z5829,Z1392,Z1392⟩,⟨(R u104 Z2494 104),(R Z6961 u70 70),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3460⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5234 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6100 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2767 38),(R (R Z7105 u74 74) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3725⟩,⟨⟨Z689,Z5470,Z689,Z689⟩,⟨(R u38 Z1944 38),(R Z6475 u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3035 63),(R (R Z7583 u94 94) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4168⟩,⟨⟨(R u52 Z979 52),Z5648,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R Z2237 u108 108),(R (R Z6729 u70 70) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3247 63),(R (R Z7723 u94 94) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4783 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5142,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u76 Z1430 76),Z5865,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2532 113),(R (R Z6983 u70 70) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3540⟩,⟨⟨(R u65 Z452 65),(R Z5258 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1791,(R Z6148 u74 74),Z1791,Z1791⟩,⟨(R u52 Z2860 52),(R Z7128 u74 74),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3764⟩,⟨⟨(R u15 Z735 15),Z5521,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2062 104),Z6547,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u52 Z3091 52),Z7606,(R u52 Z3091 52),(R u52 Z3091 52)⟩,Z4364⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5702,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2326,Z6810,Z2326,Z2326⟩,⟨(R u63 Z3266 63),(R (R Z7761 u108 108) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4844⟩⟩,⟨⟨⟨Z154,Z5169,Z154,Z154⟩,⟨Z1506,Z6007,Z1506,Z1506⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z7008 u70 70),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3615⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5287 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u52 Z1828 52),Z6256,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2947 113),(R (R Z7172 u74 74) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3827⟩,⟨⟨(R u79 Z757 79),Z5549,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2095,Z6587,Z2095,Z2095⟩,⟨(R u63 Z3140 63),(R Z7634 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4576⟩,⟨⟨(R Z1285 u81 81),Z5740,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u38 Z2357 38),Z6840,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3298 127),(R Z7842 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩,Z4877⟩⟩,⟨⟨⟨(R u38 Z251 38),(R Z5212 u84 84),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1606,(R Z6062 u70 70),Z1606,Z1606⟩,⟨(R u52 Z2667 52),(R (R Z7057 u74 74) u94 94),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3651⟩,⟨⟨(R u15 Z622 15),(R Z5311 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1912,(R Z6348 u85 85),Z1912,Z1912⟩,⟨(R u106 Z2994 106),(R (R (R Z7439 u85 85) u94 94) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5594,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6683 u108 108) u118 118),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3199,(R Z7676 u118 118),Z3199,Z3199⟩,Z4758⟩,⟨⟨Z1318,Z5774,Z1318,Z1318⟩,⟨(R u106 Z2393 106),(R (R Z6893 u70 70) u74 74),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3375,(R Z5067 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5072 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1343,Z5780,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6921 u70 70) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3399⟩,⟨⟨(R u15 Z308 15),(R Z5220 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1629,(R Z6071 u70 70),Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R (R (R Z7077 u74 74) u85 85) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩,⟨⟨(R u79 Z648 79),Z5431,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1920 u102 102),Z6416,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z3005 106),(R Z7452 u85 85),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3881⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5604,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2191,Z6700,Z2191,Z2191⟩,⟨Z3209,(R Z7689 u94 94),Z3209,Z3209⟩,(R Z4769 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5123,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1398,Z5834,Z1398,Z1398⟩,⟨(R u49 Z2511 49),(R (R Z6969 u70 70) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3498⟩,⟨⟨Z406,(R Z5243 u84 84),Z406,Z406⟩,⟨(R Z1736 u42 42),(R Z6119 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z2826 63),(R Z7112 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩,⟨⟨Z694,Z5503,Z694,Z694⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6495 u94 94),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z3051 127),Z7589,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4209 u84 84)⟩,⟨⟨(R Z1048 u22 22),Z5653,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2248,(R Z6739 u74 74),Z2248,Z2248⟩,⟨(R u127 Z3252 127),Z7733,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4814⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5147,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1447,Z5871,Z1447,Z1447⟩,⟨(R u52 (R u49 Z2542 49) 52),(R (R Z6991 u70 70) u94 94),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3559⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z5265 u84 84),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1809,(R (R Z6163 u74 74) u118 118),Z1809,Z1809⟩,⟨Z2912,(R (R Z7140 u74 74) u108 108),Z2912,Z2912⟩,Z3773⟩,⟨⟨(R u79 Z743 79),Z5531,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2073 104),Z6556,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3119 u116 116),(R Z7618 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4472⟩,⟨⟨Z1236,Z5709,Z1236,Z1236⟩,⟨Z2339,Z6817,Z2339,Z2339⟩,⟨(R u63 Z3271 63),(R Z7774 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4854⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5183,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1516,Z6027,Z1516,Z1516⟩,⟨(R u113 Z2634 113),(R Z7015 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),(R Z5300 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1840 u40 40),Z6290,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2958 113),(R Z7341 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩,⟨⟨(R u15 Z766 15),Z5577,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2107 u42 42),Z6600,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7642 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4684⟩,⟨⟨Z1291,Z5747,Z1291,Z1291⟩,⟨(R u38 Z2368 38),(R Z6861 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3318,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5102,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1369,Z5785,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3417⟩,⟨⟨(R u79 Z340 79),(R Z5224 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1650 88),(R (R Z6083 u70 70) u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2738 113),(R (R Z7096 u74 74) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3688⟩,⟨⟨(R u79 Z659 79),Z5453,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1931 38),Z6436,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3009,(R (R (R Z7481 u85 85) u108 108) u118 118),Z3009,Z3009⟩,Z3885⟩,⟨⟨Z941,Z5615,Z941,Z941⟩,⟨Z2212,(R (R Z6716 u70 70) u85 85),Z2212,Z2212⟩,⟨(R Z3226 u94 94),(R (R Z7695 u94 94) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩,(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5128,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1405,Z5853,Z1405,Z1405⟩,⟨(R u49 Z2524 49),(R Z6973 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨(R u1 Z420 1),(R Z5247 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1765,(R Z6130 u74 74),Z1765,Z1765⟩,⟨(R u127 Z2841 127),(R Z7117 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5507,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u104 Z2004 104),(R (R Z6528 u94 94) u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3062 127),(R Z7595 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4216 u84 84)⟩,⟨⟨(R Z1153 u24 24),Z5660,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6768 u94 94),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3256 127),(R Z7743 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5153,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5959 u74 74),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2547 49),(R (R Z6996 u70 70) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3575⟩,⟨⟨Z512,(R Z5271 u84 84),Z512,Z512⟩,⟨Z1815,Z6242,Z1815,Z1815⟩,⟨(R u49 Z2927 49),(R (R Z7161 u74 74) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3797⟩,⟨⟨(R u79 Z747 79),Z5537,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6566,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7623 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4532⟩,⟨⟨Z1260,Z5714,Z1260,Z1260⟩,⟨Z2345,(R Z6831 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3291 127),(R Z7803 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4858⟩⟩,⟨⟨⟨Z194,Z5190,Z194,Z194⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6032 u70 70) u74 74),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 Z2652 52),(R (R Z7027 u70 70) u108 108),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3639⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z5304 u84 84),(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u104 Z1857 104),(R Z6302 u85 85),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2978,(R Z7352 u94 94),Z2978,Z2978⟩,Z3854⟩,⟨⟨(R u79 Z786 79),Z5581,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2115 106),Z6627,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3166 127),(R Z7647 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4716⟩,⟨⟨Z1298,Z5751,Z1298,Z1298⟩,⟨Z2378,(R (R Z6885 u70 70) u74 74),Z2378,Z2378⟩,Z3325,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5107,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1376,Z5823,Z1376,Z1376⟩,⟨Z2477,(R (R Z6945 u70 70) u85 85),Z2477,Z2477⟩,Z3455⟩,⟨⟨Z353,(R Z5231 u84 84),Z353,Z353⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6096 u70 70) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2756 38),(R Z7101 u74 74),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3704⟩,⟨⟨Z677,Z5462,Z677,Z677⟩,⟨(R u38 Z1941 38),Z6454,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3024 63),Z7577,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4044⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5640,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2231,(R Z6722 u70 70),Z2231,Z2231⟩,⟨(R u63 Z3232 63),(R (R Z7707 u94 94) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4780 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5137,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z1423 76),Z5860,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2528 113),(R Z6978 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3524⟩,⟨⟨(R u65 Z447 65),(R Z5255 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1787,(R Z6136 u74 74),Z1787,Z1787⟩,⟨(R u127 Z2852 127),(R (R (R Z7123 u74 74) u94 94) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩,⟨⟨(R u15 Z728 15),Z5518,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2013 104),Z6536,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u52 Z3079 52),Z7601,(R u52 Z3079 52),(R u52 Z3079 52)⟩,(R Z4247 u84 84)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5669,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2317,(R Z6792 u85 85),Z2317,Z2317⟩,⟨(R u127 Z3263 127),(R Z7754 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4833⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5166,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1501,Z5995,Z1501,Z1501⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7001 u70 70),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3591⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5275 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u52 Z1821 52),(R Z6250 u94 94),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2940 113),(R (R Z7166 u74 74) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩,⟨⟨(R u79 Z751 79),Z5541,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2081 104),Z6580,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3136 63),Z7629,(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4548⟩,⟨⟨Z1267,Z5729,Z1267,Z1267⟩,⟨Z2351,(R (R Z6837 u94 94) u118 118),Z2351,Z2351⟩,⟨(R u127 Z3295 127),(R Z7813 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩,Z4865⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5209 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6054 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 Z2664 52),(R Z7033 u70 70),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3645⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z5308 u84 84),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u38 Z1879 38),(R Z6316 u85 85),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2989 u42 42),(R (R Z7418 u85 85) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3866⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5585,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u106 Z2168 106),Z6660,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3195,(R Z7655 u108 108),Z3195,Z3195⟩,Z4754⟩,⟨⟨Z1307,Z5764,Z1307,Z1307⟩,⟨(R u106 Z2386 106),(R (R (R Z6890 u70 70) u74 74) u94 94),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3352,(R Z5062 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5114,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1393,Z5830,Z1393,Z1393⟩,⟨(R u104 Z2495 104),(R Z6962 u70 70),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3462⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5235 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6106 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2770 38),(R Z7106 u74 74),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3726⟩,⟨⟨Z690,Z5472,Z690,Z690⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6486 u118 118),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z3037 63),(R Z7584 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4184⟩,⟨⟨(R u52 Z980 52),Z5649,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2238 u108 108),(R Z6730 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3248 127),(R (R (R Z7725 u94 94) u108 108) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4799⟩⟩,⟨⟨⟨Z88,Z5143,Z88,Z88⟩,⟨(R u76 Z1432 76),Z5866,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2534 113),(R (R Z6984 u70 70) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3542⟩,⟨⟨(R Z455 u74 74),(R Z5260 u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1796,(R (R Z6151 u74 74) u108 108),Z1796,Z1796⟩,⟨(R u52 Z2870 52),(R Z7129 u74 74),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3765⟩,⟨⟨(R u15 Z736 15),Z5522,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u104 Z2063 104),Z6548,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3094,(R Z7607 u108 108),Z3094,Z3094⟩,Z4400⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5703,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2327,Z6812,Z2327,Z2327⟩,⟨(R u63 Z3267 63),(R Z7762 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4847⟩⟩,⟨⟨⟨Z160,Z5171,Z160,Z160⟩,⟨Z1507,(R Z6011 u108 108),Z1507,Z1507⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z7010 u70 70),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3616⟩,⟨⟨(R u79 Z550 79),(R Z5288 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u52 Z1832 52),Z6260,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u113 Z2952 113),(R Z7321 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3829⟩,⟨⟨Z758,Z5550,Z758,Z758⟩,⟨Z2099,Z6588,Z2099,Z2099⟩,⟨(R u127 Z3151 127),(R Z7637 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4584⟩,⟨⟨(R Z1286 u81 81),Z5742,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2358,(R Z6843 u108 108),Z2358,Z2358⟩,⟨(R u127 Z3299 127),(R (R Z7844 u108 108) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩,Z4878⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5214 u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1618,(R Z6063 u70 70),Z1618,Z1618⟩,⟨(R u52 Z2668 52),(R (R (R Z7071 u74 74) u85 85) u94 94),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3654⟩,⟨⟨(R u15 Z634 15),(R Z5312 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1913,Z6409,Z1913,Z1913⟩,⟨(R u106 Z2997 106),(R (R Z7443 u85 85) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5597,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6687 u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3200,(R (R Z7680 u108 108) u118 118),Z3200,Z3200⟩,Z4763⟩,⟨⟨(R u82 Z1323 82),Z5776,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z2398 u102 102),(R (R (R Z6896 u70 70) u74 74) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3392,(R Z5068 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5090,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1363,Z5782,Z1363,Z1363⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6931 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3412⟩,⟨⟨(R u15 Z309 15),(R Z5221 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1630 u24 24),(R Z6072 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R (R (R Z7080 u74 74) u85 85) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3682⟩,⟨⟨(R u79 Z656 79),Z5440,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1922 u102 102),Z6425,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3006,(R (R Z7459 u85 85) u118 118),Z3006,Z3006⟩,Z3882⟩,⟨⟨Z917,Z5605,Z917,Z917⟩,⟨Z2193,(R Z6711 u118 118),Z2193,Z2193⟩,⟨Z3215,(R Z7691 u94 94),Z3215,Z3215⟩,(R Z4770 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5125,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1399,Z5835,Z1399,Z1399⟩,⟨(R u49 Z2515 49),(R Z6970 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3500⟩,⟨⟨(R u1 Z411 1),(R Z5244 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u106 Z1752 106),(R Z6123 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2834 127),(R (R Z7113 u74 74) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3738⟩,⟨⟨Z695,Z5504,Z695,Z695⟩,⟨Z1977,(R Z6496 u94 94),Z1977,Z1977⟩,⟨(R u127 Z3056 127),Z7591,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4211 u84 84)⟩,⟨⟨Z1129,Z5655,Z1129,Z1129⟩,⟨Z2250,(R (R Z6743 u74 74) u108 108),Z2250,Z2250⟩,⟨(R u127 Z3253 127),(R Z7736 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4815⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5149,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1452,Z5872,Z1452,Z1452⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6992 u70 70),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3560⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5266 u84 84),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1812,(R (R Z6164 u74 74) u118 118),Z1812,Z1812⟩,⟨(R u49 Z2920 49),(R Z7144 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3774⟩,⟨⟨(R u79 Z744 79),Z5532,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2074 104),(R Z6562 u118 118),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z3120 u108 108),Z7619,(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4492⟩,⟨⟨Z1256,Z5711,Z1256,Z1256⟩,⟨Z2342,(R Z6824 u108 108),Z2342,Z2342⟩,⟨(R u63 Z3272 63),(R Z7787 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4855⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5187,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1519,Z6028,Z1519,Z1519⟩,⟨(R u113 Z2635 113),(R (R Z7022 u70 70) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u76 Z599 76),(R Z5301 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u104 Z1845 104),Z6291,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2965,(R Z7343 u94 94),Z2965,Z2965⟩,Z3843⟩,⟨⟨(R u15 Z767 15),Z5578,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2108 u42 42),(R Z6611 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3163 127),Z7643,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4688⟩,⟨⟨Z1292,Z5748,Z1292,Z1292⟩,⟨(R Z2371 u42 42),Z6873,(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3319,Z4895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5103,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1370,Z5786,Z1370,Z1370⟩,⟨Z2454,(R (R Z6936 u70 70) u85 85),Z2454,Z2454⟩,Z3418⟩,⟨⟨(R u79 Z343 79),(R Z5225 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1655 u94 94),(R Z6087 u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2743 113),(R Z7097 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3697⟩,⟨⟨(R u79 Z660 79),Z5454,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1932 38),(R Z6442 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u106 Z3010 106),(R (R Z7488 u85 85) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3886⟩,⟨⟨Z961,Z5616,Z961,Z961⟩,⟨Z2214,(R Z6718 u70 70),Z2214,Z2214⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7696 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,(R Z4774 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5134,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1407,Z5856,Z1407,Z1407⟩,⟨(R u113 Z2525 113),(R Z6974 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3519⟩,⟨⟨(R u1 Z423 1),(R Z5248 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1770,(R Z6131 u74 74),Z1770,Z1770⟩,⟨(R u127 Z2846 127),(R (R Z7118 u74 74) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5508,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 Z2006 104),(R Z6531 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3063 127),Z7596,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4237 u84 84)⟩,⟨⟨(R Z1154 u24 24),Z5661,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6780 u85 85),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3257 127),Z7744,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5154,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5968,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2549 49),(R Z6997 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3577⟩,⟨⟨(R u15 Z524 15),(R Z5272 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1817,Z6244,Z1817,Z1817⟩,⟨(R u49 Z2929 49),(R Z7162 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3799⟩,⟨⟨(R u79 Z748 79),Z5538,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6567,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3124,(R (R Z7625 u108 108) u118 118),Z3124,Z3124⟩,Z4536⟩,⟨⟨Z1262,Z5715,Z1262,Z1262⟩,⟨Z2347,(R Z6833 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3292 127),(R Z7806 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4860⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5191,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6038 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 Z2658 52),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3641⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z5305 u84 84),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6306 u85 85) u94 94),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2986 u42 42),(R Z7372 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3860⟩,⟨⟨(R u79 Z787 79),Z5582,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2128,(R Z6655 u108 108),Z2128,Z2128⟩,⟨Z3175,Z7648,Z3175,Z3175⟩,Z4724⟩,⟨⟨Z1300,Z5752,Z1300,Z1300⟩,⟨(R u106 Z2380 106),(R (R (R Z6886 u70 70) u74 74) u85 85),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3327,(R Z5059 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5111,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1388,Z5824,Z1388,Z1388⟩,⟨(R Z2478 u40 40),(R Z6959 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3456⟩,⟨⟨(R Z375 u40 40),(R Z5232 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6098 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2761 38),(R (R Z7102 u74 74) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3706⟩,⟨⟨Z683,Z5463,Z683,Z683⟩,⟨(R u38 Z1942 38),Z6455,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3025 63),(R Z7578 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5644,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2235,(R Z6723 u70 70),Z2235,Z2235⟩,⟨(R u63 Z3234 63),(R (R Z7710 u94 94) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5138,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1424,Z5863,Z1424,Z1424⟩,⟨(R u113 Z2530 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3525⟩,⟨⟨(R u65 Z449 65),(R Z5256 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1788,(R Z6139 u74 74),Z1788,Z1788⟩,⟨Z2855,(R (R (R Z7126 u74 74) u94 94) u118 118),Z2855,Z2855⟩,Z3762⟩,⟨⟨(R u15 Z731 15),Z5519,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2029,Z6539,Z2029,Z2029⟩,⟨(R u52 Z3085 52),(R Z7603 u118 118),(R u52 Z3085 52),(R u52 Z3085 52)⟩,(R Z4248 u84 84)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5670,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2318,Z6808,Z2318,Z2318⟩,⟨Z3264,(R Z7757 u118 118),Z3264,Z3264⟩,Z4836⟩⟩,⟨⟨⟨Z141,Z5167,Z141,Z141⟩,⟨Z1503,Z5996,Z1503,Z1503⟩,⟨Z2594,(R (R Z7004 u70 70) u108 108),Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5276 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u52 Z1826 52),Z6254,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u113 Z2943 113),(R (R Z7168 u74 74) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩,⟨⟨(R u79 Z752 79),Z5547,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6583 u108 108),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3137 63),(R Z7632 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4552⟩,⟨⟨(R Z1282 u81 81),Z5730,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2352,(R Z6838 u94 94),Z2352,Z2352⟩,⟨(R u127 Z3296 127),(R Z7817 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩,Z4866⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5210 u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6058 u70 70) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 Z2665 52),(R (R Z7036 u70 70) u118 118),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3647⟩,⟨⟨Z618,(R Z5309 u84 84),Z618,Z618⟩,⟨(R u38 Z1880 38),(R Z6336 u85 85),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2990 u42 42),(R (R Z7421 u85 85) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3868⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5586,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u106 Z2170 106),Z6672,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3196,(R Z7662 u108 108),Z3196,Z3196⟩,Z4756⟩,⟨⟨(R Z1310 u18 18),Z5766,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2387 106),(R (R Z6891 u70 70) u74 74),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3357,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5115,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1394,Z5831,Z1394,Z1394⟩,⟨(R Z2503 u108 108),(R Z6963 u70 70),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3464⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5236 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6108 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),(R (R Z7107 u74 74) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3729⟩,⟨⟨Z691,Z5486,Z691,Z691⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6487 u118 118),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z3045 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4197 u84 84)⟩,⟨⟨(R u52 Z990 52),Z5650,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R Z2240 u108 108),(R Z6735 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7726 u94 94) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4808⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5144,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u76 Z1436 76),Z5868,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2537 113),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3543⟩,⟨⟨Z465,(R Z5262 u84 84),Z465,Z465⟩,⟨Z1797,(R (R Z6152 u74 74) u108 108),Z1797,Z1797⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7132 u74 74) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3767⟩,⟨⟨(R u15 Z739 15),Z5528,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2064 104),(R Z6551 u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3101,Z7608,Z3101,Z3101⟩,Z4416⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5704,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2328,(R Z6813 u108 108),Z2328,Z2328⟩,⟨(R u63 Z3268 63),(R Z7764 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4848⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5178,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1510,Z6015,Z1510,Z1510⟩,⟨(R u49 Z2610 49),(R (R Z7011 u70 70) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3617⟩,⟨⟨(R u79 Z551 79),(R Z5290 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1833,Z6272,Z1833,Z1833⟩,⟨(R u113 Z2953 113),Z7322,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩,⟨⟨(R u15 Z760 15),Z5563,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2102,(R Z6595 u118 118),Z2102,Z2102⟩,⟨(R u127 Z3152 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4628⟩,⟨⟨(R Z1287 u81 81),Z5744,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u38 Z2362 38),(R Z6846 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3300 127),(R (R Z7848 u108 108) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩,Z4879⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5217 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1619,(R Z6064 u70 70),Z1619,Z1619⟩,⟨(R u52 Z2670 52),(R (R Z7072 u74 74) u85 85),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3672⟩,⟨⟨(R u79 Z645 79),Z5420,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1917,Z6410,Z1917,Z1917⟩,⟨Z2998,(R Z7445 u85 85),Z2998,Z2998⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5598,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6688 u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3201,(R Z7683 u118 118),Z3201,Z3201⟩,Z4764⟩,⟨⟨(R u82 Z1329 82),Z5777,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6899 u70 70) u74 74) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3393,(R Z5069 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22555 ok22555)
