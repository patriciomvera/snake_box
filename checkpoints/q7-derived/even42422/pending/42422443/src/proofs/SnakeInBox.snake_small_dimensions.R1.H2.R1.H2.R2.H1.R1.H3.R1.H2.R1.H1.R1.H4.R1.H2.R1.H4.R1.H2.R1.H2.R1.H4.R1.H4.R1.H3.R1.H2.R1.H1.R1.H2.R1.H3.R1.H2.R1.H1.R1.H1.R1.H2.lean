import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29044 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116999919636250640) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 8264898035527627112476) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 108862657781796) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 107762072584212) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476885643) (lf 14631329882) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 9150539916047970631720) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164759) (lf 13288505439) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067180221) (lf 8707691956389057855526) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10403094675) (lf 1135020368882270286) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 136354475212896) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733455517) (lf 103363220308016) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178789) (lf 1062970465587003440) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280084) (lf 1008892084880637976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 9298122900026426048596) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 990868890009862156) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 1062970471492714588) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 119859854393368) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1116978477548535836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353743) (lf 105014501474342) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 828752495148138532) (lf 8121147495) (lf 8121147495))) (node (node (lf 79174300680324) (lf 1008913530592428078) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695688745) (lf 105565330604086) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885273) (lf 738667313829806092) (lf 8120885273) (lf 8120885273)) (node (lf 2023647) (lf 108864805879850) (lf 2023647) (lf 2023647))) (node (node (lf 10182981046450943836164) (lf 1080987066810892384) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023593) (lf 8265105211006091182126) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 101164197511224) (lf 1827031) (lf 1827031)) (node (lf 3506479) (lf 909824989048946738) (lf 3506479) (lf 3506479))) (node (node (lf 121508719730837) (lf 622616) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268019740704) (lf 81372987777044) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943787) (lf 909834886264209420) (lf 16040943787) (lf 16040943787)) (lf 3342691))) (node (node (node (lf 11074183301) (lf 1008913529384468508) (lf 11074183301) (lf 11074183301)) (node (lf 2751782949) (lf 102265856147496) (lf 2751782949) (lf 2751782949)) (node (lf 118211795902611) (lf 7785406512) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 882806693040685092) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 927843788759089210) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 123158187999296) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439179) (lf 828743704423890964) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 107764756480048) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 7084306408210998558736) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 9150539929242110165056) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 115462009585746) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 1062958376059502648) (lf 3522875) (lf 3522875))) (node (node (lf 1826977) (lf 864791188308672536) (lf 1826977) (lf 1826977)) (node (lf 116561454579844) (lf 666609717040283660) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957302051044) (lf 107762072027156) (lf 131957302051044) (lf 131957302051044)) (lf 3195253))) (node (node (node (lf 92918464454789) (lf 13087719478) (lf 92918464454789) (lf 92918464454789)) (node (lf 101166412497032) (lf 8264961092519480180776) (lf 101166412497032) (lf 101166412497032)) (node (lf 6241820693) (lf 13960249439) (lf 6241820693) (lf 6241820693)) (node (lf 16980599003) (lf 909817292467552292) (lf 16980599003) (lf 16980599003))) (node (node (lf 114908697043081) (lf 116561319460940) (lf 114908697043081) (lf 114908697043081)) (node (lf 103366442500244) (lf 138552290541646) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725718605901) (lf 909817293809729572) (lf 68725718605901) (lf 68725718605901)) (node (lf 3522833) (lf 13960265776) (lf 3522833) (lf 3522833))) (node (node (lf 12550643867) (lf 8264925050528321617936) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 1135024762163740748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 893029) (lf 882786900220477452) (lf 893029) (lf 893029)) (node (lf 3490125) (lf 945870283574231100) (lf 3490125) (lf 3490125))) (node (node (lf 4362346521) (lf 136347495530520) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233316286277107722) (lf 860278798225293332) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 936849887495389204) (lf 16040911023) (lf 16040911023)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 107214061027352) (lf 155659) (lf 155659)) (node (lf 1315073083908046852) (lf 10469605404) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912858300615) (lf 990882084351082532) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 114359142350868) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 16107044931) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 9150593959243499175976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951382) (lf 1062960569982378058) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105000063164) (lf 1062957275339915302) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14161207443) (lf 1117009268907638868) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 138555109113976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 13959757872) (lf 139103322218653) (lf 139103322218653)) (node (lf 3309861) (lf 108864805945394) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186389) (lf 864783491727163416) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 9150666041026793046100) (lf 516151) (lf 516151)) (node (lf 925737) (lf 882803392895139852) (lf 925737) (lf 925737)) (node (lf 3293533) (lf 1062960576022282314) (lf 3293533) (lf 3293533)))) (node (node (node (lf 7158066364012550996100) (lf 131954482479128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 8265105201110486532124) (lf 100616656707719) (lf 100616656707719)) (node (lf 131956429430990) (lf 105015306240048) (lf 131956429430990) (lf 131956429430990)) (node (lf 7986798647) (lf 909817289648767012) (lf 7986798647) (lf 7986798647))) (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 35737416572945) (lf 136351656640566) (lf 35737416572945) (lf 35737416572945)) (node (lf 991317) (lf 107761535877132) (lf 991317) (lf 991317)) (node (lf 1126035162746568894) (lf 114362498236458) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 14295408787) (lf 1135030262339436640) (lf 14295408787) (lf 14295408787)) (node (lf 11511308769138242289688) (lf 9298167915131978907694) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 123709890896033) (lf 114361826869308) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227955) (lf 7453331383668640809016) (lf 3227955) (lf 3227955))) (node (node (lf 8117414157133615939732) (lf 14630469656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 9127583792) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941613) (lf 107761535713292) (lf 1941613) (lf 1941613)) (lf 3178861))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 116559507521576) (lf 3288670245) (lf 3288670245)) (node (lf 8043744303020015894674) (lf 990889780932476978) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991289) (lf 8117396144929766834212) (lf 991289) (lf 991289))) (node (node (lf 13892968591) (lf 1080966176089964602) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 14227767372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 909808497716707348) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 945859281344233520) (lf 3318163) (lf 3318163))) (node (node (lf 14429642887) (lf 102264245534736) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 8855446067257749012544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 1062960571861532746) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 909828287583830072) (lf 3408193) (lf 3408193))) (node (node (lf 1826971) (lf 864793387331960856) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 846753702135431180) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 945837291111579668) (lf 1957999) (lf 1957999)) (lf 3342709))) (node (node (node (lf 92368171745412) (lf 13087801408) (lf 92368171745412) (lf 92368171745412)) (node (lf 90068884532267569981440010) (lf 864783492532666408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510330785941) (lf 129755526979692) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250203) (lf 1062939679798427684) (lf 16846250203) (lf 16846250203))) (node (node (lf 936828446616682632) (lf 123158389325900) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 1062939681140604964) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326229) (lf 13288505392) (lf 3326229) (lf 3326229))) (node (node (lf 12550627467) (lf 8855301925681393827856) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 1080987063388209228) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 8707601870102859120652) (lf 7315693605) (lf 7315693605)) (node (lf 3490127) (lf 8707854098070271393852) (lf 3490127) (lf 3490127))) (node (node (lf 6510092321) (lf 1117009263874179096) (lf 6510092321) (lf 6510092321)) (node (lf 129206509461643) (lf 108861584039956) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194609) (lf 882808890990231572) (lf 7584194609) (lf 7584194609)) (lf 89619861536784)))) (node (node (node (node (lf 1204357) (lf 105564055535640) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 123155772080156) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912858267791) (lf 860288695038050342) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 6789149506826970382372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887797105876965343236) (lf 16643981379) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 712789) (lf 129756331606111) (lf 712789) (lf 712789)) (node (lf 1056891) (lf 1062963872409681958) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 1080981571400237142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 8855301942174068244526) (lf 1515577) (lf 1515577)) (node (lf 1135028616763703452) (lf 107764086014002) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3162411) (lf 1062957276145221682) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730843) (lf 1008898681950502936) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 9150593984532266614870) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 7453313345080875483148) (lf 7315742795) (lf 7315742795)) (node (lf 3408225) (lf 990906280787542090) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 8855419025868775440412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131956429430928) (lf 13154902064) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130775) (lf 1062939679261065252) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723147) (lf 963877534855512118) (lf 5301723147) (lf 5301723147)) (node (lf 11215908654132681310224) (lf 123157785346106) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 794649) (lf 945832896689225740) (lf 794649) (lf 794649)) (node (lf 8658067521) (lf 114361155076144) (lf 8658067521) (lf 8658067521))) (node (node (lf 14295408773) (lf 1135043458626453624) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719529) (lf 1116992771199696950) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709957996704) (lf 13289160840) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424567) (lf 909834889216999480) (lf 3424567) (lf 3424567))) (node (node (lf 270363) (lf 16912449560) (lf 270363) (lf 270363)) (node (lf 614467) (lf 13288669279) (lf 614467) (lf 614467)) (node (lf 13429734148749317144652) (lf 114358605479948) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309933))) (node (node (node (lf 11208302727) (lf 864783498371137576) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 131952670539816) (lf 92919941079177) (lf 92919941079177)) (node (lf 1744981) (lf 107764756766780) (lf 1744981) (lf 1744981)) (node (lf 16712122552) (lf 8707709969688055742500) (lf 16712122552) (lf 16712122552))) (node (node (lf 1225005488064806924) (lf 954868685058244672) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12685041829) (lf 16643981388) (lf 12685041829) (lf 12685041829)) (node (lf 9224371956933029675162) (lf 747687707224096804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457287) (lf 13289160752) (lf 3457287) (lf 3457287))) (node (node (lf 3825410069) (lf 116557896908816) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 963886874261880908) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 13959757940) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 990893080876646456) (lf 3522881) (lf 3522881))) (node (node (lf 1826959) (lf 1008911876090232856) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 108861047169036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 891810592686751764) (lf 7449731119) (lf 7449731119)) (lf 3219847))) (node (node (node (lf 5033271307) (lf 1597516) (lf 5033271307) (lf 5033271307)) (node (lf 837765199679471754) (lf 927833887450169384) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960574963860) (lf 111063963525194) (lf 120960574963860) (lf 120960574963860)) (node (lf 2072701) (lf 828753594659766310) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 138551552344140) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 123159664394326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 105181121531399715726983244) (lf 107763280707622) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3490077) (lf 111058459639856) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 8855401004873196158992) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 8043735292514105196622) (lf 12953559227) (lf 12953559227)) (node (lf 15369543845) (lf 882798994848563212) (lf 15369543845) (lf 15369543845)) (node (lf 3277139) (lf 114362766884938) (lf 3277139) (lf 3277139))) (node (node (lf 12953329809) (lf 1117010363385823256) (lf 12953329809) (lf 12953329809)) (node (lf 1053955576127045770) (lf 990873288258060308) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507124990160) (lf 8707709960891962720276) (lf 132507124990160) (lf 132507124990160)) (lf 878297594512916496)))) (node (node (node (node (lf 1204359) (lf 113262784528408) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 9297942725255005323292) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 114362028441638) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724918087124272316500) (lf 8707610890496253411364) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321394720907) (lf 107214061273134) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 123156980039726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967255) (lf 1062970465587028060) (lf 8120967255) (lf 8120967255)) (node (lf 2056439) (lf 114360618188842) (lf 2056439) (lf 2056439))) (node (node (lf 46731190542357) (lf 1008926176385433690) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 1080959575597350958) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 1062947377721999410) (lf 778327) (lf 778327)) (node (lf 3309867) (lf 108863597477938) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 11677319192) (lf 103914654638221) (lf 103914654638221)) (node (lf 96716463925156082222497824) (lf 9150593986731289870426) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846266603) (lf 828739305035202572) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 129756331671660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 927848736091652124) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 9150666010240467468316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 115461539381296) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 7453286336677250744356) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 1116992774085738550) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 113262583201856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 738671711876317204) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 945857082320945200) (lf 8657969249) (lf 8657969249))) (node (node (lf 1677910023) (lf 1080943082922508304) (lf 1677910023) (lf 1677910023)) (node (lf 16711688377) (lf 954868679756578880) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 120959433506908) (lf 942183) (lf 942183)) (node (lf 3277113) (lf 1062957276547874872) (lf 3277113) (lf 3277113))) (node (node (lf 1319067) (lf 1008901980485435416) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 120955406639196) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 738671710534139924) (lf 139104396091627) (lf 139104396091627)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 11677319203) (lf 11208417415) (lf 11208417415)) (node (lf 101166412513444) (lf 783718699239850024) (lf 101166412513444) (lf 101166412513444)) (node (lf 64327672045651) (lf 13289160799) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 114362363969572) (lf 8389615675) (lf 8389615675))) (node (node (lf 79724190736521) (lf 1116998271643877440) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685090965) (lf 119860592590926) (lf 12685090965) (lf 12685090965)) (node (lf 53332555817037) (lf 828752500516913188) (lf 53332555817037) (lf 53332555817037)) (node (lf 3375377) (lf 120959433146416) (lf 3375377) (lf 3375377))) (node (node (lf 6107144219) (lf 131951059927056) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 1135023662652096588) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 129751499833452) (lf 1990819) (lf 1990819)) (node (lf 3260747) (lf 114362364166204) (lf 3260747) (lf 3260747))) (node (node (lf 2214830097) (lf 116553870311448) (lf 2214830097) (lf 2214830097)) (node (lf 58829174317131) (lf 990868890211549196) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194287) (lf 6936804515414115024916) (lf 16175194287) (lf 16175194287)) (lf 3539325))) (node (node (node (lf 11476770955) (lf 14228676692) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 1116985074618302504) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 115462009249874) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 6936777503711955402790) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570207763) (lf 1008919577168183374) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 131956025983066) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890978005) (lf 114360618909738) (lf 123709890978005) (lf 123709890978005)) (node (lf 3440927) (lf 13959594032) (lf 3440927) (lf 3440927))) (node (node (lf 51129237020685) (lf 10469212184) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 8855419053356566134862) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 108861046784012) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 129756332327020) (lf 3391835) (lf 3391835))) (node (node (lf 319523) (lf 1117015860944044056) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 105014366699556) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986913395) (lf 114362363838484) (lf 7986913395) (lf 7986913395)) (lf 963877532305375248))))) (node (node (node (node (node (lf 155653) (lf 107212852920344) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 1504262754990153802) (lf 909817291058266148) (lf 1504262754990153802) (lf 1504262754990153802)) (node (lf 7718199347) (lf 108861584211988) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 15033720928) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 9298113868637915480104) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 114362766057546) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067049149) (lf 828753598686363686) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12013707411) (lf 963886881576763476) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 138553498501216) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 13154451504) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195173) (lf 120954064437296) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 1134992876326060056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 8855419056655101018196) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1108016365720617126) (lf 1062926485121531916) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178845) (lf 120959433343068) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597579) (lf 123156241842200) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 7822347314543632957468) (lf 100617059377319) (lf 100617059377319)) (node (lf 123709085573265) (lf 107764958707754) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147479) (lf 846766893926055972) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771571798154) (lf 1116988376039227438) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737416622097) (lf 12214435894) (lf 35737416622097) (lf 35737416622097)) (node (lf 794709) (lf 747674513084563468) (lf 794709) (lf 794709)) (node (lf 2023615) (lf 909834888277475370) (lf 2023615) (lf 2023615))) (node (node (lf 10182981046451145187332) (lf 1080987068958376032) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524816023577) (lf 9150548926545760272430) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 107764757102652) (lf 1827023) (lf 1827023)) (node (lf 3211569) (lf 945870282903142450) (lf 3211569) (lf 3211569))) (node (node (lf 121508719730829) (lf 13825064984) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557171361) (lf 81372988039188) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846250187) (lf 114362363772940) (lf 16846250187) (lf 16846250187)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 1116999920441557020) (lf 13221666949) (lf 13221666949)) (node (lf 3288670247) (lf 105564391079976) (lf 3288670247) (lf 3288670247)) (node (lf 133605361361107) (lf 107764958773298) (lf 133605361361107) (lf 133605361361107)) (node (lf 991349) (lf 891813892295426084) (lf 991349) (lf 991349))) (node (node (lf 13892706443) (lf 963877535123947578) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 131954281152576) (lf 12550824083) (lf 12550824083)) (node (lf 138003542139091) (lf 846758102933405716) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260675) (lf 108864268107824) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 8855193839290336739344) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9298113881832055013440) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 129755660746860) (lf 1990885) (lf 1990885)) (node (lf 3178813) (lf 108864000131128) (lf 3178813) (lf 3178813))) (node (node (lf 1269911) (lf 100060658843672) (lf 1269911) (lf 1269911)) (node (lf 125357547602052) (lf 738667311078342668) (lf 125357547602052) (lf 125357547602052)) (node (lf 138554573168874) (lf 108861583654932) (lf 138554573168874) (lf 138554573168874)) (lf 3228021))) (node (node (node (lf 756683911430455428) (lf 12483584058) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 9150404808059149271080) (lf 1400875) (lf 1400875)) (node (lf 7852433429) (lf 115461875818578) (lf 7852433429) (lf 7852433429)) (node (lf 16980598971) (lf 945870281963618340) (lf 16980598971) (lf 16980598971))) (node (node (lf 114909770817677) (lf 117653516156963) (lf 114909770817677) (lf 114909770817677)) (node (lf 101167016476820) (lf 117661971955796) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398229021) (lf 114360216256548) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178773) (lf 115462009143344) (lf 3178773) (lf 3178773))) (node (node (lf 14698127515) (lf 8855220860888101011472) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1008926169741606988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 958565) (lf 666609718449569804) (lf 958565) (lf 958565)) (node (lf 3359055) (lf 990906279848017980) (lf 3359055) (lf 3359055))) (node (node (lf 6509830169) (lf 963886874261880856) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 105013292957716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 8117396136133673811988) (lf 16040714415) (lf 16040714415)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069458231330) (lf 116558702215196) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405666967755) (lf 1062939679261450276) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 8117513229723985657876) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 16107724912) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218744414351) (lf 9298167911833444024360) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 111058459811914) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104999932092) (lf 107763280543782) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 12013756563) (lf 981902379597906006) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 9150404811357684154414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 120955406614576) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326245) (lf 909834888814346290) (lf 3326245) (lf 3326245))) (node (node (lf 121506572230805) (lf 92364077334552) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 9298276022413756923988) (lf 516143) (lf 516143)) (node (lf 991273) (lf 6936804511016068513804) (lf 991273) (lf 991273)) (node (lf 3342685) (lf 129756332343404) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1089541) (lf 136350381572120) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 8855401011470265925660) (lf 127005875314855) (lf 127005875314855)) (node (lf 123159329751184) (lf 105015708942384) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986667575) (lf 114360215535652) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 864791194952532022) (lf 1140973575) (lf 1140973575)) (node (lf 62126769446953) (lf 105565599039546) (lf 62126769446953) (lf 62126769446953)) (node (lf 696345) (lf 108861047504908) (lf 696345) (lf 696345)) (node (lf 8658067577) (lf 1062963872678117418) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537312389) (lf 1117024659922944112) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 9298276001523035996206) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095056) (lf 990895281242079292) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277107) (lf 8117414170323392626744) (lf 3277107) (lf 3277107))) (node (node (lf 8117414157133615939724) (lf 15033171992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115624304800) (lf 13154902152) (lf 106115624304800) (lf 106115624304800)) (node (lf 68727060930637) (lf 909835985775837196) (lf 68727060930637) (lf 68727060930637)) (lf 3195245))) (node (node (node (lf 1179963994568507399) (lf 13087604776) (lf 1179963994568507399) (lf 1179963994568507399)) (node (lf 3825541157) (lf 117659019165736) (lf 3825541157) (lf 3825541157)) (node (lf 8929188018558074372242) (lf 107764958822456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2040054) (lf 8707691955289546227748) (lf 2040054) (lf 2040054))) (node (node (lf 7600842263877932630150) (lf 1116999922454822970) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685090995) (lf 14362001484) (lf 12685090995) (lf 12685090995)) (node (lf 120410684874907) (lf 990873291009523732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 990895278289027120) (lf 3326211) (lf 3326211))) (node (node (lf 14429905047) (lf 105562780467216) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 9150593972437638709312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 111059802161226) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 1062963873617641528) (lf 3440961) (lf 3440961))) (node (node (lf 1237135) (lf 1135009369000722456) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 107764958461964) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 990873288056373268) (lf 7584211023) (lf 7584211023)) (lf 3252619))) (node (node (node (lf 92368641532038) (lf 622627) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816082649227) (lf 7822284270745919422504) (lf 102816082649227) (lf 102816082649227)) (node (lf 117112149942421) (lf 129755526299743) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250171) (lf 765703199339659302) (lf 16846250171) (lf 16846250171))) (node (node (lf 936836693155233932) (lf 131954482479180) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772796967) (lf 136353669906516) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 90169081233444) (lf 53332555702301) (lf 53332555702301)) (node (lf 3424537) (lf 114362765885488) (lf 3424537) (lf 3424537))) (node (node (lf 14698111115) (lf 963849490866470928) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 1117015860944044108) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 738667312487628812) (lf 7852564517) (lf 7852564517)) (node (lf 3539279) (lf 1062952873937961020) (lf 3539279) (lf 3539279))) (node (node (lf 10805813393) (lf 1135023662652096536) (lf 10805813393) (lf 10805813393)) (node (lf 129207314768011) (lf 909808494965243924) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242032) (lf 891816090244972564) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 107212047581200)))) (node (node (node (node (lf 1335429) (lf 107215269134360) (lf 1335429) (lf 1335429)) (node (lf 11342749829) (lf 131951865233436) (lf 11342749829) (lf 11342749829)) (node (lf 131405666967695) (lf 860290894061338662) (lf 131405666967695) (lf 131405666967695)) (node (lf 112434676557187077582389332) (lf 6936723459416915230756) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887797112474236461066) (lf 16644595832) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 855780147877691534) (lf 11677564974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120885333) (lf 13959594079) (lf 8120885333) (lf 8120885333)) (node (lf 1056831) (lf 114360350310438) (lf 1056831) (lf 1056831))) (node (node (lf 1220629) (lf 1117010366271782998) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 954858784151928878) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232471708) (lf 909824990391124018) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195179) (lf 107764085850162) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 1080956277062172696) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 9298167937122211463254) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 936849886958518284) (lf 7315742763) (lf 7315742763)) (node (lf 3440993) (lf 1062960570519355466) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 13087506460) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 9150566931048665137180) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 13154115632) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 90167738499108) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239495) (lf 1008906383028650038) (lf 3154239495) (lf 3154239495)) (node (lf 11216124835161333678120) (lf 131953878499386) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120967193) (lf 990868892963012620) (lf 8120967193) (lf 8120967193)) (node (lf 8658034801) (lf 107764488011824) (lf 8658034801) (lf 8658034801))) (node (node (lf 954848892909928580) (lf 9663873040) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 9298113876334496874550) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 111063828856906) (lf 876645) (lf 876645)) (node (lf 3506487) (lf 114362364133432) (lf 3506487) (lf 3506487))) (node (node (lf 270351) (lf 864786790262095896) (lf 270351) (lf 270351)) (node (lf 680003) (lf 111059801989194) (lf 680003) (lf 680003)) (node (lf 13429788193594314408012) (lf 1062926485658894348) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342701))) (node (node (node (lf 13355786375) (lf 1008898686447255592) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 136350717116456) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241820755) (lf 114361826533436) (lf 6241820755) (lf 6241820755)) (node (lf 2039992) (lf 846766897684250660) (lf 2039992) (lf 2039992))) (node (node (lf 10035244966473436872716) (lf 963875884313002048) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12685041813) (lf 16912449612) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029609626) (lf 765702105733611556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 111063828348976) (lf 3244301) (lf 3244301))) (node (node (lf 10330428900450345598996) (lf 117657408552976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393259) (lf 1008922871206674508) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 115457848672338) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1062950674914705464) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627507527822) (lf 1080969471201902616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 909804096918732812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 7453286327881157722132) (lf 16175194347) (lf 16175194347)) (lf 3391869))) (node (node (node (lf 5033517067) (lf 13825761358) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 954855485617045544) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 117112082825364) (lf 111063962738762) (lf 117112082825364) (lf 117112082825364)) (node (lf 68727329366109) (lf 846767993437683750) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1543675923) (lf 954876383787122766) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 131955757547606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105180088500219139439820828) (lf 93467615559722) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3522845) (lf 115462680231984) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 9298122862643030704144) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472891) (lf 8855392031758801862734) (lf 139101174472891) (lf 139101174472891)) (node (lf 129757741613220) (lf 828739301008605196) (lf 129757741613220) (lf 129757741613220)) (node (lf 3293523) (lf 990902981850005578) (lf 3293523) (lf 3293523))) (node (node (lf 15100813457) (lf 1135024762163740696) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173196812426) (lf 1062930883168428052) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175186128) (lf 846758101591228436) (lf 16175186128) (lf 16175186128)) (lf 819744752043212816)))) (node (node (node (node (lf 1335431) (lf 116561319460888) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 945860936248999974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798484) (lf 747687705881919524) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321394720901) (lf 927848737299611694) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 131953073193006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510272537) (lf 120954064461916) (lf 6510272537) (lf 6510272537)) (node (lf 2056431) (lf 6936777505910978658346) (lf 2056431) (lf 2056431))) (node (node (lf 10182728842672787832836) (lf 1117012567442522202) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136297) (lf 1116988373153185838) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 97865662627890) (lf 778319) (lf 778319)) (node (lf 3326251) (lf 936859785113452594) (lf 3326251) (lf 3326251))) (node (node (lf 121506840682637) (lf 12214255640) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241712) (lf 9298167939321234718810) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906726091) (lf 882808890453360652) (lf 15906726091) (lf 15906726091)) (node (lf 3539297) (lf 990907374527807570) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 954870333855924252) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 9298275991627431346204) (lf 1384489) (lf 1384489)) (node (lf 102158438020455122562727954) (lf 120959097602096) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 936846590034198564) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 1116999922186387510) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 116561118134336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104575551798932480008470554) (lf 765693309640589332) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8657969217) (lf 990893079265738800) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691192343) (lf 85771570872336) (lf 3691192343) (lf 3691192343)) (node (lf 16711622825) (lf 963875879145537600) (lf 16711622825) (lf 16711622825)) (node (lf 942187) (lf 129755526529132) (lf 942187) (lf 942187)) (node (lf 3359035) (lf 107764488503352) (lf 3359035) (lf 3359035))) (node (node (lf 1319063) (lf 1080959575597105176) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 129751499767903) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 747678909788897300) (lf 139104396091621) (lf 139104396091621)) (lf 3506545))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (node (lf 92919873962120) (lf 8855220874082240544808) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132995624981) (lf 111063829307466) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 1062957275205697572) (lf 8255135803) (lf 8255135803))) (node (node (lf 114908697059469) (lf 1116999922857476160) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416491669) (lf 123159127523406) (lf 12416491669) (lf 12416491669)) (node (lf 68725987057755) (lf 846766899026427940) (lf 68725987057755) (lf 68725987057755)) (node (lf 3408145) (lf 129755526299696) (lf 3408145) (lf 3408145))) (node (node (lf 6107389979) (lf 136349106503696) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 1008923970718318668) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1597603) (lf 666609713886167052) (lf 1597603) (lf 1597603)) (node (lf 3293515) (lf 990899682778251324) (lf 3293515) (lf 3293515))) (node (node (lf 4362346525) (lf 117653516156952) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 1062926485121916940) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943823) (lf 882806691966943252) (lf 16040943823) (lf 16040943823)) (lf 3359103))) (node (node (node (lf 13624254603) (lf 14362632278) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8265069178910537269288) (lf 1433647) (lf 1433647)) (node (lf 5839151127) (lf 120959567388764) (lf 5839151127) (lf 5839151127)) (node (lf 114852675792889672658288700) (lf 882803394639970342) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570256915) (lf 1008919579315667022) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 136354072559706) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 93467616116778) (lf 139103322218715) (lf 139103322218715)) (node (lf 3473695) (lf 990907372917112880) (lf 3473695) (lf 3473695))) (node (node (lf 51131384569877) (lf 837755296490422296) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559197) (lf 8043744303011894837332) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 909804095509233676) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 990907379896516690) (lf 3440987) (lf 3440987))) (node (node (lf 352291) (lf 1135030259721961496) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 860288694903832612) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 945863683820109844) (lf 7852679251) (lf 7852679251)) (lf 1008895936393117712))))) (node (node (node (node (node (lf 286725) (lf 1335320) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 102265050841116) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 114360215920676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 909808496374530068) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 8265105207707556298792) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108007568553951430) (lf 945866978798223434) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104127525053) (lf 7453331373773036159014) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161191059) (lf 981901280086278228) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 136355548954736) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218709) (lf 13288669232) (lf 139103322218709) (lf 139103322218709)) (node (lf 3227941) (lf 129750157590576) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736230924) (lf 11274616856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 9150566961834990714964) (lf 532543) (lf 532543)) (node (lf 991345) (lf 76973598965772) (lf 991345) (lf 991345)) (node (lf 3244381) (lf 129755526365292) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1335443) (lf 123158389325848) (lf 1335443) (lf 1335443)) (node (lf 96218610196615) (lf 9150539909450900865052) (lf 96218610196615) (lf 96218610196615)) (node (lf 132505178595473) (lf 107763548807210) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147447) (lf 107763145768996) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771370446980) (lf 1116999921649516590) (lf 85771370446980) (lf 85771370446980)) (node (lf 62126769446959) (lf 123157516910646) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967253) (lf 76974941143052) (lf 8120967253) (lf 8120967253)) (node (lf 1958111) (lf 114362364018730) (lf 1958111) (lf 1958111))) (node (node (lf 10537312403) (lf 1117015863829921888) (lf 10537312403) (lf 10537312403)) (node (lf 66524279021593) (lf 8855446057362144362542) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 108864268730428) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 990906279176929330) (lf 3244337) (lf 3244337))) (node (node (lf 6936696433977169445004) (lf 14227767320) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869299194305118368) (lf 90169081061412) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846250155) (lf 990899679557025804) (lf 16846250155) (lf 16846250155)) (lf 3228009))) (node (node (node (lf 13221798021) (lf 1134996726765027356) (lf 13221798021) (lf 13221798021)) (node (lf 3825541159) (lf 11274911784) (lf 3825541159) (lf 3825541159)) (node (lf 120410819158163) (lf 107764085678130) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121131065) (lf 7453313358275015016484) (lf 8121131065) (lf 8121131065))) (node (node (lf 11745222791) (lf 1008908582051905594) (lf 11745222791) (lf 11745222791)) (node (lf 16308986035) (lf 136352327729216) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439131) (lf 107762072748052) (lf 121510733439131) (lf 121510733439131)) (node (lf 3285391) (lf 909830483788398640) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 95667175669776) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 8265105220901695832128) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 13288669300) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 7748542339243313807416) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 1008906378532012056) (lf 1269903) (lf 1269903)) (node (lf 1026937276495052932) (lf 860278797688422412) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554371817700) (lf 909808493555744788) (lf 138554371817700) (lf 138554371817700)) (lf 3277173))) (node (node (node (lf 79174032212100) (lf 13087752250) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 7822257249148155150376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045589) (lf 115461875032146) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 1062963872275464228) (lf 16846315739) (lf 16846315739))) (node (node (lf 114909770817673) (lf 117660831105100) (lf 114909770817673) (lf 114909770817673)) (node (lf 103366039732372) (lf 119860995244116) (lf 103366039732372) (lf 103366039732372)) (node (lf 68725718605853) (lf 945846090828759076) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277077) (lf 120959567364144) (lf 3277077) (lf 3277077))) (node (node (lf 12550627475) (lf 9297942718657935556624) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1117012562409111628) (lf 1548349) (lf 1548349)) (node (lf 827429) (lf 738667307924226060) (lf 827429) (lf 827429)) (node (lf 3408207) (lf 1062963873886076988) (lf 3408207) (lf 3408207))) (node (node (lf 4362346513) (lf 981901273039798296) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 107764958527508) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 8707691946493453205524) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 107214597963800) (lf 1106053) (lf 1106053)) (node (lf 10773348921001831055364) (lf 117658213859356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 105014500917286) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 1062930883705405460) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143932939) (lf 16643981347) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971431) (lf 100067235512366) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 115462680338514) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548160517701820) (lf 114362498203686) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14161240211) (lf 1008923975214694486) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 864786791067549742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008927827197329564) (lf 129751499767856) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162407) (lf 114362364084274) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186381) (lf 954855485616750616) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581247) (lf 9298140915524447191126) (lf 1581247) (lf 1581247)) (node (lf 13282196226605658701864) (lf 882806691430072332) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3318163) (lf 1062964974068793426) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 136352529055768) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 9298122869240100470812) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955422773392) (lf 105015977410608) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130803) (lf 945846087204601892) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 878307492667850806) (lf 3154255887) (lf 3154255887)) (node (lf 62125695639569) (lf 12482871354) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120868889) (lf 909804099670196236) (lf 8120868889) (lf 8120868889)) (node (lf 8658067569) (lf 846774590507466800) (lf 8658067569) (lf 8658067569))) (node (node (lf 117108525670533) (lf 1117024662070427760) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639145) (lf 9150449851752004452406) (lf 12416639145) (lf 12416639145)) (node (lf 123709958095008) (lf 1062952875280138300) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326259) (lf 8707709980683172020280) (lf 3326259) (lf 3326259))) (node (node (lf 8117414155484147122316) (lf 16107044888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115624272032) (lf 13154451551) (lf 106115624272032) (lf 106115624272032)) (node (lf 110016824881924623630630988) (lf 114362497990668) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3244397))) (node (node (node (lf 9597689991) (lf 819747502097350696) (lf 9597689991) (lf 9597689991)) (node (lf 3825606697) (lf 119858042454056) (lf 3825606697) (lf 3825606697)) (node (lf 8929206032956583854226) (lf 990893079467360312) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712122552) (lf 828752499174735908) (lf 16712122552) (lf 16712122552))) (node (node (lf 1187857) (lf 105564055633984) (lf 1187857) (lf 1187857)) (node (lf 12416606373) (lf 15033172044) (lf 12416606373) (lf 12416606373)) (node (lf 9224371956933029675210) (lf 1062930885047582740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408135) (lf 1062952873400696880) (lf 3408135) (lf 3408135))) (node (node (lf 963870385950048390) (lf 9664299024) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 9298276011418640646208) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 120960238813276) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 114361558270008) (lf 3473729) (lf 3473729))) (node (node (lf 1564823) (lf 105558217064472) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 107761535541260) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 1062930883168043028) (lf 7584210991) (lf 7584210991)) (lf 3449251))) (node (node (node (lf 92368641532036) (lf 1335372) (lf 92368641532036) (lf 92368641532036)) (node (lf 129205167055019) (lf 8855301938875533361192) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330671253) (lf 13154902132) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846119099) (lf 6936741474914936373286) (lf 16846119099) (lf 16846119099))) (node (node (lf 936836693155233928) (lf 136352529055820) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 30239992635415) (lf 138552693194836) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 91268592304166) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375389) (lf 945866977925742640) (lf 3375389) (lf 3375389))) (node (node (lf 14698373275) (lf 7822347307946563190800) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 1135030259721961548) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 6936723446222775697420) (lf 15906676933) (lf 15906676933)) (node (lf 3162451) (lf 111063963566154) (lf 3162451) (lf 3162451))) (node (node (lf 12953329821) (lf 1008923970718318616) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173398212802) (lf 114359142178836) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192107217) (lf 7453331363877431509012) (lf 132507192107217) (lf 132507192107217)) (lf 10939924496)))) (node (node (node (node (lf 1597573) (lf 10939367448) (lf 1597573) (lf 1597573)) (node (lf 15369314469) (lf 136349911810076) (lf 15369314469) (lf 15369314469)) (node (lf 131405532717255) (lf 107764958674982) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 882796797435887652) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887797112474035109892) (lf 16912769148) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176664260774) (lf 113261375242286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167513) (lf 990907373118521426) (lf 5839167513) (lf 5839167513)) (node (lf 1007727) (lf 846770192460939306) (lf 1007727) (lf 1007727))) (node (node (lf 15944596496403) (lf 1117010368419266646) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 963865983540887598) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 945853787410153522) (lf 794719) (lf 794719)) (node (lf 3244331) (lf 945864785345003570) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638229) (lf 1116985074618007576) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 9150666042126304673878) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 7748461250260765179916) (lf 7181262891) (lf 7181262891)) (node (lf 3473761) (lf 1062970472298020956) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 107212853313564) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 9150593952646429409308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020456222141603906) (lf 13959159856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 882803394505752612) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723143) (lf 1008913531129298998) (lf 5301723143) (lf 5301723143)) (node (lf 11216124826914795094032) (lf 136351925076026) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 991257) (lf 1062926487001071628) (lf 991257) (lf 991257)) (node (lf 8658034785) (lf 909828284765110320) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237015) (lf 783705503086870544) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 9150449853951027707962) (lf 136901614297257) (lf 136901614297257)) (node (lf 942181) (lf 13960249480) (lf 942181) (lf 942181)) (node (lf 3522871) (lf 945863686236028984) (lf 3522871) (lf 3522871))) (node (node (lf 221199) (lf 95662612267032) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 13959757919) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590604) (lf 738671705970737172) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 1080956280485314600) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 138549740404776) (lf 101716168319113) (lf 101716168319113)) (node (lf 7852433491) (lf 990895278490615868) (lf 7852433491) (lf 7852433491)) (node (lf 2056315) (lf 108864805830692) (lf 2056315) (lf 2056315))) (node (node (lf 1225005489071464462) (lf 981890282822516800) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 12013838485) (lf 116562057658446) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956382669815962) (lf 90169080676388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 13960249392) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 119856431841296) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1080980466318344268) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 1062970467466182748) (lf 1925283) (lf 1925283)) (node (lf 3162443) (lf 108864806027324) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 1116998268757737496) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 114358605307916) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 936846588960456724) (lf 16175194343) (lf 16175194343)) (lf 3416479))) (node (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 963862685006004264) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 990909030104334484) (lf 13960265919) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366077) (lf 114360349753382) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1812111379) (lf 963883583041880142) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 136353804124246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 105181121531399715726983196) (lf 107763549143082) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3359007) (lf 120960238452784) (lf 3359007) (lf 3359007))) (node (node (lf 18143888187405) (lf 8855419019271705673744) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 9298113889528636407886) (lf 12685107357) (lf 12685107357)) (node (lf 974951) (lf 846753699786522636) (lf 974951) (lf 974951)) (node (lf 3342675) (lf 1062960575888064586) (lf 3342675) (lf 3342675))) (node (node (lf 15101075617) (lf 1008926169741606936) (lf 15101075617) (lf 15101075617)) (node (lf 59929625469003) (lf 860278799299035172) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175169744) (lf 108864805699604) (lf 16175169744) (lf 16175169744)) (lf 878301992559493136)))) (node (node (node (node (lf 1597575) (lf 117658683621400) (lf 1597575) (lf 1597575)) (node (lf 56628003266567) (lf 9150449837458353291292) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125265038) (lf 990896932522786854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250566740) (lf 8707628904894762926116) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 702640716170477700) (lf 963877534318641198) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 136351119769646) (lf 35737416622121) (lf 35737416622121)) (node (lf 991319) (lf 129750157590623) (lf 991319) (lf 991319)) (node (lf 2056383) (lf 882803394908405802) (lf 2056383) (lf 2056383))) (node (node (lf 10182981046451145187346) (lf 1135026963804553306) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279136281) (lf 1135002771931103278) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 107764488667192) (lf 1843423) (lf 1843423)) (node (lf 3359023) (lf 7748542335944778924082) (lf 3359023) (lf 3359023))) (node (node (lf 103914386137229) (lf 12482723864) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 9150666047623862812768) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 936852085981806604) (lf 15906726059) (lf 15906726059)) (node (lf 3162467) (lf 1062964968565866578) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074117765) (lf 963877533110681628) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 95668786282536) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410953392339) (lf 129749620613168) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 8707664933691781955620) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 1135007172595253302) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 117660629778496) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 81372987654164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657838145) (lf 1062950674377408560) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838675991) (lf 92368640737296) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184553) (lf 1080969471202000960) (lf 136902151184553) (lf 136902151184553)) (node (lf 106994141370981130044981282) (lf 13154451572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 114362498351160) (lf 3391803) (lf 3391803))) (node (node (lf 1319055) (lf 1116988373152940056) (lf 1319055) (lf 1319055)) (node (lf 125908377182341) (lf 9127755839) (lf 125908377182341) (lf 125908377182341)) (node (lf 1135039063399416036) (lf 828743699055116308) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539313))) (node (node (node (lf 13356032135) (lf 11677491246) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 7084369471799921393704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135158293) (lf 111063828521034) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 107763146326052) (lf 16980599027) (lf 16980599027))) (node (node (lf 114908697059465) (lf 1135012670153392192) (lf 114908697059465) (lf 114908697059465)) (node (lf 12684927125) (lf 131955220676686) (lf 12684927125) (lf 12684927125)) (node (lf 53332555816989) (lf 107763146489892) (lf 53332555816989) (lf 53332555816989)) (node (lf 3457297) (lf 13154287664) (lf 3457297) (lf 3457297))) (node (node (lf 10537361555) (lf 138548129792016) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 1080981565829988428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 6789068428839538032652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342667) (lf 1062957276816310332) (lf 3342667) (lf 3342667))) (node (node (lf 6509830173) (lf 123151745384472) (lf 6509830173) (lf 6509830173)) (node (lf 99739700883462732043010058) (lf 76973599350796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 891813891221684244) (lf 16040943791) (lf 16040943791)) (lf 3383707))) (node (node (node (lf 11476787339) (lf 14362894422) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 7896161319033439420456) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116164807) (lf 129755661197420) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 7453313359374526644262) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570453523) (lf 1117005970372755534) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 138553095848026) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 97865662087216) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490079) (lf 1062964968028782640) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569869) (lf 864776894657298456) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980123837) (lf 8265105231896812109908) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 114358604922892) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 1062964973934575698) (lf 3473755) (lf 3473755))) (node (node (lf 417827) (lf 1117024657037197336) (lf 417827) (lf 417827)) (node (lf 12249124504285601153036) (lf 107764958658596) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679219) (lf 990899680093896724) (lf 7852679219) (lf 7852679219)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 548869) (lf 1597464) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 1504262754990153742) (lf 945846088077295652) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 16577880243) (lf 1062963871201722388) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 9150548923247225389096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 999917328870719638) (lf 990902975072010314) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105000063196) (lf 114362363985958) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12013723795) (lf 1008922877850550356) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 138554572243056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890928797) (lf 111059801817136) (lf 123709890928797) (lf 123709890928797)) (node (lf 3260709) (lf 882806693980209202) (lf 3260709) (lf 3260709))) (node (node (lf 86322065875085) (lf 819747494782369816) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 9150593983432754987092) (lf 516155) (lf 516155)) (node (lf 8121098281) (lf 6936777489418304241676) (lf 8121098281) (lf 8121098281)) (node (lf 3277149) (lf 945866985710436426) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1597587) (lf 131952334995480) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 8043744272225569259548) (lf 127005338443943) (lf 127005338443943)) (node (lf 132506252353681) (lf 114360618573866) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798679) (lf 108862657396772) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771571798148) (lf 1135014320159031342) (lf 85771571798148) (lf 85771571798148)) (node (lf 62125695688721) (lf 131953610063926) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510256153) (lf 846753704886894604) (lf 6510256153) (lf 6510256153)) (node (lf 1958079) (lf 1062957275608350762) (lf 1958079) (lf 1958079))) (node (node (lf 117108525670547) (lf 1117015865977405536) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511308765289750265880) (lf 9150593962542034059310) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12987084341976450695200) (lf 909830487949262908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162419) (lf 114361155616818) (lf 3162419) (lf 3162419))) (node (node (lf 8117288054694580748428) (lf 14362001432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115624304824) (lf 105014501638182) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772246187) (lf 1062957273595084812) (lf 15772246187) (lf 15772246187)) (lf 3260777))) (node (node (node (lf 7231862348606289805445) (lf 11275624488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061861) (lf 113260972589096) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056162730178) (lf 114361155444786) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121131065) (lf 936849888569131044) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892706439) (lf 1008913531397734458) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 138551351017536) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 108861584375828) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 114361826246704) (lf 3293443) (lf 3293443))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 9150548936441364922432) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 990902977823473738) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 8117477220718175928376) (lf 3375425) (lf 3375425))) (node (node (lf 1564827) (lf 1116992771199516696) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 105012756086796) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168868) (lf 114359141793812) (lf 138554573168868) (lf 138554573168868)) (lf 3309941))) (node (node (node (lf 756683911430455428) (lf 12886237248) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 8264979106917989695528) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510330785989) (lf 120959433171036) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315707) (lf 114360216092708) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 119859854393420) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103366442385556) (lf 123159530176596) (lf 103366442385556) (lf 103366442385556)) (node (lf 53332555767885) (lf 990882087102545956) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293461) (lf 129755660517424) (lf 3293461) (lf 3293461))) (node (node (lf 14698111123) (lf 8265006115321614434320) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 1135026961187029068) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 6789140486433576091660) (lf 7852630117) (lf 7852630117)) (node (lf 3457359) (lf 114361826705468) (lf 3457359) (lf 3457359))) (node (node (lf 6509830161) (lf 1008922871206674456) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 107762072412180) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 828743703081713684) (lf 1974385) (lf 1974385)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 107214866432024) (lf 1138821) (lf 1138821)) (node (lf 10773348921001831055364) (lf 119857237147676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967751) (lf 860285396503117862) (lf 131405666967751) (lf 131405666967751)) (node (lf 1126035163082014898) (lf 747687701318516772) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 42333143965709) (lf 16644333688) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 102266258800686) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510272597) (lf 120960238477404) (lf 6510272597) (lf 6510272597)) (node (lf 139104060407996) (lf 945870282097836070) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 14161436819) (lf 1008923977362178134) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8265006131814288850990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 9127755824) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211559) (lf 945863685833375794) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 963862685005709336) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 8855446079352376918102) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 891813890684813324) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 129755660583020) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 138551552344088) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 8265123215508996046876) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898670224) (lf 103360468844592) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130791) (lf 990882084149395492) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 927841589735833654) (lf 5301739535) (lf 5301739535)) (node (lf 62126769446929) (lf 116560715481146) (lf 62126769446929) (lf 62126769446929)) (node (lf 991329) (lf 114358605643788) (lf 991329) (lf 991329)) (node (lf 8658067553) (lf 107764085309488) (lf 8658067553) (lf 8658067553))) (node (node (lf 14295474325) (lf 1135039058432458864) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 954863182198439990) (lf 16711622839) (lf 16711622839)) (node (lf 1013431976714698912) (lf 103363220766780) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359031) (lf 108864805994552) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615890572) (lf 16643981336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 13289119880) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 1062958373106712588) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260781))) (node (node (node (lf 10134560903) (lf 837761900606865448) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335525) (lf 123156577386536) (lf 101716168335525) (lf 101716168335525)) (node (lf 8929206034056095482002) (lf 107764958855228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712122552) (lf 936852087592419364) (lf 16712122552) (lf 16712122552))) (node (node (lf 1224996691971784716) (lf 927847087293972544) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12416606357) (lf 16107044940) (lf 12416606357) (lf 12416606357)) (node (lf 8191345281055680184474) (lf 81372988211220) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3424519) (lf 103361878130736) (lf 3424519) (lf 3424519))) (node (node (lf 1677910037) (lf 113259361976336) (lf 1677910037) (lf 1677910037)) (node (lf 138001394393267) (lf 954876376337989708) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 129756331835500) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 8707809059874974351416) (lf 3506497) (lf 3506497))) (node (node (lf 1564815) (lf 963875879145439256) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 108864470089740) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 81371645476884) (lf 7449927727) (lf 7449927727)) (lf 3187075))) (node (node (node (lf 2885787659) (lf 622659) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 9150449844055423057960) (lf 129205167022219) (lf 129205167022219)) (node (lf 120960574963908) (lf 13154287711) (lf 120960574963908) (lf 120960574963908)) (node (lf 9298289549712696230074) (lf 801731996492890150) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 936836693155217544) (lf 138549404860492) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424633258023) (lf 119861129461846) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718491165) (lf 828753600028540966) (lf 68725718491165) (lf 68725718491165)) (node (lf 3391773) (lf 990902974870536240) (lf 3391773) (lf 3391773))) (node (node (lf 8043618171440365453450) (lf 8265105194513416765456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1423205656064114716) (lf 1117024657037197388) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15906676901) (lf 765688905688498188) (lf 15906676901) (lf 15906676901)) (node (lf 3227987) (lf 13960265924) (lf 3227987) (lf 3227987))) (node (node (lf 15100813469) (lf 1080981565829988376) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 945837291984273428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175186156) (lf 936852086518677524) (lf 16175186156) (lf 16175186156)) (lf 13087408144)))) (node (node (node (node (lf 1138823) (lf 13086851096) (lf 1138823) (lf 1138823)) (node (lf 1026913085091496068) (lf 138548935098396) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297862) (lf 107763280371750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936103172250681428) (lf 936839992964333604) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9887797112474236461060) (lf 16913031292) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1071961176664260750) (lf 116559910174766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794711) (lf 1062964968028889170) (lf 794711) (lf 794711)) (node (lf 115457138689183988937637950) (lf 107763548422186) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944596496389) (lf 1135024766928781398) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023607) (lf 1008901980485681198) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 990889783683940402) (lf 778331) (lf 778331)) (node (lf 3260715) (lf 990900781618790450) (lf 3260715) (lf 3260715))) (node (node (lf 121506840682645) (lf 1134999473395925016) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222010417) (lf 8855446081551400173658) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040960235) (lf 8117396131735627300876) (lf 16040960235) (lf 16040960235)) (node (lf 3490145) (lf 120960238649436) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 927831143905607708) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 9298167905236374257692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102157552558725185994768402) (lf 13959422000) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880247) (lf 891810593760493604) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 1080963977066709046) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 12885524544) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 76974941700108) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 114361557778480) (lf 8658034753) (lf 8658034753))) (node (node (lf 1677910035) (lf 864770297587499024) (lf 1677910035) (lf 1677910035)) (node (lf 12953526441) (lf 9298276008120105762874) (lf 12953526441) (lf 12953526441)) (node (lf 876647) (lf 115461875368018) (lf 876647) (lf 876647)) (node (lf 3211577) (lf 990899682509815864) (lf 3211577) (lf 3211577))) (node (node (lf 86441664369572614215221262) (lf 963865983540641816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 115457848500306) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358860) (lf 8707601874500905631764) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3457393))) (node (node (node (lf 13355835527) (lf 1134999476013858856) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 7084333443002902364200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5704933397) (lf 13289160895) (lf 5704933397) (lf 5704933397)) (node (lf 8389615707) (lf 909834887874822180) (lf 8389615707) (lf 8389615707))) (node (node (lf 1225005489071464460) (lf 1008911880586788928) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 12685090981) (lf 117661569302606) (lf 12685090981) (lf 12685090981)) (node (lf 1810525) (lf 801730902752641060) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 115461874925616) (lf 3326221) (lf 3326221))) (node (node (lf 3959660571) (lf 123154966773776) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 1117009263874179148) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 120955406811228) (lf 1990851) (lf 1990851)) (node (lf 3244363) (lf 909834889485434940) (lf 3244363) (lf 3244363))) (node (node (lf 2214830105) (lf 1135012667535654936) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 945832893937762316) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 801722105317441556) (lf 16175194319) (lf 16175194319)) (lf 3506557))) (node (node (node (lf 10403029131) (lf 14228414548) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 1080956277062467624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960574849172) (lf 13960265823) (lf 120960574849172) (lf 120960574849172)) (node (lf 68727329235005) (lf 91267250126886) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 981897979403911246) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730988573316399126) (lf 123159932829786) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 105181121531399715324264476) (lf 108863060770858) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 3408159) (lf 129756331606064) (lf 3408159) (lf 3408159))) (node (node (lf 33537050976269) (lf 8855446040869469945872) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 8043744299713359953998) (lf 16980091067) (lf 16980091067)) (node (lf 843815) (lf 107761535156236) (lf 843815) (lf 843815)) (node (lf 3359067) (lf 111063828693066) (lf 3359067) (lf 3359067))) (node (node (lf 303139) (lf 1080987063388209176) (lf 303139) (lf 303139)) (node (lf 51132458688525) (lf 765702102982148132) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 909834886801080340) (lf 1990771) (lf 1990771)) (lf 837759150552727568)))) (node (node (node (node (lf 1204363) (lf 117660831105048) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 1008892084881031196) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092016033906830) (lf 1062954526560845862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 801730896981262372) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 981891932828155950) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189333009) (lf 138550143057966) (lf 26941189333009) (lf 26941189333009)) (node (lf 712729) (lf 666609719791747084) (lf 712729) (lf 712729)) (node (lf 2023663) (lf 7453331375972059414570) (lf 2023663) (lf 2023663))) (node (node (lf 10182981044251920580612) (lf 1135026965952036954) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953443865) (lf 9150539919346505515054) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 1062950676256882744) (lf 1827035) (lf 1827035)) (node (lf 3457327) (lf 8117477217419641045042) (lf 3457327) (lf 3457327))) (node (node (lf 121506572181645) (lf 12885426200) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288176160) (lf 76974941528076) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943819) (lf 108864805634060) (lf 16040943819) (lf 16040943819)) (node (lf 3260771) (lf 1062970466124005468) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221601413) (lf 981891931620196380) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 100066832859176) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092925651) (lf 12818743344) (lf 133605092925651) (lf 133605092925651)) (node (lf 9150697582724241866934) (lf 6936804524210208047140) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 864793393975787578) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 119859653066816) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 801722106659618836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 101162854842416) (lf 3162371) (lf 3162371))) (node (node (lf 5838659591) (lf 6420223621556246741008) (lf 5838659591) (lf 5838659591)) (node (lf 1116998273120780456) (lf 1116998268757835840) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892581) (lf 111063963074634) (lf 1892581) (lf 1892581)) (node (lf 3506491) (lf 945864785747656760) (lf 3506491) (lf 3506491))) (node (node (lf 1564833) (lf 1135002771930857496) (lf 1564833) (lf 1564833)) (node (lf 125358554259650) (lf 9127755871) (lf 125358554259650) (lf 125358554259650)) (node (lf 1135039063399416036) (lf 846758097833033748) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178869))) (node (node (node (lf 92918464454791) (lf 12215148598) (lf 92918464454791) (lf 92918464454791)) (node (lf 101166412513416) (lf 819747496258879528) (lf 101166412513416) (lf 101166412513416)) (node (lf 7852499029) (lf 13960249535) (lf 7852499029) (lf 7852499029)) (node (lf 16980599019) (lf 1062958374717325348) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520417976457) (lf 113262784528460) (lf 88520417976457) (lf 88520417976457)) (node (lf 103366442500260) (lf 136353267253326) (lf 103366442500260) (lf 103366442500260)) (node (lf 51133398294605) (lf 108862658117668) (lf 51133398294605) (lf 51133398294605)) (node (lf 3490065) (lf 111063962566704) (lf 3490065) (lf 3490065))) (node (node (lf 10537361547) (lf 7084333429808762830864) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1117010363385823308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 6936642381429482881036) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 1062958376327938108) (lf 3391821) (lf 3391821))) (node (node (lf 2214797329) (lf 131948912148504) (lf 2214797329) (lf 2214797329)) (node (lf 99740291179273090748661770) (lf 738671709124853780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 7453313349478921994260) (lf 16040911055) (lf 16040911055)) (lf 3408255))) (node (node (node (lf 13624270987) (lf 14631067738) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 8265096200508301541416) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 129755660517471) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180253) (lf 8117396146029278461990) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10134659219) (lf 1135020366734786638) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 131956428636256) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766869) (lf 101164197019696) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522847) (lf 115456506216496) (lf 3522847) (lf 3522847))) (node (node (lf 85837127537679366701088780) (lf 963856087935844376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 9150548947436481200212) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781927) (lf 945832893065068556) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 115461875204178) (lf 3490139) (lf 3490139))) (node (node (lf 1351843) (lf 92369446043676) (lf 1351843) (lf 1351843)) (node (lf 1495254456089550860) (lf 107763146154020) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 7986896947) (lf 1062957274131955732) (lf 7986896947) (lf 7986896947)) (lf 1116982327450206224))))))
set_option maxRecDepth 524288 in
private def p29044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ee214ac39305290a6e1c9829a883f148c20f4271840609c213ac20304e909ce1018272899b147c26643c1876a0f021e2c3b507890efe1da83be87df0ee41f743ed87720fb220cc5230831105e2918416883b148c20e430987220c22186c39106190c3e1c8830e888f0eec2234363871e0d8a1aec38f06b90d6e1c7835a846f080411b4233840208ca11cc201047109de1018276889f0eec227444987761122118c20104610f461db83d0891b1484246448b8a42122a244c52109110c1e1c8830686170e4418542c9840a0b2213cc20304f10f4e1db83d2879f0edc1e743cb876e0f2a1e6c3b707990fc61dc83f087e70ee41f9444d87761132242c5210909121e2908486874f0e341d343a5871a0e92296c51d0a59135628f84d489a3147c26844cf8a3e133a269c51f09a514ae28e852a8a5f147429750718ade40a282cc20320b1156e2ad907086ff07b41bf4fdf8a423f7a7f5c3911fd542962ec85f28dd71f343754297846208dc2bd8296a14702f403146f78dee06da398c7cd0e61428602a81d2a13f17642f7509d82c2069284dc1ed0755426637387c6a12f15b41e250958b7216ec2ae42918d520a440e95093840a198c32e82c8a12303140608028a11f1414296508d9b963b2c0bb8d80a11711542318dfaa1131984281868a88970eec2255087872602f47e9508583b60d9c841c1570301420622e8f7aa0ff07743cd907d83021bce3a986f294bb24f41578a5093db198c1ae49c1895a129424989ec931317542e9855c930f270452e8989062e261a52ec323063a29724e0c32506360c844e0507ba0f641f40bd817d193d41f66658177196541ee6618ca702f234aa823c571208d41e670084571efd41be34c8686889718342254a6f94de41ba83bc3bb076a11ca839d0731429112e087844aa0eb0ee42d3855ca0e72b141b38ab4a0e3153400e823686bf0e3c1af4b2d806e0144031471b8e8a1c6a537ca6f063e0c545314a6f94de0c64596506f938e265418989d4a0db0414226506ba0ca419a834c2c9005209ac0b48360a0cf014411b50658afe15ec35442b983fa0ae2831c3bb020a112a830c66306bd417e1dd844aa0bb02b41434361871e0d8282dc38f0cc60d8282cc5a7010a09da82bc50908610a661c98298a0ab0e340f683a4a0a70a54828c5e10bba15726d3c1fb00de099a6d2cda51b4e0fd46d0504f8d3219427c0c3f71f0141360fd807304cd412e07c803108ba3f84824c6e5023d1b9e3c686e68dd31d143745047808a029a822c5490a9619ba7dac5811f69106e28e8423017e106a1d4c38d03ea0ea2821c1f507550a162e6838b054e02b41425041817a03aa1bfc37f075540fe358839ca07b145435c8526a07707c41d550398ace19d42da50378ad2164c0fd806f0422099481ac7110e0140ce2fe846301ee047c15c903181de1b8a10bc1f3042d1c9e039826481df1f3c39340e981de06f4074495f85420aac4af45318a3a07d42984e5b9cb6159c72e502f821e113a179c38905e540461c29010a05b0edc02b80c907a540ae17c8fb4a05300f4053502780f60fba80ec5210b8e00a40ae81d2a0270e1435c9013203a1d1c38ec7dd0e3905fe28a852702fe40963c886ef8faa1bba811c65f0cba157210bc0bd01d9029e0ff82168147028c00780a6846b080411a501f80f60fc27dac2011f693dc67bc901f1ee10eb61c683aca043056425f501f87f2368a80ec5cd04360a1a7e5c52301923f2a80dc07b07e54066332844309a1405e28a81e92022149c80ac74f0f2f1e643cb501387120c4c808c1e90741403e01d8fcf0051403632d815b0691402e28e85070a590f0e02183c2a01307d41d641af817a07c407341ad835a06e40d7420f83ee1c0410750078cc61aa2802c1a30149400e3d68704a00319cc1fd85b49fff1a142e14ffd849208327fdc5450a7e0f3a7fcc67308ca186a108c1f7005e08427fbc5910b613fd60fb82109fe70d440e94ff181c202823d6c7cb0f593fbe0cc80df01393fb633a861a9fd718f40a5830a9fd3179c21647558eaa1f3c3804fe78046003c1e14fe58aae150c1e24fe388ba03e40904fe18ad608427efc63d029612227eec1210dcb1c1c3da86e49fb700fc1e14fd982f20fec04b4fd7837a06ec14c869f06193f4e2ec829880db1984268406b80da003403545b78a3a14c22d9c3b91fa514ce2db85330b653f562c883f50b693f4e2d3808507e1375e1688dd69fa319ac1ae4fcf820203fc0e94fcd876a15b41e14fcb8bc6106a7e4c3930bc60a627e3c393052d3f0629185e3083d001e00380011f811e8e291841a8ee31f3c3aa4005800a000c7e347118f9e1c42362c6c50ee11b0636087a29f8f0d0c2fe82ba8e571b143954fc5876a15c41e14fc38c8636127e0c59107bd1d6e3ab87cb0edd1c3e3e8870e85270e4c1494729876a0f0a364c6c90eb51c363e7870c8e2b1ca43e587149f7f035c7dec7950dbb1ee436e45c7828a052401445c38b8e15042e14fbb828e050c01443ab871a0eaa7dcc66102c613427dbc0ad054603527dac05d046d0e7e1c2839e9f67017c03080289f63129c252848f13e13ebe0dd81c303553eb679b83f71e613eae4f08b6b09362d7a7d4cf3107f23ce27d3c1bd038a06aa106c1f704193e9602a805903a53e8e7d18cb9005e327a7d1c02d006232827d0c1e90739) (ReplayFast.packedGroup 6 0xe3c0b081d2a2bf05841b0515d8bc6032420e513b828244ea8adc73d0e91456603c91578b3a09d288ac379222942fe0f490be850b079414286bb0e3a1d1c1d050ff83b21ab404790fe81a702bc0ec90f71f7a034a8aac3d1083d454e062822d05311be637c80d2a2a310f4244514f885a44fe2f1913ea29b0a4c0e5830ea297169413b51498cae19f28a3c03500c945160a5848aa2870ab452947358e6a1f6a86dc6af21b545068488298899f0eec1dc84cea27f032414c513d82c206a289dc62b05e544e67e5905920a51dae37a876aa26f059c0e9513586620eb23ecc1570cb21f640c150538192414a363c6c70e3144ce0f7852ea26300fc84b510b871e442a897c035202e00a2896c1c501d944ae01c83c0a25315f41e850bd83d242f2893c7790f2144961cf818322471bc43a750ff8b5643fa890c1bd0b6d447e32d87cea23b014401446078c0e18fa0afc15d02be3eca88dc09b203904de09c813705721cac361434b82ae0d2a88cc15d02be00a21a5c36b06951be636e86f8a22f1de43b2511582c2416a889c6d70f65444631a86a8a21f0f5c886c5d10809442e333835f2213181c354510780a60192882ced907ee3b4a335c66b06c1440e33084fb0d1944063808ff4a1ff02b42e69000a1fb055c1b38182a1f70db4358839ea1f3076487b836b0c5143de27686af0a4d43d634d8360869719641a550f38b3a09ca878c39f0cfa43be3e28748a07f1ae481f90aea1db00fc1e050eb85260a642ee8276a1d3196c1eb84bea1cf3eec18650e5816e101a871c66d09a93f8626a84d3087a144a0c2c113030918a632c8157070e13b435781dd0a2a1e3c3c8873b0dde1f141a583490302060c33e867b1fc201bc2c985fd01ee023c2d887a90e2203bc37e8265057218a42e786fea1c30abc85e42c78cce05941638362a1bf173415290c9216617aa3ebc5ab0d5a13bc0ac865707ae19f43eb84be8fb319f437987d8a1bb014411a50dba07e149a86cc56d077d435e0f785090a5d43560b184d2a1a716041e850d182b2139432b84be8faf1d143eb50cfa00616d2812c1dd204943360b6866d09a5432e34f848aa193076c863c6bb073d431636f874e9f73148421e8fb8a18702f47e350c18a1241e285fc6bd073d40968579025030542f635e839f2177405429350b9806642de03d80a4a16b198426950b38ea21ef2847c1f30a59422e0f985b6a0f307bc296506ba02e019a3ddc5270f2e1eea370c6e10f0141a63b186d8a0bb17647e350538bc63f1a143c5d1050d412e8458edc897b195c25e503f8cfa1f143c850339f7a0352804c38d201140860f683aca02f013402781d29f7f3efc8575013836e1e7a800c0d30bd61b843de4ffd8cae1f3a7fcc5d70be53fbe2ec82948e831d043cd4fe18cf6159c33e4fd9840a41a2148c39305210a5e10082969faf0e4c8294fb7840241aa7d0c1fd206505fe0ee817e9f03422c83c4dd78556404a537c02d1fb1261e2b38ff892bf15ac7f647e78ace40023f2c385202d1f8e28e908e8fc30fe47c047df871641723eec98714dd1f56156895e8fa70e1481f47d183ee412a393c5950e4d1f3e28b90208f9b06fc7eb47cb80623f823dcc56b1fe91e660198fee8f1b15947fe43e385ba375a104c1f704110e861c283a084cf07ec133426983f609a2132c1fb04c90ec61d883e28eff07947db45278a2a149a17ac38905e9087e0fc821e844307e4110428787160a1a1efc3b107bd0bde1c482f685e30e24178428987160a22105c1f704150aee0fe82ba8ea70e147d0439d870a0e721cdc38507350e661c2839888730ecc21c4435876610d221bc3b3086d12ee28b84ba897f145c25f44058a36101237ac7530de91d463a987508e831d4c3a047358ea61cd2370c7530dc106de3cc81b68de31e6437847618f321d823b4c7990ed11d163cc877e8dbf1e6436f400b8e8a002a385c7450e151b5e3a286d68e5b1d1439646c78f1a1b1a3c4c78d0f111b563c686d48ee71e343b946cb8f721b2a3dbc7b90f6d1d9e3dc87668e3f1ee438f46cf8f9a1b3a3e2c7d50fa51de63ea87788ebf1f543af473d8faa1cf237fc7dd0dfd1b363ee86cc8eef1f743bb47638fba1d8a39dc7dd0e751cbe3ee872e8f6b1ed43e247878f6a1e1a39cc7b50e711e163e587848eaf1f2c3ab47258f961c92369c7cb0da51cde3e887368e471f4439146fd8f9e1bf235fc7cf0d7d1db63e7876c8d2f1f8c34b47db8fce1a5a3d0c7df0d2d1e7e3f286968f3b1f8434b46ff8fb61a5a29ec79f0a791bf63ce853c8df71e8429e41b78dfa06da37cc6fb036d1bd637f81b68da31be40db46cd8dea06da025c6cd00951b3e367804a8d971b44025400b8d96002a363c6c700151b0e361800a8d7f1afc00550b1808611b41e24349870e0d221a5c387069512f628b84bc8807146c20144078a36101a1eec3b107b90f861d883e087b70ec41ed443b876610ea84bc3b5212d27b61c789ec80db147c0364b2d84a22cb2833c20120cd41d61019074a0c30e3c830506d877641b2815c581205542be0f3903ca0231af4808504d8b2a4132856c1f12081409e1dc9026a05f1834817501b8772406a855c569042142a60f7900aa14f014c7fd500d870e403280fc3b9203d3f9601f8fe487870ed41e14fdb876a3f6a80cc51f20313f4e1c98fd29fa30e3c7e84fb98a06)) (q (ReplayFast.packedGroup 6 0x16d291dc0f919d642ac38486e7024205dc69782cb1a42092c1308a4887bf0fe41ef523985960982824d049215548de60a87caa46b020c0428360a30718f48c152338a8214fc20483cf2463005c1f8522f805e32a290fc01f014947be260906c98c7487c2288bfd03f2310c5f282e501ee17dc63685fd18c647ba90fcbcb245e487c1c98a96a43f478c611921f0bed47be018856b23de0832917cbe508c631b2916c6cd0e8d44960ed9124a3df0e3c1c687090e0e1b9c3da812123de186a915c0fd0c0610ea914cfe90f3d489e00482baa44b166c2e252238f6a1eba37dc2bb0e5a1bea3a1c0ef0e85315e35b83a083f307e462b8bfca3d747ac08f4c57859a312c1688bcb189e478c62b8c22975717dc1c9838d175507e60fc856b18d9488622b91f8a40f007c00880a0a407005c05050018066480a7f6c011003e027a392c7250bed318e11e8c3098bf11742fd8fec98af17dc1c9838d18622eae13e839715211c9611e823f18551c3613e82b284f316ac80041f98bee09041058bcb0e021c1c38287030e221c343da87250d822eac0fc8c69240e31a42fb85770482318c2c641f9806609e461181f9186217dc2bb824104fa088415a8049019a01920fcc279184617dc0fc85e7186209f462f872701c2316c62b84090859487e13e8c3084f30e3c1c9859d04f1318e63691e918c619142fd8c4b05960b3c6278be508ba257a3f3c5930fcd487625c83e0a437007c16452198416400e80185b093670a9c15789b2a42f0c544a35215833a02928bfc06f00e2308c8bf8c5a811b023435f5213863a0c8c55052118a9217125e2c38f07220e4c1398bc504e1303651e82a314852ebe2a485bc8bef17dc5d78c0ca41f1b042c6520d8a7e15242e0520b82060b22904c59b203d481e2f48c3084f301e413c4c0d981a315a8bfc38f0726307e2d3808504f12ebe2fb8c1f07260e4429f823900a230345d74fab9f562d6c8bf89daa3ef0cec3284fab88f23eac24c84a113b947762a483f0983f17dc60f87289833158c60c4c2187221a8c1c68c209fd3146c05b81b69843192c19f4c1f981a00e45d74c1d880203347f44c198bfa47d260ac7730e1130361c8839317eb160402e823897c30fb41f78bc58a92005c11c4ba78b36406a2fbcc1923ba2fd42b28ba70e0e1ed48fb8c1d184217dc22f91f2974f47745fa8ba7178a30345f08c152156307c902c56d07852e9e90280e1174d48166068be1182a010c5d3912b025e480e0329201802e027a8ffc70b1fe947f603887090daa02528fdc4090b6547de6068be1182a306e021846d0781304e02183c0981b47dc6064c1180a60f42607c0710129303660d91dd17ea00c48fe87010e121c1c07786e70f6a048408f91fb184230340ed85f70c3618641b686b10646304c1ce8c110e960b2c3988c0f230e0ae28fed1dd17ea00c47fa91fb8abe30548e28ba6a3f3054408f51f788c630828fac64308c618628f9c6430c3147be0b88671070530366108643181a47bc19d838d158930361c68a4323ba30345fa51f18e0e1ed430a51ef982247745fa824b071a290c8ee82588bef17f42fb8c0e983703e407b8c1b23d2303a8f6c61923d7128421c51e9871e0e448f3c10f0c1a0b222fbc38f072217dc2fd82c9021e306a369c6d30121479633a8b08a3c70e3c1c991d0a3c301142b883c4a3bb30848ee8c110d46193432289af07220e348efcac5062a2aa28eecc15208e09545d351db871e0e4c87951d9823e426430c51d78ac217a42d851d5a22602528e9c5931b4d1b4e3698704a3a301e413845378a6e1632372c031023e1b9410651cf8c0603f421c51cd8d46193a8e5cff5239318648e3c7b50e0d471601c8728a38717f430c4c0d849230328e0c6a30c9546fe1c88393237b014411851bb884216da8dcc3870cb21bfa8dbc72f0e8d46d610182010529442630591088cfb196433e51b3811e07640c151b183e6109c29751af83e6109c2db51ad8b3a16f2886c0b7221946ae34f85ee83631e5c3a28527036212fa8d4c16d0cda134205cc0b9017600a2862d0c50741469e0ab86590691469631d830ea3471abc26d85269f2313641eb8f90a34310b42db41418c56050417a518d867a0eb28b4c36b156506be0f8838d017a06bc8c6829307560eb41bd833722d1467e2768182a32313bc3ec518d83e20eac0f880bd035e01e48c8918923360dec1b8832b231946762c389aea33707c41d6519986720eb23ecc36b0fb1465e0f8837b0755465667f824919b1464e7dd8029057e0c2a8c8c3ab06e243aa8c7c5c70915463613b8549046e0034052500f80f2080c807518b80f202928c4c1f122d906be0f8916d035d27d625a89f4a30f0c7409d862505e9461632186491ea52df625084ad16f92bf658084b51355283e5078afd09ba285a507c4db09da283a4f8c4b113e1460e0a5848c93e312bc24b89f0a30305740d24f739b4a1f847b9517f89663eaa084c10d0212074a8bec49b15e945ee2d58b08a2f300e40345177936216ac4d65175887a12128b9c12f034945be4d784a5134906be0f880bd035e45bc1d583ad06e20cac8b9829900a2419c2a48277001e01a28b9c0bd051a43ac8b8c00f002e01a28b7cfc7052617841d683370656419a8b6c337075945ae1be903aa2d30cac14b9167801a005c052516582c2458e1ba81a4a2c3) (ReplayFast.packedGroup 6 0x1f6e37987da96fb19cc3094a218bf618624e4ca4f1496126c4c2478d805e1e32471c59d04ed1dae51084dd16d510163b584048fa300d4129877380a201a239ec043212d08462b282108e5b12cc5be47198bf61a5c7f146c38d8a1b0a374c5210a4611e2371c53f24211b3e2b68fda8d9715b485846c9808a3f1235fc3810d111a5e84c861a8c4f0c2c18682c104561572310d0ef0cf51806006853f0e51173e1dd902e8a7b166c1f6447980a60f3221cc66d02da0d8221bc36d06d627221a4c6b10cae43c215cd1051aed087610081ff04b104e602e90d281f70ddc83040b3a0620aea025c0b30272493402580450072010c65c80f90bf61144007800d01f633a410e87730d9210ec21c84b708f20fcc67083df0802494207dc0fb043b1f1c0228039008632e42fd81758ac647d207dc0450072010c65c80f90bf611442d7802b001a1b9c3b9924b1fc610ec21c8cdb02e205e425b847919ce1a142de850f01f6175466f83cd084217ca0b9c6e70ee647aa059c139249a15ac2fd8451005602ca025c1390bf649342288039008a010c015804b01f232e408fc56b01671ee438387b523e5012e92681390bf6114401c8045008600ac006804b197215ac88085490eda10e423c8cc68097493409c85490bf6012c05980fb0eda1efc60c40b3827215ac926804b03fa17ec2288c9e809700e4022804b0166047c922811f0ad617ec22887750f9210e430c84a10fa1047e02280390a9217ec228802b19ae03ec3ba86e92496047a09fc07107ee487207dc451007201140069248816707dc0fd8ce90b3a334a025c0fb0aa2152401c80450056004400684330ace490402580b303ee33846698cd719b60fe41a682c91fbe491c47140b3827e02ca08fccdb0596047c0a88cd8827f00ac2a485fb08a200e4022800d0eda10e423c83d119be127c824404b8056159c920858f0bf611441d981fb027e012c37e413f83f602ce0158567248200e402287010f96335c66d82cb01663362025c06f03f61c446d3804b04c903ee2c785fb08a200e40228043005600341d9859b0b4e05d415b80fb197233a466980f90ace07ec037924102e6336c6d3826505963364059804b0df902ce0228039008632e4228802b0dc647e2025c3b30eda1afc21d8439027e02cc10e900d0e7a012a07dc175056e00ac021803908a2169c2cd858f0bf60ecc0fb856b05723fd407c80fb0e021c1c5d18ba1199a32ec38886fd0f6a257c81b8da70c3618642e786590d5618843d0873d069105d601c804302ea0ae407e80f9197d0ae6228856b001a00ac01c85fb0b36169c7fa87070f6a186430d86ab03ee163c1d987010dfa1db42a4843b0872145c23c865707a2350c67b862703ee01bc81b86bf0716173c09f80b3043a1b2c34b4175801a00ac0218045007211442d3859b0a92163c2fd83b3197233a46698cd701f2159c0fd806f02e6099413d924708721dd4362872d001614f415c821d05d208e466841738a921c643b99248829f0aec38a91d2827300e40228ceb086e356409c8701215504e63b68711007200ac0218ccf01f20114675924d08a210dc6ac8569199634bc09c8d4b03ee2ef45df800f07663f74824817502e605e40a781511a421b3c1f985a719f601bc8e990370d7e02cc0db86f50e7e1e04300911f08751b3e22884b724560b2c68d4437807204e46a5804519d607dc0218ccf01f22ef45df924d08a216bc015800f076610cc2cd83f3096e1b3c388876d087610dc29d8535199634bc8d48cfb00de369c13286bf016604fc8f687090dce04840ba8173036e1cfc30046cf80720114675802b0e0247b209cc0390086333c0228ceb249a11442d7802b1aa2356436781391aad1b3e03880f902f20fdc25c81210dc61dc43b683e10a7610ea09cc0f90aca332c697807103ee2ef45df83b3248647b467d87010e12165438886bf0dce369c3938121023e02cc0ba8173027206dc368873f0c02494c36746018c02180c1a44d5180720114675802b0ad2495485587010e0a1dc43d685b11aa1495636a870923d9494e2ca87110d7e1bf410e87269fbb3f748555251879a337a663c3d1198d46a62ce9243235209da927c34d04ed490e3429242a49b16bc1df524b82ee3f8a266c6610999327e3e88c9f0f95490e2ce85c4a47f16742e051ed8aca3fd2665c1771fba3fd2664c59b07e1327e38087070eda1ed48f64c1d8b4e0fca2dac70b215516be01f8039008a010c2b683bd0b6a115c64f45378a6e16ba2d8c59107f20f7c0488c1d0b61024603883f90121327e22a8cce8b6b00ac00785b5193d0f7e038859107bd327e2a0855f199a32e46678c9f0bf642ac38087090e0e1db436a87b50c3618644af86710ce619146618ccb19820b2c65f922b096e0fcc2888cc902e201c41fc80948b6b157c29f802b001a03e42da85fb248649243b687bf247d492621c924788f20f4466f52438bf603e49219237087211e41e88caaa46f07dc91b52458e161f2a921c5fb24861dd43b6870b0f7e08242c58618a487490c2fd80f9087211e41e88d42a48717ec85587070f6a47d2920cc5f02ee1f1c3738fe2a47f17ec8fa523d85f208da2dac5b5196d48ee21183ce8b6b356407c85410abe00ac0078ceb21561c0438487050eda1b9c3d6812102e205e46ab923b1a3648ac25b83f30a22352c338859107f2))) (q (q (ReplayFast.packedGroup 6 0x3fcc149529d80d21a9c3528017202e4a746b452a585fe08da951c93d054e28f2732c5e91cc94a86207805d079d4a7e03b818d01494a761a890eaa487003c921529b933212cc54c5299935612bc4d7529784b2014403280390ae544de499899d136225e44d58659226d4a564cf82a513314a4e2578ac0a5231244575528fa50a2b12946c2a515254a2e8c391b707394a2656282a5062a2a741118aa8a50f0c5c4cd5285854a2a72941c69f0c9d397e18a83191485297652e8e5ea50312d4562526783e6150429f821724cd49fe1a882769cbf17a47328e5f19d149f69368b04a4f724cc1568984a4f32614155899ea4ef2a841558a3ea4eb01e414952738c964982938c99f055e24ca8a1d14312b5490692082a5055628f2920ca4305422a4252ed2410bd2297410a869f0c9a2c14937c58b14a149b657f84b3135949ae4a882af157549069208a5d0d3e19348c28b04a23b4474934c1cb01cd499e0769015817e17923a9d0150ea549962828686a4831a7c52e864d2482466c10a918524c72b141558a52a48308549205261958a497e157895aa4831a7c326924114a6399c8048a4f0966261292ec95b054e2a7252ec2d714b9496e92d82a7054a252a92dca91055e251292cc1a30145495e563924b855e2572924c109089d4906156858712b548d634f864aa2d30ab449d511d8a8214fc3538e3d01ce207c05e85e49ed73dac4a6509d961226c42598b02812f12d44d84093812e00040494ff1859e06927b5c2af156d3a2e52a8e3f055640ec5634e679cce252c155893c9d0712cc4ab4e81956e0aac5224e67855a0abc5214e618c962c12729c16106bd394652a85ab148938fe52a82ad12b935a605e82929a3f12cc5824a5d94ba35a468f4d6b85462a6a6b4c5e9074e2b0c34d869f0d1219345838b051ad60e5c8b4867506da3934509821522be29446b482431d0535ae2f4858b14a2085472986451c7d347e52e83a70d3e347c7288e4b072e19443248ac49a3f085434f864d0d361a241d38d6b1cc2347c733918514a5399e121824d1d01347e34f864d1ad61a6c34485451ad20d840b4816524ae093468f8037223939868b48e1b0b0e0aac5624e1b948629541b48a409ad73dac7968645049a294a52eca5d1ad6490270cc0bd03d603b26b5c5e9042a386456785410d361a242b98b07213a19d47338e8b1cc20fe46b5803f1c3648d403c8ff104b5386634d869f0d1245a470c524580f20282920ca5d042a490412d8e651cbf36dc72f5243802e0192920c21504a633a291ac69b007e492c70d4e3d837207140734e1b86c2457c0b480a494bb38f452e85e914a2090c2a0909d0d361a943448b0722d219d470d8ceb2486491284ec69f1c33394c32586431609297671e8a5d1ca21a6c70c4a5d8d361a2452e4ff181c200cc0504e8b8d36102c91a83f094bb38f472892570d3629549248a4106c20d7c7328573059e33a452e80391fe13a260f581a49c7b1a6c34485711d1217a49208e3d160e45a41218675213a3a2a7f8c0791fe149062b88f591a4636dc7aa4e898d361a242b892411c7a090c92c9169213a3a2292cc69b0d1249042c48e3d8d3629549248a411c7a495e52a9249148206e40b083ab24a549261b4836b1486426c4ff52418ae23d7270ec053079d38661218e190d12387286ec5fd01ee0aea84ec541059a49127afcd2d1ebe36de20790a69ad3150429f924894bb35a46db8a5d02ee27fa71ec2cd06bd297684d8a4314ba0da4072909d148138762a0853f19d2014486e923d051a491471e8e1d22d249041a182ab155549560f580e6a4a729544ff836d148549461548ac2a4970a3465d5169960e2acc8b4836921362b0a924c28d046a491e00b8274a48b1a6c1ae835f051a020413a524385f23eda920c3ab213645a415681f1127625241b5895ca2d3284c8b48b06a43315a490c4fdd805e3f72915c69b0be52df62b38b7c999700bc66552218ace49028cfc1dd233d437e35d90de9f6f46fc7db51f9a3f21fb24fcc9c113f14876017820ca21f00c41065007871e401a7f4c38b1fd10a161578284a1d302dc88750e182b643a2114c1e721c1051e0a38228a34f0dac8d350fb83b643ea87bc1dd21ed1c9e0fd87268f9707dc3e547538d7a1d4a908c1b9038a03aa746c5771d1947e614f8846a3eb219c14e8846a16f00fc85b471988ba1c628f9c24d232947b6037859304c947ae26083f2a35343ac13851458c7a451289bc4ed207d447e31282f2a20b01e403a8fc6a2031a7c34d860f131143f602d83cca1e315e41e750ef8d4e1a7c29081490916434e02b81d2845308a418650b183d602ec0e94fb184aa01aa110c57704413d6e16782cb0351207e29180bf03a5207640e881f0ab924963c2876e9227244c24d892497233d6c1fa8f5693f33ec44fc8fb1092a2e4284bc5a7010a140c1f95049815e1d3c36f80d4a06317cc12d85d5047140be2ed855c8fcb1af43f2500d83ea14b27f1c08309920fca7e2c07904ed3efe34d86868a3f147c89b4da783b643f238cc0310e31355e02880649aa309540344d4ba06a413267dc381014533de1288037014d335e01b806899a703e491046fd88ba186237dc46713d1083e0fb86fb0dfa000c1074cc784a6419a65fc5510a86171265dc07904e932e63218612993f079c7df4bbd825e028a5d0c0450e51) (ReplayFast.packedGroup 6 0x7942e480cf0db21d8c2034949837616da444c1a31f7d212691a92610f3b12d4938424795420abc4a3418594ba22240c2879d048d1f6e19c919a8f3b09240f890ad223a15042af853f0f3a179421192a913091e760f883ab23360e54066827b253a0ac401586ed8e461c0c1064247830a222452e86ed1586294414e82471536178c05e8add0ea614c457f81f301d61e744d647d383b60db43e9479d9b6e2b3c34f81e10956127c2968ae915e6135c28384f90a0a12145098af9160e10cc0ac83d706da1f4c2ff84ba8ec312c4560475381ce4adc07446ed8d3e161432592628bff1de43a44531896226b21ffc10908990ff69208a5087a7347c4d6418594ba09240c2422da1760e72107c75507c10616044888914a206148cd92410bc6291c1fe820f1d0243042ba89ff0a62290c1bb8fbf148213ec2ff8a4d0dda1ddc870420f911229440c2919b07fa07cc92085e3148e02f42a285430a8214fc353869b0d4a295411689ff24a6083c1c18e81203e16ac3eb8a4d02da135426981d3021213e4524905f0292052c93c823724ee04646b48e5f201e3792107ca51041e49042f18a471d0216ac3eb8f69149a13e452484ab24f108b652a81f3233649042f180bd0a8a14fc35386a50132026c1168e8124ee16ac3a983ff031a074c96885c724f20f4c72f8f408ea707cc92080bd1486151429f83971c3645842e383cb1e810ffe8cd9241017a026c04c822d24ee3cb472f927887fb290c35d8089149e07a41ff875313fe14c41fe87910dde369c520875f86ee15d23a9d241017a151429f86a70d4a07ac04c809b045a15d40c6837903a64b4487543ff949e295452181e90d76022474085ab09d2149c3c8875f07fd083e2778a44830b22240c29197041d14c634d92be841f02244ff81f107560d9452885410a7e17248b58339065606bc1b88a5514a628fc2f28a410d5a18941c481570cb2083c2988a4e841f14543ed919e830b29449208a430d760c4404488890a7e06141b2820f13fe076c1ce874f0de21d8474085ff14820ddc52a85ab09de0ffa2ffc69b0682369c95f838287fb149c87b84d71f7e2952107c0bd03d602640c68375254643aa0c2ca51248222242a285410aea3a2c1078a4f030a08646b48fc500f20ff492985e91ebe3d921fec1f32482178c523851b017a290c35d838506221a6c35285c9013645840b0822d0b8e0d7c93b8a4b056e3d6c315913b09fa1cc452686570f39061644481f314a215d40448a5d040e0ff44ff9253030a0bc62c29262830b0c4452181db0d760e743a786f10e961cc4197927724f204ec17882b70a5a0b9426b818487fb29441fe9278845b1a9c3528fbb22c2074c875815d045a00a21fed0a909562922107ca510aea3a2c9208889017a290c35d83110a8a1a6c35281e907fa07ac04c809b041e3a0410c84e921d6149c8b081610f263eec2e3835f0e6249dc52582b7227515d634d868887fb27fc5218e8b24a61d4c87b420f94a22974740808924f2083c1ecc4b324c5083e92085e3148e290c0f486bb062221242af869b065e1a2493b8e8b027616ac27485270f261e443cd87310ebe1d4417a82f107fa1f4c2ba85ff07b20da4107488994ba252473381f7204a0e9c80483ad15fe07b4509836512b222241b8837d15662c1c86dc62921ed40964a4895924a2178c56e80af0a36399c2e492df1426076419c89ad160a4b04259904315fd252681292510bc609ec73382ad25be45a497083a720120eb44ab81d506ca0dc41be89491c7e055c32c84ed21ee436c3c787910e761bbc1a59037233d4b86156894f0a3608f42e492e0a5cb135c80652e186720cac93d9143128e1acc1c486250966461c4ab873120861e741b8837d1292196471f52df9cce4b761bd909aa04b399c96e83a720120eb40f69024a07f023c522502586ca494413d8e6706e20df45289169127a293c5208e3f09da43dc0ab86590f1e409481f873b206e0d2a96ed2dd25be4b82971c7d714994b86733833906560dc41be8a5124a2178c2e49169127a291c71f8a41130a294c51f81d90a3602bc3568387257b055c32c92bca5bf4b741bd8e66a5bb399c82192db86724b6652789850966294a951c69b0d4a1a7c9458290a2d345a44ff5251a54629444ac829f1535399e7338a5124a2256296bc3cf018a0a4a96ad2a500ba178c8784b9589362e5280ac5410a7e410480a434d869a0b8a969c1651f653d2e2f48f4aa5a3016411b4cef848633ba856c5410a7e42b480ad01501d54b3e27c900ca55b01dc95652cd80f60282965c03900c94b2694f9016a53b02f41d1877325394b1e0b68362a58b00fc94f52a580ba08d2668c24319a14a2e02c92a4a4eb496483c80a2a4cb030493a516f8d6e0784945502d8d3649927f9c4b122dd0f4e2f186a70d4a0f4c81680171fe5499e21192669c0f17a470352c383d610a407652b783e610a252eca5d256e4a0c95d52c186e20df41bd832b15662c1c5098aa7070e055c32c86ab257b189409d9012a403003490052b794ba4af495b52bf89ae1a1a95ec33b25772c1495cc4b513594ade52e8a51246a162c58252b592ae0ab452752b3a2f62b42958c4a115e145f64d7917d16014abe52482ad12a14ab60c6809ca5474a8c15082ad128914c62118530a55726641508984a55312c452752a7895e255a7f9c05b21d6)) (q (ReplayFast.packedGroup 6 0x253c4a687d712a94abe5288a47148a295497189fea2874ad480483390bb2450c95784ad24f54ad634f92e70bb24bd495a52f78fde1fb42ae52f58bb249ec2599142a5e710fc242527ba4f626b295ad2b515fd450e8a18b04a55f4abc57452e9a5e6293a95ec95b05462a720fdc1fb12ad39867308a4ea56f0a7c4a652a9894626aa89bc48b256e121288bc07d04e92dae25a8b6a9b632b6c5668ab115ee36be8708a7ba22e43a2530c4b114c1299e006801703d60292530c4b5164d28061c58a7b1512146c35592dd06560dc45008a61226e299a0eac18503aa46bc95e8daf1b62285c4d74db1942e36c26d7c1850bb24ba49548daf133d4aa60c285d925d24aa425892f395320a7456052e9a57a1a7c974864b135d4ba695e92e9232d43be70e83cb079e003402b90ef253e039a95ec1d5030a46bc57e52a1a542387412d4141843619640a04daf930a0a744cc4afd9b5e19042598afca26f02dc0eb92bc9c2f09241218e16a1b712cc4d04e838ae23e120eac1d5126644dc50b84b512b5075689b81d5030a176439f84b5030a176474182a3142e2b12741ca9d142f0cec9414a058a06435239fc9990546267a0fdcac105462a620ead13725de0754499895b066e402474141d5830a44dc2ec853f0d3e436c10a92dd25d20cdc1d39009075a098412c836506e20df40ea81bb0432014411c830b056e02b439f81fb25e226c487b897883f702b42eb85e70b921e3c3c887950e3a1f1436e8289019e10ac0fd85f50b524bcc0478a17140a13a433e86ab14294bce4378a09155a18a456952f189662c2487b8a148e7f28445668b031562023c8d380cf0dbe1cfa977c69f067a194286dd137030a176442e88590bce4b7419b8a03074e40241b2837106fa2a6454790db153d44de0c285d9226e303660692ef12960a744a252ef927a303660682a9053e2a42976c2bd1fd54bae0a5830ea26f06142ec92e90e6a44dc25a879ca26f12d44c24e6192ae0a7c54c479d92660a7c4cc473594a6256c14f8a9c830b398439a879d030a16a4975927b066e0e9c804836506e20df41bd9136a5d7466c0d7919f866e4aaa39ac1850b861e748cf90430e6a0612974c69f25cf0ce4326507fa0fe149a970c22304b14b7e199864ca58345ac2e147358d0a4032315c37f0b8505061c4862b0e6a0502268c1b909a14ae62bb858c8f3b1e74730c69f2572398295fc50b0d1549ce19682e69ad7141423b479d8d3e35ac9398d6b0f394a5e86085c29ad74a5c0c2869f0b86192c0f98d6b135e12a42968505134935ae0f98d6aa56f051422652a383e6410486b926501494a7625a899ea537088c1968258a52f1a7c3258e8ca5130af407d5281857a49dc07d52798492338a93bc1c3061d49b609d911ea4cf13ac5b7422d8d7a08b2920c4fb09a535ae25a84ab0a5a14145754a9ba4b625646b58ac287fb0ff49208ac3053a2a6a931c99f13320a944d6519f8d3e192c6d8513b935a3d062588afe9b6f12c425a8b9c9a9f3f3c0a64a5d8846422a203c4a709662baa0c2c69f0c960614582818525710ac608581d2830b151c0c28db70676151c2038a5d030a353c6db82b11d5607cc1ca82070a7e1a7c7a09295135e178c70e849d095214b44d3913b13493d062a3840714ba06146a78db71d5607cc103853f0d3e3d042f18e1d096a12ac24f852d15d62bd489dc48508ce15ca85dc49f15e93d062a38407030a36dc75581f30a8214fc89d4eab86763a366d892989b5f12bc4d542b19a9e151c0c28db704a6101c02f823b14ba3a3419e899f09622b040f98eab019a15142af853f04f6178c05e8d69056238743918703041a00c40178f410bd236ba7a0c6a70d4a03848078e069d57151c20381f30a8214fc2f28a91084617a480a8e91197609f47554e8d8a8e06146db8337217536de34f864f1a9e3a347a58db70bd23d028cbc4b116013a362a3818514ba081c12c840723363a3485d513b8bca108c2db4e8d9d1a4a544d78223250d42ee940899e9f5316cc7adcfa91b19353e2a381851eb60cec6a78b0524da353c2a38407019a061411d8a5d0a82157c29f92670bca09ec15a87230e06082a7c5c4b513313d6e2a38a5d040e09840c24d4f8a8e353a754ca9106462662746c3232511353e52e8d4f030936c62588afc8ec31d844cf4d4f840e096c29f8d4f254217a46a14d93953212c44cc4d4f8bd2353a203ca5d030a101c7ad8d930bc6256454d8207252e0a8c19b8ac29b273d6c4ac85e315360a8c56189ad040e098419e8cf9896a2c12424c14b0619101e2168a5d030a21247c58f5b12b2150429f85e50476157c2038e1d19f236b490e87030d82157c74692b90b1933e629f8e1d0a82179413d823b0abe0a341298cf9243a1c0438891ed1d5133e634f8d930c9a36c43228b04880f09ec0c2823b14ba081c2af826104b60a34203921d0e0233e438891ec880f0cdc2034f8b885a14fc6a78e1d1f1542b680484309ebf0cdc8044f5b9eb63d7c103857300720194028833704b13d6e2f48f5f040e098419e8f5b0b0a49727afc5e90a7e3d7c92d85e31c3a10b47c55025803201927dec2af12993d7e92d85e91eb7178c2168d4e9cbf081c19b82609093397c4244f2da54e0a9c94d4e8b896a24ca72fd2dd0145347e7de80ce90932124561895905462a6c4ac8089080f178c56e8ac3015e) (ReplayFast.packedGroup 6 0xb441304885858a394a409c813063a22b23fac7f5063a1faa3d0c203040208148a64141a46a05023cec4ab15d11d0e00d83ce8e3b03a437bcfdb1a61091e10081ff04ad050637b8f2d135a0504123871d235e224238ec1410dee1c7479691af13591c7637b81412012091c19b879c8def12d44a98f2d160a175c0ea8893111e26242ea869f260a42ea368d2b715251a3628483810d191aae2a585510bc9196e1bd90428c1f146c870865b0f410e1655c8ab707ae2afa1b0cad515920f5c572428995762a5c151895082834a648cb81411e5a091c0ea828909662bfc9748ac11532183c50885d715b602dc28d8883110a26240f086b7070a1a6c2e4869f159a0e041b090890d162ac457b84d702b6438432d87810e8a1e7c37a8625026a2a9419692b48c1f175c56d80b703c20c8c35b83850d36101c3078aa502761aac345836506ee0e74558874f02ae3fa2355cacd0bae2b6c28d88851106135c27f8af702b20f5c37b86d10ef21cc425d911f08660adc880460f910622144c482c10c1e4ac2311c4ff20310dbe3a1836e8ba740a4053803701d10a260a08f2d048e07542e4869f09662bfc5608883110a4ba458185d30bae1adc19181e113122b6c28d828906c22ac41b4839d0e8e46e43128623154a2bc4196814b25690a2628d8ac103c20c8c35b8b0315321a6c2e48a1106da0e743a5874f0e8e1cc438e8289154a04ec312911f1fd246e415b815502b22ac457b836304ea021426a8443080d0a2605b869b0b921a7c19682c1256a0c2409a81c304323fa4144815704c60d8c558436182c20dd41b0462982d209d20a0c62922d61aac4d789ab0d6a14540ea88071e5a26b44028989048e266431481f10756466c18885c9136239844cd8407066e40bc165860f130a26740a089a68d5718a43558a0122d62c22500c6ab1cc22aa4580851503aa224c7968b05111e26241238a9d0c5207c41d5919b0622172435784a715d60cdc81782cb0c1e294c55a814115e91aae3148f2d048e07542598aff1cc245ac55285d715b6146c442888313122a640f883ab23360c442e48b030d56101c19b902f0596183c5008ab102822bc2914c1cb01d9398692e86289347072c0754629848e18a439ac88d0e6a224639f8932911b4af45624735896607ea314cf2d048e07544d18735160a2244446895b135e2c0419b83ad074e07b41b28a15205e0df455a8b090c524bc24d1cf2d048e07542e4869f13462bfc4ab8a99110622144d58e610bae077c1c5898915b6146c19b83ad074e06ec0f68a11205e0df45588b0302ae1aac32c92b5154a04ec312922893474b7425989a2a05f0dc41b08e3f83720eaa1b0c5d30d360d7c1b08205058a09d4011898893471ad47968247135a24cc4cc89790bae079c4d18e3f0f1e149c27589a09c7f17243b190e4880f38fc4d78407160138fe71f92ff15cd1e763ce89849e5b091c8178f2d2529467e0e1806c9e5b091c796902f233e466a817c5e7048e1a7c817928f23ee0ff298bc1f30fb200ec0308752a62b154c2f2528fa05e1f6c796502f848e40bc25a928ea05f3cb4123919b096a0cdc81753138b2e16fa988c16106ea0af41af530d8402081418446bf8d361afa3d0c7790f414c2e1688688a613293c1508a98a5ef0a9450152ef952e0a9455d52618b2e170292ec32b233540be54e82a114a53cb612385e724a2496c9778f2d048e179c92d8f5f24a13cb61238f2d24b90bc62ef902e848f176412381d505e226b42ec8887111641442f185e124c24ace24f8af2a4c31a7c98242f18bb2091c57482f1142e17641239261135949ae162835ea4c3176412384ad1609495e509836d160d3dae4d28491134d3da600a802301491f6635386a51f9e04ca123c2f1142e4c242f181d5048e07cc3ec852d12a642a428284f91ed212d44cf897913620db47b54f698bb217742e085e10bc62b7c97d8ad1205a4acc8548b09158a28541b687d709de2bec27c90191ed205b41c151b786ea0d7a7b5c9a313424c344bc495392a626bc2558aea92a712d498847d9835e091e98592712616498435981d50bc2177497b930905e2176434f84ad094249ac85485c11ed64c1c12391df205a04ec92b87d91296254c49d81e10c1e0db415b839d236e447a3ecc5ab055e077c55e8a070c1e023c27782c50fb22aaa988c4a913494c3698689b0a61f058407d530d8fae26a2983c32d260d4c2e9848f5f05e14c262ee85e10bc6075434f930925f226ac24f84ab15e24c1457353098bba17842f181d50d3e12c42518497134e4bf498289a4a60f088c983460f8d361a7c21f860ea60f0b0418452f7a5ee0abc43388690ab94c1621f8489090a05241e7521387760edc24251dfa426477a89ac49f15e11f36198913504461f32981c33726030df41d352ff9c7e101c4d252fd900a201c2ae52fb911e224c2ae52f9910622142ae52f5801a005c971c18f01494ad6160830a85e30bc491a85d925751b86019806885e348d437082f0a2fb4a448be52af892e2bd2948c4af093a2bc293dd27b093a4a4293dcae309522bd2937c4b115cd45a62c2926e8dc306bc3705143840608046b44e3f895a12944d546e18bb2178c93d92b503ea410c1b291430fc642a480684d709f24abc71f895915ba2b3c5838a1315f2077c0578657011e0f5c3e786e1019d38fe1568e3f22d2)))) (q (q (q (ReplayFast.packedGroup 6 0xac4474875f056240b402f869b0d3e1a1c27d908b08461aac87888c68ebf1a7c8fb82b10ebe1ef434684068ebf40c446d8429056246240a088db2062103c2ba875f0d361a7c3438813011227f498d481389ae0d9434f899d102642f43a78ab11646284246dd031056207cc8168423211e13ec82089d3229a43bc46d49d3865a0b5c4e95041856215d24e9d2ff04b6465c4e991671c7940c6845814123120ac4474c5751f7e0d9426b88e9133940568ef899e9eeb477c94389ae9b63436c5684b9d9b622a6257ec3671559278e4f18a129473004c01080a491d3101c3de869f1eea204c3a7879715fa4cc4580468d8d361a3246dc69f0d56231e89b927a916b07a40f0882290273dd45ce86b7073d1ede40988da8c4b22d447d884111d2231c48c862509c6183a158c5970f6e17644e282b10b820e040f580bd2286178c2ec869b0a8a1a2c28484292586410402f80610132067c9698028938b08542e047d98d760e82158c69f0f6e176450b85e30bc2271405e87531c3a0ac42148a3885631edc2ec85e3138a02f43a9806100be165c2e0929b0a8a150c0f992e90d362d243ec82e505623f62409d3230646204a4e2c7b70bb2165c2e089c50f6e17642f184290bc2150c10a8a172542394c214901925d21a6c34f868b05ca13ec4d9848524f527163db85d92312165c80a8061206217042ec85a9042a285c2b68141014a4a6c932899d04a627a44e28eb2a063405406f87b7017a178c2ec85970a5e141498b86850b82018410a82e704a64a8a80ac5970f6e176410b8b470b82178c34f8215142e096c95e931a9473268c98d47bd87021a6c95f47b78f6e285c2f687bd21ae16ec51c91c51b6f050476a4a3983d617b42eb85d50d4e1a9434f911f168e03a407690b1256e026c958903103fe48a23dec7b70f7a27562dd91c5137b05042f68ed48f7b1edc50b85ed0bae27545a380e90426029400b92b721e207cc865917c8f6f1edc1c089bd0b2e1a6c34f85c10a864bc450b8423081e4224345850b13dd1ede4de91890b2e17049788a17030a108c3db87bd13391ede4de85970b824bc42118185142e462419687b7133926f62cb8a390b820e040f589bd0d4e1a6c3528547042a4bc480a80bf0d1602640c7819f01da074c7d9810705c928e634f91f714712dfe081813291b323642598810947328e48c4908b133928e60a091890b52422c4f484af0b0a28e24eac25b04c203a41969167232d267694989d48f7b16a42e4869f1eea27a43db9101095e1adc57f85eb0f7a1d441d0839f064626744c047b78b5227a44e28f750b5217244f486b707421d343db85eb095e28e66db89f693d33dd42e4869f14722e724e0c9c11421279e5bf849b13d1278e1b38ab293830d9c558472d8e5a27044f189e68c4f0cb49868626938b0c8c18b89c4a05f05bc0e9462993da18a48304a398e9a1edc999932f0d7a17ac9338a38973b3dd48178311266a440483990bf218e2e7299ad1df135d4cce3a7874d0f2e1edc99793318d7a149a997cb9d23271aec2f5502f87421aec582499d86ce26724e2c4af13893dd68c981e103b62602087c10f08e52cde25589088e830b24172434ba1ee1d041a54a3ba2a2143a4ead02f13a9236e46d882c943728ec1b4836d143528ee51d8367166d110e22185129ee7167c20583ec9b4b13fc34347e19b4a3dcc3f083fb1ee94cb67f88f48a65713f483c50d5825e06b2850c1bb0a593d3627e90d49a3f098417f825a96931a6c592c5050d152c3e3218f4c93a71a9c352931d214208e24ddcd1f0a4d26ce087844c92ef13ec34349678066019249cc1b90a5d24de49c8937055e26ea49cc96712ed24de5a482a3164924d649c89b3126e0a9449a49bb854e2c3a49cc9d312720a8c4dd496792c20a944b35329820a11ba993c3ad03760c32992d1af22f94c8e40983171019236e46d831511754ba6342908e9fe305847f8835ea5a70b94158c6a70d4a041c1584da782d24b4a5cac1f3017e108c0754b2784aa09441864b238de2369a590c48922f9228e49588d9054a228a4f7d13722f926f61db92e89373041409949b7936e26f459089b9093227ba4dec9b7164e2e544de49b796462c844dc8499139e0a944db4b21896612845904b23964e26f424d8b22a64317a47b252e987724ba498fc0bf08314c7602c9196a32707a40ee81e312f9051e0a39192a637122c8be4ff39fe62c9c25a89b8a63345148be5315a11e10a2934c579079527f60dd9268937b26f44fe52f18a7e4bc24dec9d5054a26f295ec05d21e126e64fb89d1054a26e2914d17d231f484c8c74b47837648a2591cb23054a2d1a590d2bd16414bfe2bd825aa5e315042f244ef89de13945b152e98a9a4c528cbc6a70d361a948cb52e38b3e0fc25a5c0bf08512c9e5ce8b4b054a2c9a95ecb8f054a2d1295bc6a70d4a4ad603b807503a54ac602b83cea53301dc97152958b4209d2947c0e7017a0ff2544ca89092e2a1a92ec08103a5465e8328238a29b15ec12f512d830e02924f1c49913c540c6130832d2061447e0dc912ca2030af407d81c3061540be2588b4aa03300ec0528f2d803e04ca730c1c506c5394e0f987e295eb0dc48214ae58a1246c24d1c1bb13452b6e09a830e957f0cdc1d34aa9802e03148754aa58bb24982500c37d208522b6275817e910b0dd444248938596) (ReplayFast.packedGroup 6 0x436e15390fe9d0717b486d4e718cc24902502c637260d275618e926c910b15bc74148498c6a4bca40fc5d121c91ef62b4921c8d4b199c442468d8cc2281220ac63d109110162c092a48563146c202417381f205ca09bc13b026d06164ea9265030a0ac434f9171229a105401c806900a6463c9419281225510560a08185082a29748754415856206144f4914d22e22754941814124ca43bc353869b0d4a1a7c20a868d01ba101c8be87bd24261a24343837709fe05bc0e9814b0b8e1f7401b8e708d1b10540c2868d13aa4a0c353869f1346484440f917d223a122a20ac2b1030a275494192650d3e06ec07285f522fa122c029841521e2178c2ed92bc8af715ec96a5265830a050493291af14ba436c875526593aa0ac40c290ef250605044f3869f1ce249943ee884922f949963ee857b24c939c634d86a51c4245f496c82411ce23edc2bd92d522894a8e20790f0a0831a141734f9b848239c25c3c2ab054a29625b2cb6516dd2da68208b69170e2cfa5b4c321064a2732297c1f30a5d2d965b484b313bd1dae3b58b64970f0c7c4f04b2382823b424eac69f0c9627524f4c011003201a24eac69b13aa1a244f485d905620614591916b0d3e1afc99249d593d227540c249e7806e499a489c9e7170d24364868913105524367cd8823094224327cdc4b3093220724f4cf9b14ba0ac40c289e90bc62c8c34d869f0d120df432592a2a57b1794029806900663dc495bc9a109622b32937d26f13494a8e35f917ca1d744747684f9ba1d60ac40c280390d3627a4344837d0d3e01a4028804f0c963e6a875c69b13d21a241be8185223a0ac487583fd1da143ae0c2911d0562061434d89e90d120ddc05e86a522e243ac7db832f228a254c940d02d22f9487e2ae92fd25f2126c43d4afd8b3e0fb2504cab715fa282270bce17243d4536009801b00d1447602990f093d345ac34f864b13d21ef45a4d0c1080d27a60c282b11692178c9518a5d24c22c8c2b7869f0c9616a419f92810d3e192c0a092d9133a44748a689e89693498495181850a7e387434f82b10c960cfc8a292b7169249ea95bc69f255f192c8be52a3a4c215b434282d908ee1a14847869f19a12c6614e8b18a543082c8e3861ca52715b48e244158af2105470e4b2380a22c8a933c56f014d48a66e084651db9487e71582411ce9447671182411ce51a360c280df0d4e1a94158803300d2405c34d868d25ea1a2a346c185056200cc03480df0d4e1a94964418585621a7c34681850c9646bc8b589fd223a487c18687dd028233fa90fc69f0c9617642ea92d526321eea88ed16b0d1a061488e869f0c9648a40a08fbf09ae0c448d785d505620cfc90f9265a5aa4c627cdcf9b067d487e4639264a23b17b40744f9b8d361a7c18782cb0d113dae05e80e699a3192c20347bb8af608ca2f5c6b90f7617aa463ccd1118d2a1623391e093a73e6c3ec4813892a2a120c2c185102648a41589283028243bc93390470d1a1a7c4fe830b0fba3aca409c18513a640b40f9881321de1a34158911d01ce0efc05e83fd1a05274e7b588130282274a7b5c81325060ac496c4ae39ed6127c2558ae2902745ac90f8141056206147df83110d1a1a6c352869f1c7a27f4463881303e6039c14880bb1645204e26b85891025487e0a081850d1a487c0f9902d223a0efc681521f82820ac40c28fbf09ae0c4490f5291934a127c5715287948626141918a52a4cf1a6c9855265a2d6487a914c69b05ae1a2290fca430fca293a8c9c477080d17962bc840f0bc9453625789c193822b0289bcf9b218d42ce97892609f3742cc8c94e0b88ae11847cd4aaf88c6117c22a8e0a93c7278c5614a0b9576282c1b38aaea1df07c41be83a4a1b715b49304ca38482328a668c24919a12e765ce833ea083262c53c832314d140c61738b7f05bd3df61738b9d85f20b92591c57b04692ac62fd85fd1a292a266628d3d08ba34da533c5fd0c35285e76e84631b81231e4638cd493a746544d9c24b19a923a6008921e918f090467648938bf6186a346c1410d191c760b680fa8d1b1c7434685f5084e17642eb88930d361a7c68190ed0aea1a1c27f846706ee135c3258485173a4a4495748938bae15d4878838122cd1a360a0871d1a121a6c34f868d1a0643b4343902d08ce192c242917c8d1b103c21490f10d1a459a38ec6a7030a17542eb85ed0b761c744498a6721e1061693081850ada340a449cb47223e03b440f92b090272b0c3f28afe8ebf2a2424e84af15091afe19f82cb25d518362ed901b263d17867c284551ef910fe30689b285630ac421f85d70baa178470e91af142e050434d869f0d0e45f4203848508ce3b422f0c43f235e176450b85d70baa0ac42f080e913fa1a6c34f868911261afc12f8261043a0c2c95e91970426005c91446bf8d3e0b5c950931a8bc31784071843f235e176450b82b10d361afc344916713a6224c12f91971fd645f22f0c43f0bae46bc50b82b1168e1a7c35f9167118d10fe34f91f710261d7c2f185e11c3a450c15888e90d361a1c816869f22fa484c242843f08ce236c82848e9902601841e081410ebe178c2f08e1d1da1204e34f91f71025236e10a85729027204c3af80bd0bc61a7c96187530852459c5a388c7a1e24c6a409c75f056240b405e85e30ea643b40a08d028ebf1a7c8fb81412312)) (q (ReplayFast.packedGroup 6 0x3e60258728811b0fe40468f211e4e48cc78c408d8b5e0fe41fd808d1e3603e423380f081f33c749198f1481e33c7c9198f16811b0ed42d783bd0a8e03c401480490ae211441fc808d1c7238ec9198e36811b03e41d9802d03ee1f2c7ee808d0e0103c62d785710a7e114401683f907f611140788f1d023f38e479081118bf6047a078c01901e2044c1f984b7022205141e88e371e321f2c380876d26e63c52222c467088a0fcc78f526b80220f0278dcf251e3647ac79145af87f20fec2d74d13898211322d7c3bf22560f042a08d171a26003c2d791eb1a2949761118298a4370d9c8645219862a0a944e951db82ae0dac0c151d984fa47b2888c52122212afe1b88abea2ff442416442798d5a09e28bdc1cb090d449e2b78260a24b11dc8f58472a1d717ec07c91d8a06f0e040d9c1eb0351035e01a933681a303440d980d6a02b0e2409d86f49eeb118422f8dce9a9f070c1af4c6d8d620564272912498d318dc160830e98b7149c89384be989f199c9354c4b8d021aa25c3c371066e0e921ffc0c9260e0ffa59ec27100fa497240bc3390ca5205640b881500512c662b2820a961b353c0e94a7794ee29a458682a1167929de5c38b1914ed310e7ba90149863484c24481d3020a02e2611d17b16092ff62a985450b792f9629f83d096bf2f9424884a916bd2f965a8849d16ad2f2e101928097570afc1834b0b8d360d7a132d119034907e601681770129024e0fc86a7012617bc58540939862024c625826507220e4c546831513312c2e6188093189609941c882a5154e0c544d642658bee0e3c1c88393071a2a4455090eb05d609cc1388c430aa2486a049c38f186207e4634826520b2478c5e58c5b07f22c2c5d58093189e0a74152839304e6163c16b921917f92eae61881f918d217a41c681f90d4e17bc5614093854a0a8c556836706d2024a585c1f918d209948f18bcb071e416462d83f907262a4a132c1f91862308c8758265189e0b641328c4f18d20b5c5fe903718c509961c9838f151e0e34548869d06ca0da43448a9e83f330c41c781bf038e0e4c1c6826506ca476c61190eb17562a445478c4b06860d9c6218a03059e4afc0fc4265a6f230c462791db21d617dc1c8839316162a3413282d718960b449bb42659862313c8ed90eb184645fc9bc85f704322ff412c878d0e021c1c63687110f6a099429d82d902ea2f92585c5f704322c2c63182d904b12c2e0fc8c430bee0e44351839305ae312c3268c6d05d619145855379986217dc12191db21d60e4c51e537785d6310a875c5f704fa308a7bac3951ee935d68758d5b02f635d27f3c5411fcd485601d9214a6eb03e422e93738bf610ea0b3c42b264610b2088c16702214dc620280c926494dbe0b181ef09fa06a29b6c63109094dae4c485f2982b0cdc1d4416b82d630529a3c033268d4da67f5843f1fbd4d9e0f883a48b6f06fc2db536582da19b41af517588a24d7a60ac1670051212622f8c1487d710f44249175090e1a6431c81c30b8e15741f584d493eb27d45cc5269a4d215725c2c4b517094d8e0e284d4a1c705b48714e71887a13fc266493989f624e473846658cca19a42ae5361817e10729afc04307894d7604183f2a6b7004c01281329e5b003c796535988be319a9abd33f02f21d643c384f2a6ab0f0c238535388c62e8a60ac46317e1165660a892480e7146c28b80730b2a0ec26a8c5190a2a2bc261ec0371aa11e0e3c68c3c87b70f6c3c19348a6a3014c034534f803204ca9a6c78d18654cfe28d8517267d4d2e234906ca3df11a48f753498a2e14549a249258a2e14642fd843489e3145c28c85fb08b213c4492843489e3145c28a867308b213c29a3c07b00514d1633984f0a68701d403d87a287b7146c28b859107b54d06125910ea67f01c41ee533d88a20f0299dc17909e54ce61ee87838ee21e0a99bc10500514cd60dd848687c316441f0422989da0db4114422d83d208b2999c3910c661aa217ac61f0d3e0bd410c8298983b021460e532580ba4c92998c3810d1d4cbe318864c9f4b3e9411c53258b020f3a81ad0351fe94c8e2ec909f20864024195833706fa0dc4371931f11c64c8a8a5c63909150d4e1a9914a8ddb17647e986ed0529472e2b591caa6470a547e380c5046d4c7e00b80c1046e3f4a98bc5b325fe0fc2985cf011dde0fe46c053078c121814354448d8c6a1aa4304848ca5ff03047e352f588ce4362376c0c104ed0ace37682b2a5e704940959090850f02dc14352f18c5e18b42ae52d5a12a18b432650c583ca4312969c5050a554b26318864aa18b431406a52c388423fe295fc0890349024e299911301254af60f58e890d0a069a934c02107e52fee2128ff88e4b0e4419f87dd0e4a2fea8afc1a70112318a536c47f00b60f4252dc6310915250e1ba915e927f24fc52d8943054629b27cdcf9b049609147074a57879649a44a0c57d0d5124fe4a082af054a24fa4a0ca57054e2502958c1390532178c93452a5a36a00a4848805105314a06100829a80cf004c00d8066a4db07941cf504983ca1aec824839ea4cb254455d82af15d11d0e2a78742a483152c9585229a4523b625d7c53f175d3e6e7cd8e20a443168c1f6518f8d3617ba091c6990c9504760918003023943fe0de8fd2a1d705e40be8dbe8e3315ac38c4c5f8ace317a872c02d2441) (ReplayFast.packedGroup 6 0x28ec981854d0aa615142ab92f91116076426b884b055a21d444580af206642ba0e0c0230aa607041d683a7037a0dcc13b905c83834c0c011855307720eec0e083ab06e61a0c13b81d126c641720e0c5d9072606f40e082911fa61aa4180855a8b7f05c43f78a3b0046005404f84fb076a0ee443a8881189621c20b3c8690b7e059a2f8c5f1124e1ae449645f18d661ad449145bf86fe15140118553076a00541dc80a10b8a36820b3c8690046005404f8166899b0ed41dd846e8523008c2a9869b0cc609dc7e341678b7e059c2a2855311d613342e0801d0a9a17c40e883731c7e0e9c1d5923d21fd0746013801d0046154c2a686ed04ee05bc11b905d037a07440e583ad06020a422f8c0230aa6198c34082770be20eaa266c3b907761332475c5450aa617122dfc3b5077236820b3ca3b076a0ee42df81670a8a154c98185c48be306f482e41678fc223ac2ec81670be116fe2df85e70a8a154c2e088f09c7f0dcc71f906091e30ed41dc87e1260623c22dfc5e70a8a154c1da83b90ce216fc6d0c7e110e1098e131834a99af0af416f44cf89fa133a33ec36b0cf9312e1eb808f1b4128ee2f183b70772032420f49f1838606ec0d4493b8c62484a374c4a309562092267c163099d17ae259849b0bd6242431889028bd7126c90989028b5f03247e0457b82ba04940d444478c12111a0d3d0ed1826069a213c5ab0bd50d361a682e685434a9c4ad40f981f20a8484f842681f30a842138e9d13e20e4c374805301f2167478686a90af644fc389893b079d15ee74e89f10af60e4c37485ae93e33fbc9b88fc68b5f4dc47da814b22e209dc91583590b5d03e615084271d3a1ba407c85490afa1604376893ba00e1b8a3edca07055224ea07cc4270dd23a741508e1d227e3ed4829859d0af603248b8827702960e4c02987db06a203e42d787a300d200e471b89528fb70a8470e9053227e3ed42bd917113ce1f6c3e88f7c8fb7167497682768af704e489f8478884f014c150806b017a1d847da857b065e1b8499287db084e3c74035457b854201ac05e92b100a61d847da8f25264a414c2bd917107261ba497682770b4a1aa23edc05319ad1d8689f90f10531109e2138761264a01ac02986e1172a44ea3b0c2a1264a01ac02986e1172a0aac0d787608e4b19fc35446bf9476144a213c2a107261ba4029913f21e20a640e281bd017a41ac01c8242884b102466442a1854201aa1e9d30708990a8621385250fb64b643ed8141084e10942f783d305423c62212c7db084e27c421287db080a014c03480371ba2109c292814122e21b84625833f1e4a1c9472d803913d21ba40a5808d0d7e0af437186a90be619fc33080e501ba3c2c86a902e884b1f6c202805300d200dc21385250282312c72d8e1d084a385a792c57d0c7a3042625c05300d200e401a86e1071a312c2be8c1108fa3c8e2398406989707c43748c4b1e4a3c8c29f8e1d017e03ac21285c29e4b1ba473d4f238b8a312e625903a884f014c03480370072101412184269e433e2c54e442780a61b842138b95149d109e2138a4e9e3f1a04371442780a60f3c2a4857d0a9614fc3ed8141229a101437483b7084e396c1c686a9208645ac1b8866f259e254a213c42726d53c765ca92d89e372e548be4f19895e2a7278bcfe10a1d3c565498a4505422b3a72bce57005e3682786c57d0c6230423edcf0d0fb603948cc83fc9ba309346e84f13898619ba786c7db084a4b2423c4f0b84863c1e5278a49930a129c52447db9e0e1f6c1fe4f078be63a762eb911c9cf7165c2cc86a89cb70ff47338e3b82821c3271cd0510aba16747e34e378b36449271ac5970b3a430a70ac19f226536c66d88acc9c230d4c35443e981860fa26eac5651cb5374e562925f16092c4689f85b292d3144c2878963898211ca389c59d0e25090e12482431c291f563ea8963053e0a744b4496392c60aa45884dd18492090c7084d17828217ca68aca45156e0aa44a64723a20a029222bc69f0be505ce22b817284cf0d0c91382668e27238c139807d05310fa61f487a28e1f1924799470d817a0a62263c065006e096215ad24d078108860ee84dd0a4d087e2ce8fc483ef05042f7408d8c7a4baa024c08d1a2202341fc8f0b0092021474e8f0d22e2490c11d80cd1d5e17a42638e7b23b209f43898723056901260468d11011a3abc68a8e7b07f23c2c78682210f1a38d402482551e0e087c74e85a70b6610340fb421f848617a42bb856123b209f4389870f0d821c8c10f858d062e1c32110c08d1e1a0fe478587010e22476474e91fb1e11012668a803700d202347578e7b07f23c2c024804d04423a742d381f70b65088612191d904fa1c4c38782209a2b0fe40468f0b098e3c322d7c1d301ca01aa263cf09088b102499243b3983a414c1f741f79f9209d203fc07f081a0fba08fc4c72441044622a8f1281f300d43b9408d811a0fe41fd80f9022203c47928c1b1ba904466e88c1b1e2d03e678f8c1b1ba503c691984090e52003400791dd079d02361fd83f90b5e023400780f108a200b4364872901f2047c9198f27022238ea08fc4511e32044471b40f9805a047a078c72901e2119c78a8f2324663c72078c0f11e4902362d783fb011a15040fb8467238a03e468a41f7a38a345a046c5af07f602340fb91c51a2e119c68a41f7811a))) (q (q (ReplayFast.packedGroup 6 0x107c0e1869909aa20341c481351276460c08884d7062e02c48d782f30976206c41088190fd614140ec80b4897705fc1db83bb090e02c417991af02220c5c4068389026a24ec8c184d703ae03f415880b5094b141425a890885630edc1dd848703860ee4909869909aa24ec25a891a816b0ed41dc83d71cae02d207ec3b724261a7c1dc83bb090e072c20f893b096a23f205ac1590a2e0ebc005877d0f021d9c3a886f5221a02bc3f888010fea225a058c11102fe0c5c0b883b724261a7c1dc83bb090e072c20f81c30d3213544068389026a24ec26b83af076a143422881d103ae02c4493891b11fa0f5c72b800b0efa1ddc3b3878f221a149c45286bd01a502c609a83b5077212cc48c88fb07ae395c0ac851703ae0e241d7800b0ef61df43c087310ece1bd48c3910d015e086445090870ff9002e0ac81fd0f9e12ec34a80fd239e0ac43ba80b1016a002a0e8c1fd075e0ed41dc8825105a208440c81d10d6a07740ac83d70442395c3c787770d9a12ec05880b501fa1b0c8e7431792761bc40d882f589562094252882c83630edc909869f07720eec24381cb083e070c34c84d5101a0e2409a861f1276135c2f588251006206c41688211032074435a850b07ae20bc32b81b10e661e7c2e8880901a60c5c17a45eb856e21d42f547498aae15142a9854d25f117ae1db92130d3e0ee41dd84870396107c0e1869909aa24ec26b89271086246c47e85eb0f1e1ddc87091b711951bce49d8871096212d449346f192760bcc1b984b51006141c40d43739212141c42142f3895624ec432417f82fe21020c1c2d90ca505fe0bf8183122e0d9426b847b121e141c27c883d11ca242c3b2815911ea0f5c3eb8ffd12221e048d786f323661fe20c1c36509ae0ed41dd850b0a0a13fc239883d121e242c08981dd02b241fc35e837d10d106061b681db0d6e135c2598323121e1f4c27c874f0e92239448586f10e8a1f140ac81831ffa0fe48a4417f90fa20f408884d7076e0ee417988690302245c28284ff121e242c47283730d7a23d40bf87f9017e061420f4181856e0db41da83bb08e60b7c08983110302448c3e942f388f6410c487411185e60444403883d113721f442048998b561782420c9030aae15142a9854d106b12ac40e48078222201c41a8111100e210444c849b10360444403887d10812266483887d825e41da420c8410936200a403c807080521e6248890490c30edc1dc8f88900f141c24f880282ff13fc485815909ae023c0bf811320ed0446179811110f91d9651d8a5d04f222743fc90db122104460888403892221e2088c8070eca044428288a7093e100a403c111100d20d624784951049201e1da83b71ea91d961798765121e1de624f88248ecb0bcc397c49708f7155c2a285530a9a12c440e440386da20ba1b9c15903ba0dcc2ab8027003a151401185530a9a005440e881507ae11ec40480d30d7a149c62d878f0d2a1d8c201447b87ae0e2c87485d1016e1d94158877908f612ea1b9c49b10f90bce08884d7076e0ee41dd91832426121c49d861f0d321a7c09a81c30376072c26a841f100e203417987330e5e1d1c41a882d123623f444c884303ae05647f488a501a61f4c498886111da249c1eb8372913324ec1db83bb090e0ee490981c30d32135448d882d0c3e04d440682f30e661e5c2f589270a0e2cda2f5c4a703c617ac28591a3126120d608888812426187c1db83bb230624ec24381bb100e04d440682f30e661d140e583b90d3e107c0e1869909aa135c4308899106a226c28884b510362084417881921c218441eb932d101d226e28384b5100520d644f889b0a0e20d244fc027003a008c00a8814913712b44704899a4260edc1dd84870376187c8c1893b100e04d440682f30e5e1d1c39981c307721a6426a81cb0d3e226c1db83b9083e009c00e8023002a205447388df03ae056444b8fe91131218628288609137484c1db83bb090e06ec30f91831276201c09a880d05e61cbc3a387330ed21d140e5869f03861a6426b83b70772107c1dd84d5112e226c44f87d3114f410c434489f920243a448f489781a61f4c44b489b914e226c44f888b87ae3ff2406c3b7077624ec8c1880d096a22ea403c311100d0dce3cb874506e5220643888758aae15142a9854d09664be2438c93b105a12bc4124861927621842558865895220b2430c93b1097242425a881a847b08f467e418187720eec84281811186438c485418183b605640c0411182220b4c1da83b71e1120ce8ad91a6822341dc43c83b507763e0416983b50776044478741c983921aa238ac63306110aee1a182bb0e2a4132403c3a50f6d1fbe0c290c28f9b0af418483070d32353a2dfc6990d11156e6e88f9a875713646d743738f9e1a4411042918a161a3a13cc3b70772175c210841681a7034c0d7886881a721a406992dd10650706180823682cf07b48c640d390d2059c0e080d283a3146c40c40d38fde076451d85570a8a154c2a68875112e146c05780d30f9a21847af92f921ee1e6c0e89015100d07461dc83bb02b2055c44090e310c9034e3f784d701a6023c43840d3909628ec43a80af112e07642ab85450aa6153406982ad11164c8c97c86af1375034e51d8875015e225c0ec85570a8a154c2a680d325f24c8c44585cb04f221c20e0c86902ce1fbc2df81710382) (ReplayFast.packedGroup 6 0xbd40f092fc83c722d446b81e3102112fe2a68866876b0fd469c42f587120e2c1028201040639cc74a8ead04360a0c140834510be46e40db82878c3e2b6a0aac31f0626202a002c5eb0712081410182f506ba0d6c301865502aa06e40b083b511ba215c45e891d108a0a7418981db0436001414384bf09c623ba143c3890efa1e0438f8751050e40443ec88ff125246ec4974005876a215c30188bd06820e2410d85eb11ba0a7410281ff0402080c7398e0f1cd639bc82687170e221cac38080051ced0ed6102820306b605841da8830800b00143dc43b58bd60ed41b68866876b0e2430783b50c43086c423460f8c06217a1dac20103fe384c10282031cda0d6c0b0835d0caa0bd41a085eb071247d4433884710fe20c418984e503b631b41da8349005e15ac81a91d28c070814100820306ba0d6c34c92768663223c40284b311050c1e102820106620c1c0dd83a48bd7410c44185c98bd61724259888e8bd715642a385550a9e4bf22f0c769103d172e00d801300c634021c4c85b0402080c6b483888b9308140ff833905bd155e2ac82050a8e1554100854f011a1354197890c89ab0814100808d0ab2151c2aa854f0e2a2432266c715105512ee0ff8201118d0e261c4885b099a12ec2f0842e8713216c1c491430fd90e262ab884710b6172c1c484d509b7087419d88d889ab080c1008293037a45b21c4c5cb0a2a216c26682010406135426d86030bd646d4149869f0b9202a43d08389115d180e42d84d509b60abc2f842ed840a080409a82ed10be0cb418345f1840a080c75883431d31136e2f0888689ab216c2e584d5040a080410191b51fde0a4c34d8e61119113562668205055e135485e85eb11820bd447b84dd09b620dc98788fe8bd70abc82444d586ca135443145cb8976216c26688f90aae214c2f089210b96146c10282010406450c8da82930ff61a7c34d80a9038a06f43d08363116623141c4916d11ad0e261c482050402080c15786bb03ca3ac474c8e75068a0bbe1a382ed05de404a2f0c20104063fba2e8c61f061d155e0ff82011c2d154e46b88110936234a2a6c36910c51516418836710c51356102820306b60d740e2869b1795133e6518ca0899b03242f18bca8977216c8a18201227e080c7f78293037a4682254c6610d15129627590bc85eb05b417a44918d6e431223dc6bd05524312229cb111ad1100e1af835b0b4a32ea1ddc33720410ee67ba8dca876f18bc2c143b58d6218841cd43af9562346c3018d52875311547bd437388be114c7bf43179aea423217ac205040619b41b142f383ba13ac04789ba85631f5449f42798e6e1c0a110c69b0d150746319830c83031a64345417f9f0a3ddc1fc8da88223061438640fda66a14b2069c5d70bdd02d63b687bf1125009e05e925c80470dd489e401586d6420a005c3b70776002c00a8487037614b4379401580161cbc011890f20f2002c1da83bb08de008c41e85530a9a15142ab881d0016009c1da80150776240c0998119016337f42298dfa8047002c2668402801702c40c08497001602c43bc81808017002c05a91af0046034c07e402380460054283809e81fb02c40bf818081a702c40c08491016a46bc13c800b0046005404f8171099e034c07e83d7022102d605880b5030102c605881710de21bca0c0c89b01633da4005c00b092e002c23d800b096224ec0058525110220b200ec429086202fc20f400b83a21d24110801d09f21414283800b0aae15142a983b50a9a0ee41dd847305b60ea443482b1016224ec327881d107a239448587650c660db447a88b107ae0c5479440b18a0a007400583bb076a11cc16d822107520ac443485070a8a154c1db83b90302460c05887b70b8a3d6a158c917105e24ec25a89308303155c2a285530a9a207441e81811229088600583b507760b7423941d183a200742ab85450aa61534110893b106a240a110c84b09520bcc48a41d18dd2241a0d8c6b12189002e0e8800b03621de20e8c497001506c600e800a82ff12444704111876a0edc1dc8f6c81fb23cc283883881a720fc2838878803b0edc1dc80b504f246bc201850709f2007424f8803104220643f583d7011e36aa05ac4030a0e141427c8bfd003a127c4148803105e20842d5886107ae206451d8a5d1012436c3f5401d804e00740118015093e2052005c17f001602c6013801d0046005440a893b096a23b2005c3b702fe484c34f83b90776121c0e5841f03861a6426a880d071204d449d91830222135c1d783b5016202d42f880d3036207440b881d70a1e03f4493891b11fa08841eb878f1cae1ddc00540fd82e20ee41dd84d5056e12cc47d89230b9603ec31240d392760bd205ac0b102fe0ed41dd80b501a62ff407e8803105220bc28385ab0bc2206a07ec93b01fa12d41b940fd97fa0ed41dd84ad1262226449640d3a182141440184ab107502d60bf80b11276044415b80b5095612940bf8111056e02c405a84ab076e0eec2438135101a24ec26b80fd0562075c1c483af076a0ee41eb8e5700161df43b3910d096a24c4452892d0fae0db406940b582e20edc909869f07720eec24381cb083e070c34c84d5101a0e2430f893b09ae009c1da8015105a208440c88290d66172c307880f06be0d943eb882f0a0a206c0998f8081630edc0bf92130d3e0ee41dd84870396)) (q (ReplayFast.packedGroup 6 0x2c9a34553801619921f5c00b07d505ae005816a84cb002c132454d80164daa2a2c00b254914ce005911a89cf002c88c44df80164b5226dc00b25e1135600592f2899b002c87344bf8016189a23dc00b1b4d057e005815e828f002c0a342f180160bc205cc00b01710fa6005900e8767002c82843ab801644ba1d4c00b21290e860058988873b002c7ec439b80163f5a1ccc00b20390d1e0059022868b002c7dd43078016171a17ac00b1f6500a6005802885df002c2ae42ed8b660ecc57e92fe853b1824261844e850f19cc2994285806217f48e54283811a0cfa0e4c1c7039109fe22f83a8847f1384445423d86da31b210ec6611b49018e31a8062843700bc3dc41fd8aca4d020a1c143175507a603c835283c7176c1f4415b801609ec1c4909082ab077483f413783fa04da09ac60d26c102761ba8ff080c7152c982404988c6382a010c31522dd001600580630092027400283890ab2151c2aa854f00422fec141888310da1fb484d8867054642f427384d910ee21fc7dc921e8043001404e855500420fc4346804907120804101886d10e621fc1eb8e9f1d0a09f47624063910e018c024815510ce04d444190bf0e9e1e5c0f485470aaa1704436903d09b2056c43f4135826a0274443806303c6012400285470042155400990d70846170443683f10e522e4476641e3800a027428484d702aa012443388871106018c85e415b813a0014281868e82ab40ec09ac09d000a0dfc024829d097e0e241c582050402080c3f6888710ce02b42e682a703ca1aec8638e951ce630bc3a38345068e1b3417786ff026a174442f4063813a00141c482a506fe219a024c205040600144f6886307120554031809d02b601241a181e301c20dfc43382a519e5078e0058205040600144f6886300920d0c43685550a8e05542f385c1013a15642a780130d1e142c28183c524d235c475383f91d45012643685550a8e05542f385c1040a001404e801303c61a3c28583c51e2201246c441e382b605541028203000a27b44318063013a0e240ff820101c20dfc43382a51c3e08fc11e825b108d056e1028203000a27b44318155013a0e241bf85f1054a219a0aac063013a0814101800513da0e24010855510c6221c5728bfb110621cc1f8886d0d1a0eac43f413d817e1e8a031c4bf0fda0554031821b0a2e056c0f28389015a0e2c1028201108e078c402888f0d6e0c8c10e874f036e04ec09e885f011a21ea10dc005013a422443f406382aa17ac25f806310a2086c46b81e311b1086e002809d071200842aa90d7084223341f888cf0d1a23546d784df215223420aac7ed0bd612fc1c4829f02aa09fc10d88aa8507108486b427f840a080404681550bd6027400290c10aa50556102820104fe0c4418f8321099a055213fc7ed071202b423d827e8437086c11f427f813a00148608882843b0a8c1d04063813a00141bf809d000a0e2413d90c100c624dc15881e3126a12cc45141e3840a07fc19d82de80c709fc04e80052182006c0ff82010026078c46b84db10a2018c46341e3813a00148608205040627b41c48283043a0c4419d832d03c61f643a5874f0e621b7c14382ed05ea23143fd8823050a0d0c4ea42f5871212cc3bf87e885db0e243bf87fe850f202c45c84b311650a0e04e80052182081410189ed050e155c1414287840a080c00289ed07120a1c46287f7109e02b46eb42878712188411f4283871222cc45487f3109a08fc056824508f509fe04e80052182081410189ed0712232413f8855047e086c2ab88b684ff248410281ff05be209c19d84b312550276418809d0fda09fc1028203000a27b41c48a3910c621b45ca8873050646c426b84fb1b5e21fa141c86d040a080c00289ed10c60e242a385550b82440c43f84e31b5d027613f9043050e12fc04e885f0276201204ec86702ae0a1c1c482a30506076405680cd0716081401082010026027442f886d011e361c6b68bc905d60bd2143c867050607641028201011a0bb418382870a3221ea183c87b027a2012176c005040a080c4f6815710c50a1e1c482a3015a0e2c10282010d9a1d1c93683990d6e0c4438a888e85070a0c143836710cd0a1e1028203000a27b41418545117d0a0e821827f84fe0814101800513da0e24100839b10c620c4441815703ba0e7414e8e73068e0a0c14082ed10be0a1c433903b060e172a176c38905020a0c28a838b04360bbc42386bd05d90e761028203000a27b42a285c910cd0a1e28a83890716081410086bd217e1d3c3a381b7050e1bfa1cdc38911060e6c3f6903b23ea15642a385550a9e201425992fb067608721cdc0050712033415191f905db4c0c433427f800a0e24010801304fe40ec3f6809d05da4c0c8fc42ed9062080c6b7808f10d909fe13f8205040600144f6838910ce47d41cd427f910612fc28a8205040600144f683890716080443388310a8a07a435e81571cda3a6c74a827f05da06dc3a7839d06220bac26a885e897f0814101800513da218a1cdc5451d290bd69168398800b0bd400285590a8e15542a792fd067612d444742f5843a001214ec389040a08041018e9b1d5a09f473c40058bd60014433423f840a08041018e6b068639ba002c389108e0a7400285eb0ab207fc2a385550402153c44a8863097e1ac47398c2f1c4608fc1cd874f0e8e) (ReplayFast.packedGroup 6 0x26ba190c321064a267a48acd9907f63d4238fca43130a0c5451f45938bee1c7a046c5930119244e395806889cf00140d581ad006a139a488c4e70f01243e172844b1f0105ae0b5935c921b0b948b282c8898b1b4c099419188ee11cc0c884c50a1d137e26f9194891b12348a582ee921700e49a849098c72160a483c38f0591241653c898b094229d2481c33f0ab52406369810908e523fe1ae816e91fb0d1419f48b987060b2c45c48f991f2366a47dc017046123e61fc8f5691ef4c941e590fd234923d604688f3a64a4512478d17d26324c94046460184661804118427184e63f9c13848ef811a45f2476c48108e523ae21b898291cf08ac47048e58ae23f6a305c60b05bd23862dc85bb068e228246fc6810b32171246ec6310299236629f88d79fb6340a2a6c5bb0a99235605c925491a704bc20348cd81be2332468c08124fd233e23e86a886c70d8c1c144438886143a466c0d90da60bd2465c07b083d232615e8382918b04a401448c389b6192a460c59b083d22fe24b89ce917b3ffc84748bb893e2e3a299c0990a6522e633692c6916f0cdc54d48b58f3e19ba459c7770149219600b88648c6b15741e88635075122c643d8f1f079d22be0df81cf01cd22ae46392d891534aac4c946838d061aa2452cbc5037a2292453c0e301b6074a452d1170a921d92451c5b90b761a04450c6370d51225e1c982951f8e015444b483780aa08da3cbc017106d0e8e1d187969073026c41c489f8c660cbc328489d8622194a44dc99709622a2a44cd125080d225e38f823686c70b2c1b14837801a20da44ad1110c720bba23ac76908e9224e23b84730a1e10f48be488f807a4912445c2dd08ed2206329840690fb04240d1847090f715741e7463b8ade48fa31bc63b0c6e0bba269c16b09a521e613b85510591168e2d186a890ef0e0c13682ee90eb15047e248718e260a52434c59d05dd219600f814c90c7190c6cc435184d60d42352c6a906c61ccc31f435184f60e241c98277060e0d440e941d58d021aa2053c037014e07542ac82990032428a2eec5dd07661a9413b47f9830a4c4a02dc05b0ff121860df81cf01d9217e92180a08d2f1a5c090485b860e43f242bc50b080d21562e2865d05dd193626d864c90a71e8c428d3251a61213e09280b8909b1e7c39285c4909718fc39248479c7a3a22422c5b31ee1210e4f68fd10fe9069600281c5037a13540d248418ade46b20e0c57f038120fe10c85f70e660c0c3cf82ee905315bc414483d800a085437f483b938212cc8394839846e139c1a281d2906f00642a248358336063c0e94831904e38d435945c981c61722417c73305c920b601a82e68f4342942e045c980761e842e487e8905715b42e248299c6a1702413c03f014120963958064904708e43b2816122cd208612d881d8dc608e20f8c1f101d5206e1968bf490331c7c11c48158eee028233cc6730cf23b3a409c3470d0d20460df81cf01d520060a88800901f041c0a6480da3ce0b8a405c6790cee3e62404c56b221d201e1838486841f16441074803893e2e4a1acc35904ed20061758fa08aa7154c26947fd8ace1ff23ffd0cd089d1ff6339828724461872290c0710a411fee0b280288ff3120c89447f79e6605446fc47478e8e459a3fac2150b8919a621c843e87cb0f943349363083d1fce135816921ea3f1a3f8c56d00151fb61248d0e8fd711f426184c50d52147495147e980b201540e947d786aa074a3cbc38d06020bfc3cb87d58102074a3e9c63325bd1ede19d8652828f0cb40a347a181c60fa230fc5690415147628e861e8cab147432a455d8a3a15723cfc51d1cf50f4e28e83d28e4b147439247978a3a38423c0c51d16191dfe28e8b3c8ef7147461847798a3a45fa246c51d09191dde28e92b48ed3147498347678a3a295a3b2c51d1f491d2628e93328e8f147485847378a3a401a399c51d22111cbe28e916087d314741f441098a3a04221d5c51d07551cb628e910a8e57147480b471f8a3a419238bc51d1f6d1b4e28e8fce8d53147435441d38a3a074a26fc31123e626ca253c51d260e492224dc6510d3218bc26f8688891f123c2538a7f093629f2253c4a71025123e4c6898f091e2642350c51d0c3e0f3a116c36d0459084636982108a4342ac01786d28a3b147429086a1255d1bfe62782ee8de7007c13b46f1805e472a374c56b14cd1b0e15291368d77127c5ad44dd89ba13b45b346b78aa2150c2e046b38ada170234ac00d240519961c7851d0cc61572291c3c1077e00347fd43ff8bc6148c1c983fe8caf136481e4437886e25ec1b4897c82874a6c1118a05042608540a183b30ab1128e25184ab13b91956019906a8b2710148a244c7898e01aa133c5fd0ace19d42c9861b0f7e1c4407782668ba30b24165843889d30fec76d44bb89d242f2033c4e50ba1006e21e84868027019c00d81ff0402004c032825a80cf019c25d88468c4f48d42f9423f94f608fa312c1c7037e457a310c72d13f2244a30fc05b21a5183e04285a704e918360b083790365180e06380288bff026c74445f1a2ce039a2f5c43d22a213fc8cf44bd82b20db425e85d10f02054483e45d182b212f42ff87d28b9700ec2e4c0772259171e23490628af313e429681bb22a1109e27484268abb15e44a0400b801638e22acc00b2281035e00580d68aaf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1236865848c839316f40358069121607248bc91c522e2013c2a08a5b07e22e5418f41c980d603340e4806912161b244ed45bd80d60724034890b22f245c48e28541009e44ac2de83f307e2006c78d45bd8d9203344ed4359890e119c84741f18b7a0d640f845bd8d9201a21acc06b24222044034803903e6244a0f8c06b00d200e4485914d13d21dcc98c92d903e2240a108cd7d1dd60fe477b41c9a52601a2053cd7d1dd60fdc77a4069940a01ac8a680690392084401b87732336029a13bcfad1b19090e28390d484230724034806b140a466c1fe8211039201ac12192830e19090e3b98035039201ac108806922e2090c56d90668487050486182e706a61d22108ca05042201ac03481c9048609dc49f83fc84ef06bc05e8aa1172a3a32121c14122e201ac2e193011cb60ff43b98e35218600d41a68276839301a48a68a05039200dc3b982430672029a121c1c9006e1dcc16b8069229a281455a80a6839301a450281c906720ff403581c9065e01a44f491710282151438690c3006a264438b41c9940a01a40e48359065646f412188a9084b12d45294359839228141fe80688393072403480f922e201ac1088a05072606bc19f8141108a396c861830105fe24ec35485a506b107260e48339065e01a40358a050b7a06141fe806b0e1a247486141c993ce01ac50292c100d20cfc502806b22e205041fe8e5b0392430c71a87d111a23df20e4c14107fa170c8618e35251209da034c069006e2c32034ced522e20844034871f1da6241c7684069940a170c76881c91daa45c41088053084a01a415c803520812bf652d831e83933b4476a91710422072438f8ed3120f10248ee8e1c8393014c0348035187a3b5495189e922e208445028425057207241978f0d0d6e170c7ff8725120e0b920e4c05300d200d461e8ed5254601ac1088a050572170c7ff916b0cfe0b9419f82fb05fa0e440e4893a91430e44450484582820ff442290c2954305041fe83211f523f1a422d15d10891c7615e871c94734d9460e471f8e3e3b6a4eec1412185216e0c287248e3f0fe46bb455ba0a641642d7431386261c7a108c2110ca6156c364885a8ab7216c01c82110ee6156a42dc21110b6466c035493fa0123a3242dca0510b628e235dc93f0d76277251cc2111da228e44e7cf0d0ca1128e25189cf09622d4a51ccb691d650c4e1898aa10632267a464c2e711920b8a4c8c5a506a6264413b42118422299419c8a38814f029c1fe49db9af23b9c71385211dbd084610880391216276c5324acb8d3606141b149db80d2013c52d89a1052f127c565421184222bf461e421193b60a5c6ea806b019a2c3401a8210962726842558ac8961b01a457ec0531da1084650b8ec11aee38946e082110012332a4edca650c820b5c16582d9142e276a572cc1d26ca307a55ad0431d1907c605c81f094cb2b4425a89a0855b253452282ad159d0da65328a6b06d22a0a3d0cedd08be3b621dccf750772118c7814297852e28143d08ae5028201ac072919907fa1c34861891d045e2ad248ed067123a2eba572c29725263b44786864a8ff32c4c5aa8b39165e1fe44ec47a1852e28140358ab102821e848cd83fd0e1a2ad456dc62f0ca12ad644f906695634a4c76a47a18282281419783391cce0ff438691bf00a2070483391bd0f3e14fc3d04297852e01ac8b585bc951719243218ebe94f74c042e14a778a96113a51cca0510b516f650285c2842335dc6e08e25005a084214bd29313ce01ac5458a050b7a0a5c2adc55b120b29e425a898a852f46fc02891bd20ce02f429f923f052d16f65458b691d6616f46e889048b7b01445b4806b1516281475980f914ee451471a8fab14f627a403485bd006a150c51c4905882a2412545cdb1067e281403585c314f707cc1c887e3030a423c5af863d0e4928e65af899b88ee11cc27c844e914b06140ea485b9d022b3a199c333264d1fc653a87f09053245c414449b8676126a0a1c32d0285002e53a800a8ff3078451c4265800a09923f9c28b11491d0e48b87f88ccf1d0c42d44dd89d613722acd1b50ab10e6e53a839a8bb7199c4cd43e58bb60f92060c0c10fe529d68a1801294cf1304233854107e6007c2a1844c94af16ec2dc891700260bba2c9c2190b2528ee22e90ea9473173490c4753922e1d4a502c91700d5247e48f8ac48197032c0e9432186424a1a4fcc47308ee140422749db9dba3abc71282851b81275622d8f7e899b4c3426649d18d9209820b5c16b03a5042e08581d2812302448898ff6939f128c4ec49bb800a02e24d9ccef19fd266e162835c932f274424f8b449303260424f8a289327231c247499186ae0b924c4c307091114861fc85209307064478b847692fb3e0c84080b092f704241e94941a46a17ba49fc4970962276a1d4c5bb07520d1c88848f391e6105249dc0e501ba074a473c2190bee08044734895912a1aa2498c68d15ed24be5848369156924b61718377059124ae04183ee846b1fa411a49298132026c01448b582c622d2402c88309622012493c1490a6524768b887170cc6238a48bc917235e2466964831f923224744d54313863e0c4c4cd4923a4de12ac9544921857a18a248fca1506da2c2248ec9192269246e092812b005122d60e381c902c222d248cc4970962269a48bd1af1d190c861908ac5063e) (ReplayFast.packedGroup 6 0x78627281e089df480460f44dd89ba13ba24dc0050935050e53a81428987166426145a1838a1fca147c5a1051d221e196806890d3080c434483f8026245c443483983d620e2352c38f0d49208e228890e8b932f142e445dd871e208a25ec5dd25290816102883e83c3078425e492186ee24822a6c54d0be933ee48b8cfa858b0b141ae4da1891218826cdc4b312f13636563924b160d021e0e181cb010d362e6c4817d02f635726c4cdd91e5605e46c54d87956e3ef45674a1189c628426bbc08f12a135d60a08871153535c62ce862921e535be62593650ab524368c0890c9733481c0519115059116962d286a896db050414a8a9a89f7255c57f82af158112a627d84a89623129c2394b0f8e4a11da543cb110c1d0a3e1479116946b28d42718b989467426429a49958c922c3a26cc4eb09b228ca25fc637097d244e16480c1047112563218f5086e711a41b9449389262a1c24a89948927124c48944ef89de2db23a0c3c3077e141c0d645df8022010c3a044198f4610642ef83d08e331c647794d6d8c863d9a301cfb50b5e180a6b0cef90cee3bd24a4c949090d354e1a38b2488bb3bec6e5845d1e05353e9928fcb185d06563218ece831306540c4872a9a9700448124d1b8aca158c72e4d13867601a267fc0c308391036228840c99e7014c95146078afa181a60fc0131fda155a3a9c0bd20a61d4a1cdc39b17e924de2588936973711bc679844e8737414c5cd40c9a562031406483cc858f0e6c1638cee9737307c992853f25ad2db65b684e3173533ce99484768fdb1fb46754cf18eca096a677c15b052532ee1248ce6994738f43b24ca1a29645f2488c12b122127e648089f886e71da41b94c6d8492337262dced71dba116476c420b9a96082a627d13f0e1a10b2625d053183a16ba61ec32f1f69049e71e81271d1130c60638238881b0b94206904a9037206c2024c2f82723f7c5fa40cb8fd20bfc0654c1fa0a64c941cd924105252356111825a825b08642fb4127824e04b446a4981a4f23422370c15b1f8d10de21b84b50dc125fe1208cf08f772604258849712fd180e20282310f76015420f40c38186180a2f2c79f0bca1aa2597d1c70a690bc61788b2e97fb190c29a4bfb820e1de25e5d31508592cbe1e38908919f3f8c5974197832e062c0e944c38cfe18247894373a696130c4678372810f021c1834bc98ad647c47fa4283859e0a0a5d5d0c108612e461a3868a888f19842234b5f995633743788d4486e71da4831427f86e609fa4e9c33f1fbe188213fc27f1f050ece0f085cd13a50a6e00285db06b60ecc14d4b4d801a4d3a5a2c6990d3e225259fc08f01a123fe245801b0d3223fa334c6990d3e1a8c44a440d8cd2479a0b5c59b081a05aa379c0a30256064c40a45a58b4a0d5c3798778967b097430e4b3b84be41c259cc08f19512cde4ab808f142129e628e81d30d42030c01447fb80320f423eac07d0fa91cb639687fa8e071c0c2b2920e9317268456484ad15a10c7653c831d13152cd61e583cd0a9248c24a1c62f12852cbe20681d2929724cc90b894a961b19d45694ae79d9e3b343398eca8c17182c4e548cb80ea232a540c25f0c390c8e4a5895b064624ca53eca07011e252a3ebc80f0fad265e3428476917f265c25888be925b24b41734a1b9e723cdc1fd8d8c93af15a48018ff4931b29f44c684a11501272e16f920b05cd23ae2ec8558886f10dc47589d706ce272a370ca1b0dc11876329861c956b48146814aa18fc6254a541cc1b0a5929fe3218f488c3b1874535c425130918764c790090642187252fc5891609287621e847d0ee528167338d0893d339445284279a0ea1cb482c420d865209e410649c3922e49d218dc31b1385277e0cf80a292fb4c944be49db80b6107a4eac3d12562491a4e6c9170855269e7338d02931f194c746430d8c6e0c324bec415079643f42be830c928718c41e8431d863a297a3fdc66b05dd0c6618c8b308c3b1fec26f429b838a0a6a30bc107059110e621c89430a1914d630e85350c2d1f660f087d8918b04c44624963884e291249fcfb525a2296a3fdd0471a390d761ae835f04d61fea370c6e1166a0dac5a6491da1261a2a142c4650509242e4858b3a922712b44c7490b939a128459f481195761f9457344bb950629ac25d8a7e8dc3286c50e42c185820b92034c0690dc2014c03580e118ea244c034806b01be242c8cc8810922701a4370805300d60384770481180d601a448b88110dc1242e03580690dc2037c39580e100664a64297c52f1d19241e002819d26b5240e48b8e3b07f922a60cc818d03a5042e1ba82e4820f041c08540b192fa02c423289d4893b127485d89ae893b127425a89a6908b35846ff83f91bed1dce2cf83ec8aa347ac2a88d128e3f277c5ae84a116dd13a66bb84e91db11c5e38f8ed28b47258c23b459f8b3e168a229c14121860ff2224c4c10891110e0a08724821f092472341038206043a199c633066507c6221847283930e44319879e80d3072403580690072242c502871703e245e407291c5225645c43b9804f0a82114c1f983f107fa006c5ca919922f91c5e0e4806b00d2242c50281f122f20374895917113d2013c2de84290e2e20461fe81410f2d1c5e1c6900d20860dc496e893b09f205ba2dec141083d07c603580691216268c0f8908b15f9)) (q (ReplayFast.packedGroup 6 0x342470c80e902821c8c01f8d3483d3101c5a38d09122e26dc00d850f03d105160a2807700c62d1c88f80e90e8e03a412d832d0472206c29f86f683d30bcc6a64145828a01dc12d8225044e018c70c80e914ea02f4172833711d2203c01f8355122e085c07481e91c32447c53a85c307060d8c2b9826d03e1051603b82e500c603a448b814500ee096c112822700c638640748a75017a0b9419b833b11d2203c01f8573051a0d561bb81852272430c2d98852851b03a40f482171c32447c53a838306c609b414682ef112a11d4310414d803e0b0c471406380c63aaa0a2c1450b85018e48b8063084601dc0a68355216648340f9832d05ca0fac651825a87d7036c12d85dd17f50d5603b825b044a018c48b814d0d6e02f490687f103e63dac46a85c306760b940c28bfb21860d543eb85a5114e12042f2414d80c6245c45e414586ee061410f90c2824f2a745628ad1160a285461190de80c70cdc03b825b0676018c02e858124763a32031c0631a06049c07180db00ee05141728107065a096c01f8fdb0402150c41482c9044a0304014414580ee018c19d832d024e096c29981451a060d9407180db040200fc94f869b114e1fa43b283c50afe1d0c494814d07d612142338db1115a342c50784eb1b350516299807700c60cec093825b0402089468180e301b600fc94f88a7101e05143a18620901f4a7c49480290e4601e4565453380c60cb409380e300ee096c299869b11ad14ce031832d024e01dc12d822503d2340c07180db040200fc876929f114e1f8c299814d0e8721f447445338a660c1c03c836280c70cec196812700ee018c74680e301b60b94083814104b6245c4078da71b4a1d0c414c53f0a861774164480f81c6036c172810704b608041129105218600a41aa803f114e203c4a988ed0b49018e19d8e8d06760cb409380e300ee096c48b80631b4e369434d87439fb6350c48b84b512a635ac611469b8a7e15cc962876480c7096c0a08201044a089c88290c30846038c06d869b021224a4014803f0ae612744a980631ad621da34dc5e521da00fc80284708bcb11cc4a941e98d3607a4861412780ee096c71e89fd065a0cec75581f308463dac3b29325024d142654f8ac7054a2c1a26cd257158512f64898028880707cc7464127a2961272052c4d9146901de0ff824f024e01dc2b7832d06760cdc16b82cd0e86029488f84bd0a121b3c2014509922e06cc28585c288071c3488f8403122e170c9068d531a12369c41d8f58897b049c03b82d7059a093c2b78743065a0cec19b80a5223e00f448b84bd0366170c2848406897b1c345a388b303e6342448b8ff2814b15bc3a1870d22b200f40ff8843097a3f3405244eb89d6283a052c9170d6e170c07180db105222cc052886511da2c3a25ec56f122e17042cc85c30e861c3401e81ff23c212f42f2818f0d15179604c89170b86229c0d98307109512f625e8ec1142e282a25ec9170bca369c3fd81191bd20c3e839858513c501de093803d042a01dc3948d3480ef0b3410a833706760b5c093803d049e07fc6a0872901b612f42288077061e340203bc07708ee02640a080e301b6140441a8307162101de6b48da7122e1fec052807706b6348c83989e314062aac1b58ac70d1e141425989c0897b01e48d480a502c212f438684029053026423b8835060e27e23fdca13140d179648b8a96824f17940938045808a3f322f2c127122e170c6a08477122e049c2b78d410cfe141427f88290b8249842cd8917241a1adc0748989085206f420f84730bca1fec22746798cee19e478245a39e0219d478141278d92350423b8d03066e093c0a0870d1a8207fc16b812713fa38f407489171b4a0cec1668da70ff2168c307807f06b6074c294883b1a45369e48b92629b4b2adc9468ace94070a945018367151d350619d8952952f050455d8ae90e1a0a9454b4cf188fa15f4302863e9377447c67841a1834226ec0cb484b8d6e48344254cb98ad2433c3de4c6da6423b1a618c6630d1115762ae83d0983f31b468143e18ee201c41f04453922e114a509d2f714252f169778ae89697080402e80289603020c1f8487995fe161458043558102041c1aa887894bf032462545db9fa2176a105ccdd1d42082c69f4a379206340a495cd7123592386470916914bd1326264892a8bcb11f42f248f991f23d724c4c917131203a2517c5712389287e2b18cb8942315942b185611cd1283e57b8a11159926362b685c124c248347e6859b001a45524c4cb4b01cd176e2ed82ee921f245c94748e1a2d2294a456cac5142a2b442528b0089ef05e427b48379a82012c6554815a14e471226cc52509b21daa187cedd1d2e3abc1338eda83e307c417740cb80260d14065830e8997132c1f743b59a760ed469947f99a7634cc1fc8ca88883007c22089888337028c0cd88148da3050492e8a9a84ff49941ae847d04fd0d760a08a9b07261aa215cc2b90ff1031614c80c506b90ede2f683b714ad144e82e883705290d761ae8870816f02b405b894e89c31b4452244dd948a28f45208a471b5e2932249cc31083d092e249898c821f092c126810e849738ac1258eb68977164c11c42f389ba283c50f8a3709c228ba0dac2f3036a22b20f8c1f10a250da653983690975021e04384868fe70e4447044bd840612f23a3c7470d29) (ReplayFast.packedGroup 6 0x2242105c053228d0316381820880b70f1c245400b80161b3c051805b061e4b74062925905ae270c67d819906ea063423b842b0dc6087c829820b046a0cb43b2420b84b6231c6068a1706d10316005805b04260314196889f20e216ca062c00b00b60c3c109842b0bda1b3c90380130416223c83882cd007a210c19d92cd0186107c06284068417002c02d80a3061e4b74109842b0bda1b3c34a82e5105e082c19d825b046216748ac80790b4a08cc44c85ae846733c479142318d2a414c5cc881c841720bc17282310382169410542318d9e44fc6068d0284270c3c2f686cf240e028c210936f215207bc83c90c124120f4c0c786e31f021a841b08d3e8417180c8298ba7046200642e84169989623ec1f9410385ca20bc164872d20b61b8a062c473018233c435440c188ee130c239400b8016011e48c8e8c80170304210800b066e0cac80692dd2646410c26b868505ae0dc43718233118e011c86c84f909b9011e52289ff167224f2005c0c10bda108402d80c50596011c2b68fcd11be0034354887b00163f3400681c121b242a4008856d084209d4964862f0c5a0edc43488b9089e20da005c56d11be1aa486c82d7065a0cec12d88190b26002c2968471037a18143f8400b8d0a32fc0054047818a0b2c16b80c10842016c023810304ea4b2460f821282070b5c68d823b065a0cec12d93250bca254c24e8997215211dc21e83830dc614a429e8341041616742d0835102d1031606085ed0842016c00980c50ada3f3436490d90e820b94081824b181a0a0c83d87db13fd0a0e2b6884d0a0a1a6417e882b0b3a225a125c5ed08423f340078cc90d9220bc17280110ada1d0486c824b08e20c5c141833f0bbe4b243ff42839efa231c4ff424b8bda3f3400686c90ada213417e81c1067e231c96482139496127c4c24103801e3324364882f05ca003486c856d065a0cec12d85df264a002c2968471219a06e40dd85cf091a1674335400b8ada4bd442686990afe206431f917b0015031606085ed00b60314081856f059a499c681800d181a084c426864b05e5084e34c81c1053221c40e2835e8207031406085ed00b6011c172882f1a063034081833f2592048c4118897029a266c948410385ca3df415f88ea818b016c19d82f306760cb406085ed00b6004c29481030ade0b341278213109a1a640628d03111a348c654824b230242a49b783d304ff3e0414441038bda004c02382e5105e096c4868d03020622346918ca90497331425a817712f1040e113822512a6040c25e4101860208ca060c43100b6170c216810114020302080c5c31d061acc86c859b0f3e14143f18471037a263423e841e8183170c02d8d6b01823ffc29681bd134e170c1bb8fff085a016c2d4832d0676040412581410bc648a415c424b8b861a0490686b703aa092c31f4101a0b20402125c41f04fe340a060c42d018215bc91f81008183170c254805b1ad60b9421f8f8124ca340a02dc0c10076491437989df01464b340e5830f0bda4b7482e812f03960b6c83c842b083e206c02d825b118e192c141824a861f028c0e1d29708610306060830f038617b416782d91d1a4b2419c832f02462ad46068897019216742ee430f81823aaa0e1c43101830b6482181c3240a108406085ed05b60b3c16c82750c824b2419781230c962ad43b3862f0c5a30342898a57263e238c9b2835f037207140b0852d094e14441d7845116bd09d6299833e838703047338ab48203414c54d8d0281830cec16c82cf05b60cb419b80c10b8648140c590c10d16198c1878d228183108412d9325240a0304080818b8a0a254a080c4a90a5a060434581bb091619745cd927a8183481413a842104b64c94371869b0a5203043b282390386062c0808017169a23fc24e427584b6004c13a85bb1ae2089c6a9895284eb108412d93250dc61a6c29481690183089400980c1025e254a060c953118a03041f541698b3a43cc13a81690ec91a6e83c852d037206ec1f5835f0d32122c24e45f18bfa2f222eec42b0bba35bc88b45dd8856107c6b78ae48b673df4455453391ea1272290c0bb0be113ae7178f011dde14846c044a1825211d648b88e0880700fc39143eb886e348a094c33b02510d5635a835486b7141434741a183d606ac092812b034104a6011835b05b2254c0028129026202e420180e686b73a34011835b07d600140f9803b168e03b442788b286b70d6c01180db01c61b4c16d832d07d6001401d891704b6172c2e488a70fd200a403d84290736414c98e841e86b7008c19b82db059e0fac2e5814501b6038c36980050076096c3f493250b9200a4494835b1e5a1f8c21b8d2487d70b640114363917627da136c26d06c62c6c25089b486c709b458a43558d722c12179c47712a50a3643382a5107d078657d81e1161109b648b871f054a242a10bc4b5024d07a65ab84b513b105160f980bf084603b203bc893080d018e5f287288047018c196833b028a0b2c0f48077122e07ac011850b21ae101a011c57b00461a3c074c6b7059101de03180e9028a018c03b821722ce23a448b920d0d6e0b2c196825b122608e44188d34842f07a40a282cb065a23a40f8d0930d1107a6031807703e2085c0f481eb04b60cec196881b168e32844dd41e9842e01dc03181f104b60cdc19d881b03d1085e031908a83e3))) (q (q (ReplayFast.packedGroup 6 0xec0c98545104916960928193030e151401d84d50ab20fa467745a395ce19e42d145a185b62cea2bfcf3b1e6e116479a45598fd22aa458585588af3067c3474545812606fc54191c100760f040e686a308d62c82299d0c1126106864b38051069d01f603e81a08a4301c48ea45118252098226eca0313c50e0e0eb81db133d040634c8593020109e62fd86fc82db0e4c2dc85bb122e004c2f68383168a0324829913f14be092c2ad822702da0ddc13c44d19da2387468144bf8b7616e446143d387a63dba25ed35508dd12365a284848907166442a447784a601a2230c177065505ee230817b0239115e5de9130889f29ec54d44438016455a219c4c1183910a612a89e6873b09540944357920630321a9d3690c410c7e4168064862f15d42f7430595262b3c153894c8607245c4ee8da4860341b432e868685df413c34342c7800a249c7d7428f805e47f490e41ab805e32920d0c353051e1aa20b1c23b00d2137a0aec1cb13b502966bb8ac8804702941098022829b0c5c19540c198863472011c1a1004603042b782c5029a3ffc29485c305be0b9c3f1803516fd05362b782c502c6096402880a5228e06848048163014a008c060856d0ade150c2d4847705ce0b8c1b2815d25c20b1c496842d029a414a0d0c0a5018210c20b5c9cb05be0b0c1ab839c82c70294141415d8ca62a6c3d08a8b163e2d045c490df144902962b780a5058a03042e180a50ade0574094812d825a096a0aed16b014a15b451b916b014a008c29f815d0602070419f893f0a4207cc18f415d843217dc29f928b030a192c392815d211e4c6a0aec185264a48cc20d8e8c814b03042b680a51ffe057416c8d1308ee423c203415d8182170c2b7806904b208642fb8653018202947ff805f00c2037407285470a86150429f8377114a2f2c0ae82390c7e1fbc2ad88d1090624ea0aec2190bee0c140b58302814b01a403080e5004603042b780a50ca640c42e187e31d19029606085c301ca344c5508e8c811302943b540238182170c01182ef0a8e10cc011808905de07ac1c081aa8047022422182ef018215bc2a385c301c2026c04c82c50046172c90a81810c96057434e868a82bb038409488fd114d008e2b782ef01c20b1406085c32182026c04484430ada150c23b8625004640dc0b1929f02ba0604226864b13a5022617780c10ada15bc2a3853f0b86430428581a10112067c0c780e10136026463188a7058a0c1c094928b1325068617780c10b86430428585030a8610a495e934b089e19fc7ff81eb0a8e049409581850172216c0d092550e560fac203444f8d4607348e08da088530bbc0f58547038a10a40734443818218aa219ce3d0853057c03443038d3e3c9420f42ef858e03045d542c78b86030648b856f058e0b140608035032301a46ab8258818315b417784730ade0b1c16286530b7617b429f82e323d210a40c882bd01821aa4181834f84b201a20c8c2e703220b8c23b847323ce0d341ba834f12d2260c3524429858a194c29f8421201242a470e88c918863cba177c2c70ca6254a163c91704250b16130861c853705042f78a9a82cb05944f3861c82cb03ec127800b13ce411c829885081f715bc07d8aa510e103ee07d803702ca0b5c540416581f600dc540856f059a002c14d40fb8ade0b1c2ce80fb0bb2170207dc56f058e1674933855902ca053407d87f4822315bc53a9071007a10cc214821f0b3a01e43318377058a044405042c5844a089c16282ee886700f42b78433220a170c48b80a0886717649894429807a15bc3f79207154a1b821f5c74911b90f4e70e8d34878f2b8c9648952876f42a41d7c9cd08510cae1958978875716e42dd84be87070e4c3548737068e089c376436984321c321b0c2130bdd0d462fe80f70d2d0cae195849f14190cae25a92c914290c3e034861c85e701a407642c9906643ea15ccbc51b4e04643fd42b3893e2d42144c49f15790a0e035861c84ff05043708c0c84eb13e421e85790a5a1a64268424b819216ba005c63b0726245c00590a4846308c41098d34846736dc2f942319d560cdc19d832d042608c412985c3046614ac2218ed484671adc906863f046644fc54d8ed484671a7c2e1920d2486352c6648e1d12724b4c1e989488463084c91584571b6e1aa2109c00b0bee086410992930d92096c61042138126002a0f0cd131d1905be2f683a88017002c035833b1d1a019e0058067020700cc42f409d923a0b92033c00b110e019c035833b066e4a4c9068cc7085a44fc54d85c31da2014c8a38d6b12a5019e0058d13084217b49498887002601ac6a5924304a60cdc664806703de41e485490c109fa1b8c65f844d1c3a040c34c863f013a3b44438801322ae021c095827e82071e7c35488b50cde0eac8b140678842002c94985ed00d6094c68985e70026019c2dd85b902060a6443881bd0e6e1f8c334927a8207179c03385bb00d6094c9218d130026455c08181e10939040e9218fb11a96221c00980531c3a21ec4588665228e19840b7810283c324241d440679f62346c921806b04a608ec6a58d13110e0c443718cbf1c3a084c13d8299052a1e5c2a281cb228e00ac4c886a90c7e121c768843312a610f472a8067056626bc0f08a1480cf395425a82b312f226a403389b084271b8c70e806b066e344c768888d096a) (ReplayFast.packedGroup 6 0x53e61f8bf90a8a2f1c0908c2b059e30a404985fd0c861bc422f8c1b187504860a78c2902422f8c8f48c39012630fc2b1864504f21f2438581fd0d922fe2090c3110bee08641c8838d05aa0964090414f829e15142fb82eb048a0c440498219071e06fc0e38391071a30fc8e6864514c6096416e91e1185a45cc839414f8bee0bac5f1831107221a8c328864902a2271a090d1cd0fb903be2f7835c813f0fe40b2407b910a2e847c2400b87c20b5c3648d2306de1b2433c809f07c20b6c0058d3d0d9219d42fe80f719ea099c1a182bb08a21194544814f03f234cc69c84c1195205c403d850c80170dbc36483e105ae0b6c0058d3d01de04842a940ef82e2093c83d400b80160f843648d3c80170dbc04f86790bfa159c33a800b0f7e118c30d400b86de1b2404f83e1001619e407790dd068207fc65490e5059a34da1b7c6c907c2002c69d435f87f23fda166c4330ff2059469941218cea159c04f83e1001619e416b82cd1a7211941338cf50cd60ed4090424f807a462a0ffc8750cdd027e36482cd07c2344203dc03d204e01ec0a2809e83f30dbc86e41658b2201c481c911303f104862fe861b1a7634cc3e185910f5a475c68140b383b6315a022c177005a03dc2fe834301660482005c4290d9201142b782d7059a07fc0b28337049e002c1af83470bb635d46844165808a15bc2e98165073a011468b8d08808b084c33c82d705b6011483889e70b4a211c65284611a01011610980450d150e769288d0886bf21841ce42b9922e0ae2005c56f05ae0b340dc84430016084c040892b21e648ac1af46978c860a922edc9ed175e176a345c093073916960dc85a48cf30b6c3648dc1198a095407c8df48cdf223c8f1839d205119ae2d38a391f890f8612a806883a30cbc0e843339b820ccc11d806919790cce6e3856d1b9a15c46da83e11b96370c65e80f11b8a0ccc24d8d5a87c315b46e685711b6a150c33583c1056a43b40088dc91ab6299c22687bd1b8a12dc38083f907c119ae6e382a508ce37242fd864308a2157c30c85711b6a15b46e68be30f921c2c3de8d5b066a32f2334c25100d115465338467078a003c00885508ccb15a48ff87748cab11441e3464d80f2401231ac5690c6918be317912a8c77142c281843e857703dc2fe82ba866b038419a463582e61f2a317c0e1025e4002316d23726e918ae23390ec82e71c1c3da8709006217ec0b982788c53245c8bb44cb8a8a2332199c569066501f60e7807c8883004422043e98a8a0fa20aec69f02b9020e04184ca8c4b49140dcc9170371080610088388c170e3c3eb46078d4618d22e4c0db0b9118160f984f90a59179619688f28bc719844bb436186c217ca1e9c32b207e24f20dcc1b90bbe422a0dcc5e303c2178c90685df04060f4c2f281b9038a11ec17943d3a526167413990591f960f4a2f2d23f0ade1adc90685c30bc601a41a7806100be4a241bb816b0471178e2ef923f0ada34d22efc023247d17766c58d891b2e05dc6f145d98912121c2be83ce8ba315b491244c7898e097a2e5c6c91a6916ce171834d23cd0a961528e008b4b40ec22942a5999e0a946b18e091c06126e07083e38072441a152ce09199e0a946dc802f0aca4a4c70683e30f7a1c0438487050ee21b543d6849b1c050f8e66783a7847601a2199c3f900e21ef4107859107f20a3c2728cb8800f1ea43d987710e16001c10442a580d209446dd82551bce16942e585b306660a945614333874e0ccc55382eb07c516ce2d98dce854b172c1288dbb04aa379c2d28dcf072e37cc0a083e305a20bac38a8aa7055e0a944a3870d1519172e2d28dcf257616ce2f48e0d252638022d2c917165a01a412a84c700a6380a2d0c251108203ec9818a9a8b0700cc966449b81e216c470244938dc632fc2e288690b360e6c8298492846708cc1a3433592ce4004026804f106908ce48b8213214a15b4394800d238a1b2419688210183030436485bb238a245c130823304261b248e2825b04c21ca400685f3214a175c8cb833505f214ac478423381821b242dd91c504b60984394800d078619fc34282190bee245c9398213214a2062060c91701821a14282849b260608cc215816d0e6a245c06086850a0a126c2dc85bb046619fc2f6842b02da160c76082132606142c54590728b07245c00988a109360e3c39b8629112a181c76840c181820d1e48b823104261a9c2f940c1846617b42d286810cc6030412c88e70c1503062d285bb122e004c1a38699046617b406082510b06014c26340c18b7616e411985ed2606168454088e7018116962d2888b0d15169611985ed0b76096410c85930bee295c3b484bc8b43245c009864c8ab31e9c3da8a1e829b06b40a642059fd6081420a4553835a0caa1a9c5a314a9070e05182dd06a60b6c0cf81c3266204bc8f085530f42168c5764553a0aa0a6a242d079080d0d4e2a282db030e064c1a98125025e0b5416e8013007613542ac85a507d20944370814123c2340a1a9c6550c39070e0888193030e151401d81c3104a16820e1c2dd033e0d4c0c0803b259a061c85a822105b641548388457024a064c00985450fd200a403a84851536070c76a4485825e239c4bd8bf5090a24421a9c2db0ca600ec96690710ade04bc0c98187033e004c2a285b304be1fa437190790472154c1a945b3830e)) (q (ReplayFast.packedGroup 6 0x12c2318bcd00e2318428d8517008a1c1c3ac83b10b1e086a022cc61179a01c428d85170f6a01143ae859e808b1c2c022859d0437086c5ff856f03f7155c61940458e161c6c3c385a518ce30940228fff122e30cc3c6872717fe09f460b8b2d1759011661287870b4a319c28b86c526ea31940168c5103f605dc0228bff06563114826856f0a660d042e185c50986479c28682e51e9a18f46a845a58a2e14541fb933a809715b48e29205174606fc2ae90d908a215b48e2804b173e145c28a8bb317720fdc9ab459f876214ec0ba404b837e3f342b691c525ea012c5cf455d8aba31849498bb48abb15746199293175115762cd80230aaf050428d85190a2a17042e285e7107e1434330836d15ae1084578450d8a36145c28a8ad908422bda025c04b176d13d622a8c6489b71e2427a421f8e161e2a0fdcc2518ba136c3dc41bf83f606fc28a85570d9e15742cd92090b8215bc10f905318c20384211850d26122bfa2aec557037e07ec2e186cf18660504299855d218640645f3916b0571157672985170a3214545788e7115ed155e0fd81bf043e170c2ab920920a6028c1bf8a9a8aaf028c299c5170a2a14ca0fdc1fb043f1b3c61941fb843e245c0df85150aae0ebc82980a325ba07ea2abc21f0842482448b83250a36145c28c80a315b22b5c34690a925922b8456a861115bd087e68b8c36837f06fc0dc8079104e30ca0dfc1b90a2a087c2ab8aff12ae0abc0df85c306fe2b022abd297037d087e2ce821f0372080c28d85170aba028c2cf84212412155c56c459f8282145c28c851515e22bdc336802306d915768529158864b0c945df45578cda3d322a9c11f06ad0c961928c9d252631ba26dc75500e50c965df8c6f19260c9464580f119010c9626d8bdd07f20c9226dc4db1916154c64d83f50649154e0498c9289b7324c0708582864b0084620431b86361a64668431b8b7216ec48b85d7048a004c1b684db24f50c6618c832506350c6618c89e08a8b01a4188861c8797147c1e582ad02c2411228fc2eb0799041e0f5891b0bfe059408380288a3b1f8401044bb8d5a464222ec4bb04b50cd622e83351b921164152445b82823f1c54d404980922abc152433588ba116c2328efe8127024c19a45118126185a262c0930989143604985108313024c0c444e181261f52246c09309190b1e04982c682df024c0b74129812604a2253c0930ab908c604982308943024c250448b8126212a0cdc093033508d604982348197024c06544438126228a1b9c09306e5065e04981968853024c46743e1812620d21ddc09314f10ea60498a1c873b024c48041078126041a1ccc09311510e4e049859e8723024c3b9438f812625ea1c6c0930751075604981d486df024c49d436d812622521b4c0930d050806049820086bb024c4534357812621ea1a1c0930fd50c1604987e88607024c42643018126129a175c0930a390b96049879e85c3024c3c042db81261dfa16bc0930ef50b560498778859b024c88842bb81261dda158c0930ed10ab604987668547024c28f427981261cca084c093021109b6049872a84c7024c1cc424d81261b4a122c0930d51074e04981d283f3024c0c3891b032614720b3d05f01261aac3b4414f935e16144d6406783be0352010c24d15a2019c1228aa3049e05040fc81671342053c19b8ab71b0e0da4010424d849a093a033c24f03f20cec0498917049e059c6d881f700ce4292122c245049d095e14a87370e26427a127ca65134219443188296849b0cec0fc4245865a07e20a7c14f03f20cec532414f86ca091412680cd26ce28241958ab7029e0db46188ad2849b4adc8548b12848b361c80481f902ce4c0c1dd814113422b34569832b09662b448c681bd157e3f1c1318aac845b008c2e241ff89da08b20fcc1f91a2a059c0ff9323256d07fe15681f9948a245c0b38acf055606bc55b416783fe059c0fc930315a5059e0fc816703fe3d7c566416782ce07fe0ff891709c1059e2928db103f2059c0ff85e7122e2afc435886f129a0cac87c8aac83ff0c1478a918903f32adc54982a3129a245c6d241cf8d0e198418041cd88122cd20e3c23b00d2071a08dc0f702ee046a0e3c1cd118e09340e341cd918e33b412281c7801626ca0dfc1b901450596172800b05c104866618deb1bd20f8c66181651bde04846f880e11abe0fe46f48ded01e237aa0b2c917159e36fc09085e91be1053e4a681b9060504b604980330336028c2c1815d21820eba090ccc3252637a2052c0a5065503be38387b504f1024e09681cf038e053c04985f7043203bc949821304ad03be09681210d3a1a9c351838d01dd04b60b281c7029e04b20b2c16514ba47047464165839e024c94980e1071a0e4c0908165039a06fc35181f9091607fc29691c509f2192c2a0826d07da31c463e83f9179d07fe1d781ce83f3205404941cf838e05940e781bf0b6e07e4076805f01d607fc63a847904834b2474641ff812600e435381cf0d4610743d18fdb0a8e018c220855683f304841c683930d4e17cc49b8934838f0e4c2fb8219071a0d5c09041658242024c1c9838d02ca071c158806921da22ba0e3c14f012617dc10c912b04b5059604986a721b217ba0a7c6c9012504860908c2b001630fc5fc814f17c615ac01885f70482082438381730f6a30e460c91e91851) (ReplayFast.packedGroup 6 0x2d6025804502ea2f6c0418325016a2f5c2fd81fb08a211b44928bd90eda19cc26141fb9826020a0bac083007e4cf4041803f07820c94041817508ce190c0fd808302ea119c0398045064a03c410d8bb9176605f45dd421b8106126c03941fb80e6011419285170a2a2ec463d8c7f01c219cc0be8c7309de14d40b884db0f8d05d60fd847100e605d40498bb682eb01cc19289250eda1efc04983250bf607ec0ba8ba283f701cc041862f043611ac0fd8bb6843743b404141fb864a17ec04180451776115432189250eda1efc60d8b7d177102d615a8082813f00ec9664083813e020c0258045064a2f346358c67175a02d40be858318b905f61fa83da816b020c9ac8324813f01cc02580b51799020e0398083013e02d60708bac813f027c0518082813f0c940228c6b0106068c6288675033e2f9c231809f0a0e4304576409f8a2e145457b85031605020e0258bcc80e731840258bd500e6114487640738106012c5ea804519220c94630803f013e3234492876f0eda1d5c3df90ed08da2fb462f8c530c9a068c6138073216e320a04fc08300962f543158c60810731846478373008a3244192804b17aa00fc0418bed0782145c7ed853f0a8215c4602809f07ea18b46418c8d203610f463b8c111769027e33993490f121f1c5fe4083991e0dcc0228c91064a19cc2b3808308d6323405a8924810744ac5da404b80960c940228c910106323404f8c8f18c207ec5f6846b02fa30142b8935e83f7119410d8c830ce60fec28a84f70f0e1ebc3f38c27010a169c3c487c702f200b42b3898706a214ec6239039249e314a0bec45f02f9027e0258325008a32446308083191a15442338c8307624784602408398c2020c647809f08da2fb431a86c91809027e6308455124a1dd438591e121563012041c3fb09e1012e041804b013e0b340fd83250d92099c15a821f17be2fc40bec17d0b6a1e2a10fc32503f60b3404f804b0d92020c13382b5043e0c040788c7a86030b340fd8045064a146428a867307f605f43c587870e161ebc3e587e717ee30741ef85e30601087e6018c8717d605f410f87ca856b11ac60942678aa2119c8958bb28107012c04f82cd03f60c940418c85124a1dd43b7870b0f0a05f46438c1b0d922fac3e58c028107012c16681fb064a146428a80f104ce0ad41a083af07ce0cc45ad83fb18f6146428a850109fe020a198c3af07ca0ad49b68331091a0ef4403434184ea0d0215ad12b056a2eda1a0c0450bc60b340fd83250a36146456b86c90a321084211932b068225ac4b985ab12e10d0628c834116c22d445ae867309f2162464a8c090b2a1ef21a0c08f145a16ac51542678a2e146457780f104ce31e43648487037614b460d8be9124a1dd438587cb1801099e28b851526da27d2025c09f18ba012c1c883ae81072e4c51485ab011e2e3c48b896e80970c940fd82cd01063194492876f0f0a05f4633809f18ba011402585e30865012e1668083013e317428d85170a32012c5bd8b71081227949b68b84809707ec16683250106319449287750e36027c62e8c1d184a474c1a0807f00961dbc3c2817d18ce0ea4294851b0a2e146423985070a0a0e741338b8d16ee289c2d58421084613d2133cc1d184a3dcc7ef82d5188a099c22443a9864a145c1d484730a0a13e45b3867508930b7462844338a3613e427e83a908662dd451185ab011e2dcc48b896c886713f427c842301490ea628d851916a22d3c204936d03d1020e04f8c5d059a07ec02283250a32020c633867307f64d243c387af0fce30941d48c1d0bc60f7e5ac843d16c10ea628a830187be2d4a041c09f18ba145c28a84c115ee027c62e84c11ee601fc294830101060e462048c588107020c1c8848103a5012e04f8c5d059a07ec1928bff00960fec633844918ca10cc2608c2521561c0438891d3068213cc622843f23ce173c8a28409075113ce1928bff03f60b3404f8c5d0096112463283fb18ce42ac38387b50982146c28b85150dd216ac2798b9717062de48548423146213d6047897489e713042864449805e1994492409f859a0c940fd83f9013e012a1efc5170a3214545ad843d16c5027e28d83df0eb21b14492875d0e16027c85586c9180e119c8958ba4813f0fe428d83df0eb21e1c9a486c5124a1ed42b38c95076230248f0846b17e2027c62a82d100163124626864723850ec628d84f4859b0c942288373059a21246098c66859b11440fd8325076213cc60d81050a66317426091ef08923dcc30482cc8a67146c2c883f907be1dc43d484f517fe0b7481c8c5089eb0f7c2da875c89e711442318be722564d4a1d8c4f508a2306c23182b517dd0dce22f8324843701c428d851707ee4ce42d241fb808a31ac10d81fb18fd086e022832508c6117c5f98c1b193107ee0228c6b01e232241928bbb03f615c4605821b0e021dc43b6933f124a0fdc64b912b08ce326210dc0450f0507ee02291c518d506fe235935e82fb0fec9a4404b804230ca022c21b008a012c0df832503f6145c28a8bcd17ce319c1fb845f267e1d743ac870b0f0e13cc0be8c5105ba4d345ff41fb8096318462c80230a66086c022804b037e0c9428d851717ce0dcc5e68c6500e21154492876f0eae0ec42c781fa8a6717b493044c38f7e287a10dc04b0aba3172022c04b0aba317419281bf0aba)))) (q (q (q (ReplayFast.packedGroup 6 0x41e2b386730b1a1e9c3d287b50f5a16b429d861481f7084c14140ed82ea2502074c46f05622e6a06bc917013902ee87885ee80d73a3405d806b0f6e245c1f18653113e4b240058fb5099e2722035ce8d0f6e245c0358caa81773a3448b8ca900d6367c78691f68173013420f40a7922e02e4263409f92ba25144aa823f129d027600780a28067490c0198967255a1e641364045808a1be2036c045036d015602286cc807b011437a4019869e2cf2007c109013a003c00c838105cd00669988381001e015401e809f003208840d68165240e0b5202ac00f007a027402a801900260dfc998856f00da2a6c0a088e70b72110c4f8830c813f44541bc9159035901b6998800f00aa006400990c1070206044f883ab164e10c4684400fa6620e04110803d00da003c04e80550032029c04f80bb002e078c2e09147224d027e20e8417013e3e9a05dc013017609641308bf50272017406b8fde81770104092891b169602e6029825e814f00640078baa80db04bc007873d003200f41bf8a9b218210bc76a400f80aa430400785f30bde030418d83ae801f015411d817102823efc110800f0bda0b740ce806c807b00f402a801900260e0499880a7042a03ec1138b90814f027402a803d0702088400c801305ce135414c82251236490c130403d803200f41c080a700a900f61c0809d00aa429401e85750b2e271417386cb1b6d00f600c805507020274009803d05ce0b7c26a812b032e09e414c8fc700b2088c0b5403d8172006402a90a50702142c8f0803d042a02ec0d2923f1f8d02ee7b880211da900f601e92070222223c0ad85751f8d02e6281909720a60bb2053d0c120ae0ebc0b68316813b0e0404e80bb035a142c0538b48813b002c05d805500320e0419680b901d2027205cc0bb0702059402a832d0032041c01f80ed01720a42083d0c1014e215c05380bb2182464a076c03f248a3f945cc40e981d20154060913100321a542dc85bb0016004c86085030cfe406c4de85f306060db4450812d0856092c22e40e9862e22242f740cb809e451a05dd0c111a6029e19d805480db029c77c8e2b1afa3bac2b5828e80af14847ea4055861e015409780ec80ab0e0402b831700ae0154005801904260e040b281ad0c7619c40b885f3028201b202bc38102ca01540d6863b001600641bf867102e2399c82b806c80ab015402b8011070200ec0b29093007a0b9c01f801906fe1a2410982671da9015e02a837f061e015c05d8175067d02ee1c0831680af0e0402b80bb0a160c3c005831100aa00641bf90c109ae05949228e6717323f94206881081770e0402b830f0016015400c809c8173189435b8b98813b481c04e406d9c56371c38c8ef880af0c3c02a801906fe02e40348213067e189c502405587020064009806d038a06f40e580bb00ae01540cd81a880ab01d41c0819f1236060402a84cc80af02ec0368075037a07141c080190026015c0cf8125059e13540c080c30195015e197800b017601b403a81bd038a0e0400c80132182059416081a905fa0afc281850b0052015c4f740bb80da072c0de81c507020dfc860803b007a05947be81a905ce18ec0e8850b13a501b6187806d00320dfc05d803b024a02e422b819307d209fc1098ed481770cbc00583810032059416082fb07c24cc4109801900261534470406d8d2a006648b81eb00da02ec04d809901b600641c0800501d21834083868f02ca060417386b70a22051c8384107817601b4070812906fe0064074838103d615ec083800b21822e740e392d8820f002c197809c81d302ec1c0800503d600642bd892900da03841bf8187025e0c1407481290d1e240c8988d0281d302ec1c0800500da061c0f580190af624a418280e11501006605d80990136068c002806d01b60f841a2850b033e063c48b90c1020e059409a8019212606e421c80e8826b01b405d81a3033e026404d800501b60f841a2818f020e059400c81f0817702ec084c50b01db430449140eb95fa3a3205dc0eb01764952075c1eb00d2017c1c084e681b30a341c4406da18201b4285892280db07ac03680eb01770e047d340b9833a15e2036c0ed017a026c0368109017202ec8e882c3261d02ee07680bb00da0dfc09a83cf0b0214fc7ed80d908a63b5206cc0d904b6002c12f413581da036469890ed0d9e142c99840ed83d60bcc076805f00da026404d810904c60f340af84cb070206cc28583c11edd04268608555000a407c0d1868d10fe21b44418f9110e501b60f590c1017e0bcc0768805059a06340d1805f017e026404d81eb05ea098c084841900da04d2166c05f017e026404d81eb000a132c0af8263036610642818135a03604d42a48c10801f17b400785d11b6d003e2cd8917002616ec2f981410bae0e841f692e31602188c00783c51da90aae047832a84cf05041b08e66843f293c57f82ab1581086e48b89ad0282267c6d382ab004e26120fdc2e50b8905f646583ae82eb245c31382130ca5025e04b8b088293041401d89b9120e061c0c98929017205240e940b58e9e1b7c03340838992047c29482eb06ad01ce20480530aa5012e1fd8020808b012c0418175008a44ac5cf4045809605d40228bdb010601cc1928451016a2f5c2338bd902fa2f4c0788bd0816b012c0ba80b517820c9428b81fb0c5a2f0a0fdc6c90105) (ReplayFast.packedGroup 6 0x3aa077cb9503c1037e895846d014202440ad40b98142102c209840f0b7a3b0a050c0a102820022050c0b9268600e400291c50a8203bc02980cf00520c1c05080bf027a037c151901a814300e405040ef800a4d846a58cfe81731b24949912b017211b423381211eca3d9c72786351ec1035654d800881734a4c7b28f631b3a0fec010800880e3027c004406d81de2022016c0530171002677c8ed5005a035408780711b8e00b4715803101aa3adc0a8856b0c8e28ec77982e3056e118c61a8809041a1b9438087090e0e002407a80f30e221b9c3da8739023a14d430c83270592076c87d853b0bf20ba43a5874f0b661cc40368e9905ee0a0413440d5805a38ac2b580711b8e035411d880902e63bcc38387b50062118c321818f0a6a3b1c33a8d6125ea3bda06ac0691a1100b6684802d0cd239d2016c0711b8e03540168ed511ca35f206ac0711b8e002c75b81510c8e200475882d11d8e035477a814919a63bcc5428ed4829301c46e3800b1d6e191c68484630dce1f1c29a867515623bda038cd0900e228bc76a40719daa48140a480711c56159477c864303223ac48e187c90e162c620c8cef90c863bdc0a480711c560b4c7638675165e187a0a4c23b00d22602038ced500e23bd422f8ef880e3066c7798191021e114471586cb0aa245d42a1934b0b8e12dc038819f0292028a038ceeb1dee35f410887bd00e2083a0c8c1911de6066e22a8ef883233424021845113723be416c8d13001e190c22f8ec71dea1b2c8f28ef6831f082438387b523860b2c758418b88a248a48368c5a8303194c0c5898e82f70d6c1e0416d80a2015c60d8653238a14fc15a92cb1d1a48ec07e849c82d3162c568415f93e6125c4fd41459d522a72083c09f02990356231817b0cee28ca067d1c50a7e3042062c68f013e0d4a04ac249018902368a28fdf068610fc04683ff11e9024e05680d520d24432048c4672255015e049804b028a015c078809080af033c949804b2256119c36491c50abe015c04a80311fea1c04384870502e61dc436a87ad1b2a3d3c2d88f44812b392c72283f91acd02468e2912b08ce157c3648e4300623fd40b98f3e80af4a4c049804b00ae28bc8e281450042388453380911d79015e949805700423af202bc0930096015c89584670d92008471080918c6a3ae202bc0930ace033c02580911ae63aec75a802d02f2015a048c567012a365c7a3802d0b22024472485e913ad02462c884950bd2475c04887ab019a1b0459681c7257239fa04ac15f1b22025436b87b30bd20a1a04ac179005a11945378095019a00240838fdd1c89041e5968a7f038e39f42f48577020d057e33984650ace3f543d887af0daa1ed40af8179005a303a0afc67310c614d202bc67300ad0516329810b211e3a32085c6c901b300e40c840cf945e033a049cd2125263d4c0498a2f1d7e008448a80cf81c20682049c04b01b23d4c69083a7019e024c6cc40cf8d9239342b280310f7a1c0438487050ee21b543d685b1019d03669498d20819f3d240788f42809703646f2804b1bc2376c0858d5d0c56057a025cdbd019e35746f180d90096379206cc1451981033e6ed8de301b2377c3678de507ea033a04ec09d0b85057e660815ba256024c2384145a526376a085c0cf07f2377c6ed80d99bc203c46ee40cf804236f204fc0d902b6027c2f388e0813f027c4c2842502b6036204fc09f01b22bd40a2409f81b2027c96e832a813f042c06780d902be05140fa9323237614b44a984f90042141404f829f1e41058625a8a9c828b03640af8e8c819f042c06c815f12b2494406c8141028a3f1c14c905924fa402482183a30c062b7405780ce828b0364054927d019f2acc0ab904306ca25640ec8021011e033c36d86ef25ca46ca085c0d902be11d206cc1691206245c1fe8453051601a40a0861d01b20cfc8a9822f05fe042c0f98145264a13844878d310402100a085c169122e087c034861d01b20cfc10d83d924f903660b480690c3a240c61e80d902d201a448781f313fa03aa06cc16908a603647e285411fb6060206cc16900d2245c1fe814101b23864201816c81b305a4034861d0282240c005891707fa4414229828b01b2038c0c0803f0b92100c0b0872f060a0bfc183860b021506060b480690c3a240c61e8d3082db01a469a416982da399c60680d9028217bc2dc85bb02d21fcc117863704ad05a60b4816d04ce1f7473381410bde008406b800f181a03640c0838d031e419c11b8d1d001a3f320c7c0c9038e063a0c0c1410bde16e406b800f0656060412b81c70afa063e1e98d8e83033ed42c986810cc619fc2ad85dd262e481413b416982da399c06c816882db060444f816d1cce06040a085ef0046303406c86e30bde144c2ce88c2830329ac0c0929d05523a2a0c0c95b05522b120b6cd171ccd05ae011849282d312fc4a0415f8476056e03483390c39051e0b48602825b10541158204825704ac13040b58622408448b889d0a8a04b40a180b5111a0c8c25a873e826b07940ef899e816b1514096800f0622408444e81350286192448b8323135e2c245628a9d125e077c358839f015a02d209ac12d026a463c988413582c204b42a2831106ea4c443e68cd70b3208ac41e412d8622408444e8c4282571b2469841259f2a19d47cb41118372430a084c4591441)) (q (ReplayFast.packedGroup 6 0x3d4c329834f1f1e11142c080211f2648ec0bf83f7080e3e7c2368467054a334c7ce40ef9f1e03fc034806101f63e1439480ef214d03fe7c283e31f1d03ee07d896700a63e3a07dc0e11f3103562e686c280eb26b495989ad1e8201d4854879c80eb0cac0eb8075160e035456184d90f3a14c457f80fb015243ec3a78745047a13941a490d107f22b3a07dc27515f1035606a9009067233e206ad27d0c624b9a03ac32b19f244ec320932f0676344c25580a915d2141413a807515f234346858d0f09c61ff2054c0a9135a027c19d8cf8815326b424f8af3096a4cbc582408f98462b42041cae915da16ac56440799a62020c3fc404183b2023c0204075a11e03ec2954045808a0cac527809f09ae01d452190bd0fca0d9c9298a410e3a0c4a03ac045149e01d427f8a4880eb0cac5278a5521ee1e5436e8075127a027c59f8a4480eb01141958a4f03ba027c48b8a5100ea29540d78a3d0b9a258a03ac4ff1e0d01161958a4f03ba135c526850f008a24f448b8a51148a195c3cd875100ea4b6c8774075813e290c3f2921b06220c841898a410c664402022c0cd0656293452781dd013e135c52283d300f21a4434986bd0d6a1ae45218a5314a201143e780750ef901160ac809f07aa0f5c52387d3147e180c054804502762612054c0a9015a3f4c51e4079949e077404f84d70a4e1e5403ac6dd01a100ee686824919d100a60cf81930a5a00ec0c98187060a0674002891b005200ec0c98187060a094c07f81c301aa01d403c82bb1a3e10c482e8bf5232e05f201dc0ff030e064c01d812f04da0192097c0ff0386096c01440ff805203540708128805303540ce8005033e061c0c9803b02ea052c1ae80ff060e00a41829079038e04bc247414b82960354076819f20f210c20a5c19f02964034469414b82ea064c0c3819d000a067c01d833f11fa04bc48d814b060a31a4831907913a503160e380c482eb03540cf8175025e12120bac09920f203b421840d5825e03540ce909a81ab06dc0ce800501aa14fc2a488c281ab06dc91a81bf02ea0674002819f030e064c01d81d10c6205ec06a81b514b503560e581c501a905ee002817b05ad07460c98187037e38540e88235038e123a0e8c1b7246a064c0c381bf033a001426a81c583a64a2c14c41bf867606de70a840682eb05d42fa414b833a00140c99145029606d615d81f882eb38540ba8406821f043c45b41b38b462b4a0d4c58515a106260c48b4c81eb06a407a41ad835222420bdc1bb02f505ce2a781728353009c6d34025804a1102093c91f024d069624585c2834300fc41b419b872a13720cac3eb0489064604781b4831f1a64303417b83960b1a0b9c53f05e1056e155895a829f340c2918d04829300b48cd41318862002207ec7d90bc21d3a050c9430c95020e2048083075d01062d584ba800704c4001403581fa2a6a001c035008205041b080a1006a000c9328dd3000612b407a40a18142010201ac041013e00d40944041813e010401a826080571a64169830a800700d4020809f04c20cdc04f4001829a000465b814d0292000c000814f024600ac6588455195610042048cad240a306c65a8cb307ea056a015c14f005611ac6558409183606fc2a1854720c641b41e484d2800305340a484010006053c609802f19d6306c673920519d20fec228846b19ca000467080f119bd056e65b8cad196632c4000c5fb0001000e0a6815b005e32ba000c003000212e421d875b07b9056e0a68ce2829f48bc66e414d9a26194a0a4c6531a263e8a09ec00f065504465828dd3158a009c9424039804e00e4087c09f066e03f6013809f01fa0cec6e940fd804e13ec25980f5a4e226b2073c6c91a3902f6997813880af11dc4c74027835e027c02b812900ae039c07a8141013e009c8ef89d11a39015e0a0870d08ee027c07380f5004e477c86181111d1a07cc02b84e100f202144d1802102da3d6a02bca75013e050408880bd0e1a039c07a802723be11dc11382252186245c0f980b900ae3d2c67c4057a476015c79740f581ce245c0a740f3805a4022073c09f01ce04a432940e782821c3423b8652817309341f482f501cd028619d809e807305041b0402d86720cdc23a401b805a00e400d83e3225611ac065848701e5006e895803908da11ac00d806900be02e42ec80a11346037e48b8bca814300b468980e11ada028205cc0f30059013e68988870c7d00e6090802d00164a4c8958451017211dc0e3804f01c200e47668ecf0ac2388c0a6819500da02447644039805a02e423b806900164a4c89584510036013c0a0870d0072038402f80e504ca245c1d7817b2086344c10b8da6817300b4005929322561144027801b007202e439490a71d8502e6949801b03ee10b2027c12118da393c7b38d6d001200c404a8539239500b632986c92256013c236846b093a00b407e8e8c8143245c94980e118da2c12027c6c905cd00b600d9325069d006e8e285410172028489580df0c5e03844b3900107c6490c027802d07e6006c9b7843101da45f206fc06901be1b24949803901ea0b9c12980ef029a44fc03283e3009e03ac806829a81eb01a407a8b9501de263a07ac2b50d9200e403283e301960144243825901e7344c24e40df8d9202e4895846d05ce037c8e28541007203bc03283e32486013c01683f309f2) (ReplayFast.packedGroup 6 0x245c03090c1013602644f4866707321cbc70d8ecc80c3108c00e916711b20f3a02fc01b003a187200dc01b003a274412f842310a1006e00e8128800701bc001805f003602e44ca865300c2294c517825e803702e40028c1308a211b4235801b019a03247498e911d1e190c2b385fb143e1f043e186c10f5a00242f4853681930014609846d08a211ac00d80c9145e00242fa80cf01f63e62067c0cd0aee284432192a11cc639942fd85590b19032606480b90d92096a064c0c925b2032400281230d12304c23680cf0037006c69440cf9136033640581248193306c29540b980e2304c236852b017102f6244849c817302e400285f500121f44094810e8173010c1e086530d9211b44ca8a53017a0982037c00300be01bc05c82d9132902e60c18c1308da02e405ec0510a5e4b2a05cc2dd05b20212044d06f0c9502161308a5280ef158c8e48b1880df017c16e82d900c3194c4ca825914a5017e11d8070804f01bc36391ec8007002404f80610006094469a4003801201dc195805f1ef200147998089000601d4042802701720e0c2c280d481730214001805f25823de2042c00301120214089800900be3de4002807706563ccc3248dd30172402443c4003801202140018061013e017c7bc800504c2014448b80648173256c1aa81910041022602f8f7900c23dbc00280bc810b002402f8f79000a050404285f30fee03d2042c08500be3de400283ac810b017c7bc80051e6639646fc81fd0e0e1ce4004809f047602141ca808900be3de4002870e81131fdc19440858012017c7bc80051e66018404287f7035902160de8005013e050411382231f8e310c2ce932f13aa3dba03bc05f1ef2001479980b5001e017c2e18f7880c33a1c004809f0282017c7bc800504be0184752829504fa01dc48b80751ede16144e78a9c80ef00240308141052a017c7bc80051a2e113a030c009013e017c7bc800504b2097c0a081b90be6168202fc5a9001217d407740579e963ada017c4511a82027a00ec0690f6e01a407289171d1a254c24e80f308461f8c2f285c30112310c00e918502223af200ece8d01ca254c3f18089122e170c03d80f3005e05c400e80dd08ee0a4c042402f865605344a9814d1d1a0394805401d80d200bc36482550f6e0074072808900ae40241d2902105ba01da02bc02f0d9201a412a87b70372245c8c281111db500be02b80690f6e06e411d80e1122e033405c807b0192017c5088149022238c46c1802f1db6082460d82b50e0e13ac77e87b50211017e03080c9037202e403d80690f6e007402f823b01ba245c50880cf02223734718806d1dfa3b6c773827102861d8423b85b2819f00b48049021035e09c403b40c9837202e4321807a817301a43db801d0113245c044406180d21edc00e891700c2022604784b50c522682030c069040611ec1b780e5170e018413580e122ca1edc00e81b9122e01ec042c643024d018603487b704060184183849c810316140474057840601a402f80dd01ca02145439059017211dc334834c803b01a48b581b900c2038406e80e5122e061404480570c1e032400e80810482033a040c91700ae183c0c280e501ba03840348061037245ac04480c9003a0ebc007820300be236c0af80b9098a0204270846902ba30bc1b4817302fa09bc37f417d801e01a407280dd01c201840dc916b030a022402b860f01920ebc02f820302be02e4270815d23ee245c1b48db111f21c5c0cd899c82e715242a5817304e62484170415f922e015c307818501ca0374070806900c206e48b5808901920074007820302be0e7427f847305ea1384536847f14ed057e0af81450042285a064c00f0bc614141e084c5071e057c7c0814480af02240c2806900be018448b8c4f004e089c02b850524760f047684057922e061402b8c4e811306e4347837720b201a483791f7030a003c07080e5122e0334847801d02fa313c01380c908ee19a454584eb110217ac044417d8d1e0ddc82c827105b609cc46d851d0fc215243d0814514da12f20afc7170572211206fcd1d04ee3ccc0be815f01be3cca0afca1b1e6609dc0af817d88123cba0afd243199103fe22582de810f0c6418e404f82be12c44014005800a03fc1a380ff000a08cc86c4005810e0014027817d006a0022043c04f000a10c2027c00501fe07840944005800a013c2b6823101fd013e2e180ff0252061404392e9009d021e860841b21722e52027c04f01fe001409480610372170c2548185065a0cec2a3853f1c3a14f484780870349013e72985c2800b49842e0859b030e106c07f817f000a483424185c3048a48fc35b8129164a12a40308e1d009e021e84581f301ba03841c78086830f084c004817f208648fc890845a82ff170c342852b0b861a14847821282fb0cdc07f416985ca08b207fc09f02d203fa0bdc053094d05d665d8d0a82d305a448b8175005a06e418885a91ad2071c03a809f130a290c1d98a3c82eb01a471e89fd037248343a98235080a07cc07541698d9e01a40acc09f1a05052e30192d1085105160f489a102960cec0a2414ba65e0aca0a2c4a314e601a4010858916aa4b0c0a7412f82d22912087c10f013d03fe109800881f70024077c5e9015103565628145072e035203dcf051f3203fc034805f00f639a407d8db30f1a1c24373802f01de))) (q (q (ReplayFast.packedGroup 6 0xddc6b584710d92479c325806120dd034603a90c90e9e1b7c05280d0815303b404f80a9055e0cec9978288829f194c32580050b7d052e00d85de81a7006c0694149800a449a0a3c01b03ed04c600d902c825b006c930407b80f63562095c01b213d04a60058b9c824b3ed40a3410d821a027a085c1890231040e03c801b001e040c02c80b901460084044810b095e0492081c0050ca5018e002803d17ea001401e812d027100f612c803704bd00d61c580ad007900ce010922902890096002802503ee00cc01280a3034641e401a403386f6028a012c0250066340a012c0a3034600a401f818d0332069c7ed84710a7e00940198d04804b0bac031847d08fe0094081405980b204c2093c0590541036602c80d8806b016401a412580b2056a091c0591b19048602c8b6c8067016401940cb80b2032a08fc05908b5029602c80a4823301648a3411380b20f8a087c0590415004e0098812821b016436840b780b202da061c0130185042e02c8b3682130164191410380260eea080c059104d03f602c92cc81f7016454d40f380b2481a072c05924c9038e02c896681c3016492d40a380b2028a06ec05912a1036e02c895c81ab016449940cf80b2256a066c0591289027602c8964812b01644b0407780b210b2009c0590025007600e814480cb006c2e0403780ee01647d8803700ca014c0858ed080ef00dc02c806500a601dc5178f6e80ef01647d880990cd2453c02c8fb1013242b454d40199a46006469680050d9215b41e182e6803315846918019194e34a468085e900ee336c3c687050f5a0d7c06740778d92348a00ccd2901aa34ac04e8d2d1a0217a40668cdb04920064051819f1a5e048423186430062025429c807681ab02746968d011a52348c01083f5019f349c0788d24813b0334002801b013a098447040cd91ca348a04ecd2901da027469680ef1a01032600d837d062d031e895814e81830cec32880bf803646aa05cc0190861016600c8058816b006c04ec0190139029e00d85ee81370ebc036409980da0264364891701b1026600d85ef19e62c8a044cda3195e36b41f1805980b2002203cc01b0b8501b62fa801b80f2006c0368917000a194c21082830182101a036c005061e022400280790bae01b420f80c7122e131c0448099003601e42eb806d08424c640b5409980f2175c036841f018e16bc48b80050ca22b6c3198239098e0a0a044c01b0b3608b203fc005030101e603c801b803601b49498f6e80f3006c0368917000a4a4c797802300fe0ebc80481031b3e02d40368ed1004200147978917055629f41cb8f550d0a01e42e2407fa52601b47688021122e4a4c03680051e5e0ebc08190791b3e0aac324865312b5006e03680050256006a03cc3230392252a036c917000a0a0c002806d12fa175c03c84150c7a01fc473816880f304e403c407f800a01b47fc897c80db01b448b801300fe160402e8139264a0e6c2eb838d0b3a00142e2856f063e449a03cc00504be014c1e88653079a4b0c37180c10c4101b6044809b00a6026448b80051d3a02e403c8139264a01b499792c31fbe353c617839b0ba244e413591471c6e101a03cc0a700f102e648b8013031e0752053c09b0ade33dc03f409b813200142e582608133001404c809b014e04e412f40a798223c7c0bd409b8132001400d813908f205ec0e392c3209e1d7a04cc0890bda02640ea8168813318e448b801302de08b42ce80050c7a0e6c053408980d2006a03fc005014d01e6002825880db11f499285d703aa05a47fc932480c30014171405f8ad601b202cc149122e01d404f85850f6e0442027d1e122560982016c18101bd007e0c58144803b268408c832a8037001430e40198036006400e833b131d007600c8e8c8037027c00d801d1a05006e00d801d0252007c00c8059003a017c4fe8019075e02fc92a801f00360cbc0918129005a001418886c9038e00ec3008fb514b61aec45f87bb00c2013c34483770ab5018600c89170b5607fc1b1405f803e006c197801d025200143648019075e038c7ed853f0a82017c3f681c7007624fc0a58089009e19cc0ba405f8032016696489c8803f017c00dc01d0d92098400c865302c64b6200cc01d0846006c030801f013602e403c801901321b2430e8cab167a45141238059047214fc2a483bf091a09d42338be100fd0166006805906b20f0203cc01f0132007c05c932f0136006c0798423003a34c44be80791886037a05cc09b0036007405c80c91a6207343fc40c9803e026205cc6c9003e007416240198d92007c21193250031026e00f824e8133245c2e18181211d007e00e8129003d01fe03f83f707f6352203fcd5507f2351a00fc4752592108c0f9852d003e026448b806100fe02e204cc2ad0a3e043414e407f88ce49ac0b3401f83e611d42968641000a006c211801d01361144302801f00fe032436480991a8a32ac66f86f10bf63e341fc8f868133018423a864b020203cc2118311038e0262064c07f01730074698407f803607cc211801d1c7a147a00fc11f09920fbc7b9807f03a6005c00f8194813711d4211801d013634c40d083c08137048c1564099922e2684010807514d229c407e8a5880df0cd40a24061803607cc00e8f6a80bf0074250401b8036027c00e8d0508464c940e3805f000a006c06d81f301e6) (ReplayFast.packedGroup 6 0xdf4169906f06121944621401d80b6430400e80a300d6037a00ec145003a012c0e78c130afd004e01585e30d0e1974027805b21820df40518013044e01c404c801e80571a1c32f85e30056049401bc059013500ae850802a8027236c009402b861e018c18586870056016c2f1843f009e02c4115801300b6051404d8059218215cc01b80a300c1013e02d804e80c718cc31e805b24f501863f084091a61016e28290c100c6403402d868f05b201840518064814b0a64038406580ca01de03684b5011d019603a80990351016e04d80590a0a018c806852d037a06ec343866320de193c187805b00ca01dc02140658d92019415a80bc80cb2034238405b8a0a018c7df906f043a236c02d801280c70014282809b0a5a052c1878023037a01648298065025a018c460405b8a5a03a40dd805a81431a1c22380b081374304051852b0a0a022432a80a4811b310c0a180708107086401e4055801e26c2026c0a10152013404d805509560234854865b001e2d0c18a8b330c66020c014814903f5020e00790a901050136050833b2152023400780ab009a4cbc24f8b80815700dc06c40a9814242a4046800f13d602a419d8043009b4cbc01b90a9142e042c08c80cb009a065c07f8c5a815302344d080a78012340a050c30f013742a4046800f000a00a404184ab1361026600484e8811b196c007808c812716ac0144017802e0342040c0170101020e00b80828123005c0774075802e01d2047c01701e9023600b81228117005c0904087802e047a042c01713d101de00b810c80e7005c2844071802e03ea036c0170221017e00b80e480bb005c5e24059802e01da029c017017100260048029000a010a004c053007e002402c86c91ac9016601f8fc31b0a32941d3809100e2017c6bf400980120fe4029805900ba02442a88d0680b3016400483f900a601b431a80711a0e03c46824071a38a306c199406d9a1e3ba40398ef080bb3bb40788ee280b300241fc8043001638a40788e2680a700fc0298d8100120fd46bd80f11af1014e2d48052807f005c01f8059078242a405140438086017410380d880bb010c1038653151601c2021c009002e1b247108e330c8a194c03892930052010c717912b0172141404740438d92388471986450ca601c40218e2d00ba01b46da407189be021202ec4551c42191490280290ce6158c1d3862f14a600f46b28e27088a0fec02e8e2880871b243298e211c6619140388043240a11ac0828029183638bc22f86731716003c09940718d92194c7108e330c8a36d4231815100da1bec717406d9c4201b46b286cf007e00a412783f501fa38a2036c15108c619140bc811d0dce1f1c29a867319aa4a4c014405d8bf6164425c813f0eb21ed436287870c2610d424c934480a700a41fd930b001203c4772402d802e0162014cd0d00373b6c0898ee6802f014c016809f002e00a400d8d0d1a0e32941fc89a1025e4b2414b401781a600b402e801700a6027c00d807080bb0fc405f839280a700b40344029805a01a403680d300a600a40129043013500a6029808b004a03b401480d7005a002c19f8d311a46023421084110812024c04388ef00ba160409c81c125160f8435f4087805a006c96c808702e9024e014802d01da014c19f8d3101ae0094691808d0822108416782fb057a10dc1f09192811b00b419f809b01260b3c15e843703de4dbc1db9079011a0f2a049c8f511ed022e076808b084236c2045c053005203b4016800b1a623374482932512fd021e26b83b48053028c045808700a603cc014802d007e006c012809b01da04a4061833f02ca0bec1f080c4811742a487640878146014c012909a80a71874016c12b01823a3405385d52586051c2688147258600b402980db15c2022c4d84053a586029c09880c6805b1b24016805301aa0cec25a80ce80a74b0c04386c9016e00b418881471ebe014c0d8899e80a70c4405b8053026a127c04981b1157a0e1413a86551575014e0298ab881174b0c04380b7028e019c36c8763103d021e0a392c3010e022c364802d06222a540668999015e06c4548833d02c1022e0a380a70baa4b0c2684087828e029c2ea92c309a2051c96186c9005a0c4454a80cd13322a7c0578067001e032400086dd06562a4454e874d016501c605d8d0480a706c42488ae100022b7a016c09904c1001e035805500e23acc7998e41005a3ce4797805301f2096422293251e62100400380e31eb5001e2c88249000e475a016cf33004202d4016807880e300dc02a406b80aa28bc02a806b02263cf2035c05502da0d3a02ac05501ce336202ac20709be081c69086530c86021201ac36520860d940a78b6b04760d940a780870192015409d813d02060d940a7802100d600d40bb8c9f16c901ae26b868e80ab12cc598403583be054c25986eb16de1e4c857402780a63dba006c4ed215e1e443e286ef0f1e1cec3cd86af070e19f48d3815723b619641a5808b0cf617f409b8035004e0152000c0010ca61edc68981588003053c000800f0ca6192c0028d1320de01ac28289a1004a0f04155800d014232aa035c7b70ca6053c000800f13420094155807100d602e2013c0ab004d000607680a9001e053c32086710146056c000807682b71edc03840018ca6002c68982cb0002335467e85f11a1d018644f8505029e)) (q (ReplayFast.packedGroup 5 0x2b441218d010d2e11847e14027840e000c91c401d804e007411d8003038e40ac698401d84760072013c027001900ae00182070589009e103800304c20cec19b80771a05008e0018d0280230be4008401d8006081c00dc4df0019000e00d83a7001a009c00e8f5f000500760a6802b05b24a4c00e8c1b00ee004c011402b80d602340214027874e00340158f5f004d00ae0158d130036043c03b8ed080570e9c006801b007a014408c400380a6000a013c01b0232014c01340238b46025a00ec113019603aa00dc01d074e003403a83371a26001403b801b005a004c0404021896a01b200ec3a7003a004c00690090ca600840a18c43000d008603a8079010200aa00ec053020600b403a80571c0e054400e4011838e0032007c0210051003604f800d0022008a006c00f001a0df40098103008a1a3a006c013003e003c0068365013e291452784a506550036009814f25b1000601b80331b2600040068371182900065488999007201040098001096a2caa020ca61000300e40008041001e12c44df4001808201d41ca80cd065600041148a9e8083010401cc395007101061ca804900ea010404e807316522c740f290c70e9e1b7c59f804d143101260098001012901061b2814f153d00e603a8011152616ac015400d9332003454f803900262a6201cc8171e31003601c800d153207b401b8033231a3c62006c32b151e00e403a800d012a010458b400d86d6217442c800d019900e601b8f5f006500de11d80750b1200ce034809f014e2962015c0710051008e0428028803f01d42c48a42801b055c35684ed00190046081801100f100764d0801780ea005c4d5801300f226c42d58029011e3d7c04f40178a4a005c011801f0a4a040c00e80931361008e06a801703ce26642e682a7084e015200fc08f0072408200ec00f002f149406a82ab0146014c044400d801a04540aa4015854e173439080830fbd003685787910dde079c00681170029004603f80108027016c1e340118022053c02d8952802300441b2805b01364304296900d037a008c0a583bf010e1e841958abb002e0372008c013003e11dc29681bb00b60b648068037004a00ac1df83c120de178c2a18011089a0124244801c8057026c02d8061006500762f1801300b6297c012805d0039007e00982d90596007c1be906f1f7e012c02d83b90055012e052807d011500ae4d284b515d5007e00586410676344c04f8cfd1a1632f4687828519a9007604c806e8027004c02d90c1003a007c89591e104ba0bbc1be80a3013e02645b4401f803e0074009805b21820df405182ef18861054050814500be026200fc01d0026) (q (ReplayFast.packedGroup 4 0x1666a80038012081c002800309be0032004c02b0012027c00b800d0006081c0078011007e307a008c0290ad2004c0188ff50e121b9c008800319fa03dc00c8ca5023612ac665400f80ea00a4007800c802f00a42b48003004a06ac7fa87070f6a0b6400e4013800632f2006c0090019003e0088003040e33f43f685fd05b200640118675007e06ac2c38bc880130024103800304c10026007800906760cdc00280290042005a007c005001e002611d801305b2000c00c861f0e0e1ed40048d3d002234442fe895f000600bc68140098012001400d80288013001400982d906760244004801f08da262a00fc68f0365004e11d8005003e2c6438387b50025007e11d861f0e0e1ed4048801d8022000c65e8cfd1832343a00dc33b066e01da009c011000601ec6668c191a3100460018207003e006c103801d0006007c009800d0fda001401d82cb003219d482183390022027c03a8127213a002401a919c803f004c0018e5e802700740098027013e00fa009c027003a004c04f8042802700b4013801f003a000c1038311000a0b3c083809f09ae002401487e5148a2b3400c87ed00262c32016c0270006081c165801a804f0074013803f00e205048828100804f081c0018261067601dc00e82070006098401382cf067600244c580091b62) (ReplayFast.packedGroup 2 0x2000c19b800b013e003a001c04720120006000809f000618740058004800701a4000c00300020cec03b40038002002c0014001800e1edc621800100ea00340848015015a1b7c2c28067135d000e001800902260012007c0690009000e0018e268003050c000400d84f60382004c0031c49)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29044 : (runProg 6 (evenMask 217) (s29044,get4 s29044 0) p29044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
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
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h52 h76 h86 h88 h90 h100 h102 h108 h116 h122 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u35 := (R u52 (R u44 (R u36 Z1826 36) 44) 52)
  have u34 := (R u52 (R u44 (R u36 Z1832 36) 44) 52)
  have u40 := (R u52 (R u44 (R u36 Z1835 36) 44) 52)
  have u4 := (R u52 (R u44 (R u36 Z1838 36) 44) 52)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29044 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4044,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5069,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z6199 u35 35),Z1977,Z1977⟩,⟨(R u49 Z2929 49),(R (R Z7136 u34 34) u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4296 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,Z5296,Z1141,Z1141⟩,⟨Z2231,(R (R Z6599 u35 35) u122 122),Z2231,Z2231⟩,⟨Z3212,Z7341,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z437 65),Z4648,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R Z5413 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2381,(R (R Z6795 u4 4) u88 88),Z2381,Z2381⟩,⟨Z3488,(R Z7562 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z694,(R Z4917 u76 76),Z694,Z694⟩,⟨(R u90 Z1545 90),Z5842,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2636 113),(R Z6955 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3741,(R Z7764 u34 34),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4104 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5163 u102 102),Z940,Z940⟩,⟨Z2064,(R Z6290 u122 122),Z2064,Z2064⟩,⟨(R u63 Z3023 63),(R Z7203 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4356,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1189,(R (R Z5341 u22 22) u86 86),Z1189,Z1189⟩,⟨(R u44 Z2252 44),(R Z6714 u4 4),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3258 127),(R (R Z7444 u34 34) u35 35),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4710,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1412,Z5495,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6828 u4 4) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3542,(R Z7611 u122 122),Z3542,Z3542⟩⟩,⟨⟨Z716,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),Z716,Z716⟩,⟨Z1631,(R Z5957 u4 4),Z1631,Z1631⟩,⟨(R u113 Z2739 113),(R Z6993 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4176,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 Z974 52),(R (R Z5196 u22 22) u86 86),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2113,(R (R Z6399 u88 88) u122 122),Z2113,Z2113⟩,⟨Z3071,(R Z7228 u34 34),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),Z4482,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R (R Z5369 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2326,(R Z6736 u4 4),Z2326,Z2326⟩,⟨Z3320,(R (R Z7512 u34 34) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),Z4773,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R (R Z6850 u4 4) u35 35),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3596,(R Z7658 u35 35),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z746 79),(R Z4980 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6031,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7085 u34 34) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3843⟩⟩,⟨⟨⟨Z179,(R (R Z4264 u22 22) u86 86),Z179,Z179⟩,⟨(R (R Z1022 u88 88) u116 116),Z5243,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u44 Z2149 44),(R (R Z6543 u34 34) u40 40),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3153 127),(R Z7271 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z392,(R Z4596 u102 102),Z392,Z392⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5396 u22 22) u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2356,(R Z6756 u4 4),Z2356,Z2356⟩,⟨Z3399,(R (R (R Z7532 u35 35) u40 40) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z647 79),Z4809,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R Z5806 u102 102),Z1497,Z1497⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z6891 u34 34),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3677,(R Z7712 u40 40),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5027 u76 76) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1896,Z6106,Z1896,Z1896⟩,⟨(R u127 Z2850 127),(R Z7111 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4064 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5079 u22 22) u86 86) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2004,Z6219,Z2004,Z2004⟩,⟨(R u113 Z2955 113),(R (R Z7157 u40 40) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,(R (R Z4303 u22 22) u86 86),Z247,Z247⟩,⟨Z1155,Z5308,Z1155,Z1155⟩,⟨(R Z2238 u108 108),Z6623,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3225 u122 122) u128 128),(R Z7360 u34 34),(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4668,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z5417 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2390,(R (R (R Z6799 u4 4) u40 40) u88 88),Z2390,Z2390⟩,⟨Z3495,(R (R Z7588 u34 34) u35 35),Z3495,Z3495⟩⟩,⟨⟨Z703,(R Z4926 u76 76),Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5850,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u36 Z2666 36) 52),(R Z6961 u34 34),(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,⟨Z3747,(R Z7774 u35 35),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4112 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z951,Z5179,Z951,Z951⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6350 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z3036 63),(R Z7207 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨Z1199,(R (R Z5350 u22 22) u86 86),Z1199,Z1199⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z6721 u4 4) u34 34),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7454 u35 35) u40 40),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u90 Z495 90),Z4718,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1420 u26 26),Z5505,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2495,(R (R Z6832 u4 4) u40 40),Z2495,Z2495⟩,⟨Z3557,Z7635,Z3557,Z3557⟩⟩,⟨⟨Z720,(R (R (R Z4947 u22 22) u76 76) u86 86),Z720,Z720⟩,⟨(R Z1655 u128 128),(R (R Z5975 u4 4) u88 88),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2753,(R (R Z7000 u34 34) u122 122),Z2753,Z2753⟩,Z3810⟩⟩,⟨⟨⟨Z88,(R (R Z4191 u22 22) u86 86),Z88,Z88⟩,⟨(R u52 Z983 52),(R (R Z5201 u22 22) u86 86),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2131,Z6435,Z2131,Z2131⟩,⟨(R u52 (R u44 Z3091 44) 52),Z7234,(R u52 (R u44 Z3091 44) 52),(R u52 (R u44 Z3091 44) 52)⟩⟩,⟨⟨(R u79 Z346 79),Z4502,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1287,Z1287⟩,⟨Z2330,(R Z6740 u4 4),Z2330,Z2330⟩,⟨Z3326,(R Z7516 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4787 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,Z5747,Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6861 u4 4),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3615,(R Z7666 u122 122),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z750 79),(R Z4991 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z6059,Z1809,Z1809⟩,⟨Z2806,(R Z7089 u88 88),Z2806,Z2806⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4272 u22 22) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1049,(R Z5259 u102 102),Z1049,Z1049⟩,⟨Z2169,(R Z6562 u34 34),Z2169,Z2169⟩,⟨(R u127 Z3164 127),(R Z7292 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4608 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1341,(R (R Z5400 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2362,(R Z6762 u4 4),Z2362,Z2362⟩,⟨Z3420,(R (R (R Z7538 u35 35) u88 88) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z658 79),Z4856,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R Z5811 u102 102),Z1504,Z1504⟩,⟨(R u49 Z2548 49),Z6915,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3686,Z7728,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z768 15),(R Z5040 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1913,(R Z6135 u35 35),Z1913,Z1913⟩,⟨(R u52 Z2872 52),(R Z7118 u34 34),(R u52 Z2872 52),(R u52 Z2872 52)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4078 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5084 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2010,Z6246,Z2010,Z2010⟩,⟨Z2977,Z7176,Z2977,Z2977⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4307 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1174,(R (R Z5316 u22 22) u86 86),Z1174,Z1174⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6647 u40 40),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3232 63),(R Z7381 u40 40),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,Z4684,Z455,Z455⟩,⟨Z1394,Z5461,Z1394,Z1394⟩,⟨(R Z2399 u102 102),(R (R Z6808 u4 4) u34 34),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3517,(R Z7595 u34 34),Z3517,Z3517⟩⟩,⟨⟨Z707,(R Z4933 u76 76),Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5858,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6974,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3759,(R Z7799 u40 40),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4126 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,Z5184,Z964,Z964⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6362 u34 34) u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z3050 127),(R Z7213 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4448,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1203 u22 22),(R (R Z5359 u22 22) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6725 u4 4),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3268 63),(R (R Z7494 u40 40) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4732,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1425,(R Z5623 u102 102),Z1425,Z1425⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R (R Z6839 u4 4) u34 34) u35 35),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3575,(R Z7644 u34 34),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5995 u4 4) u35 35),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2776 u22 22),(R (R Z7021 u40 40) u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4210,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R (R Z5205 u22 22) u86 86),Z999,Z999⟩,⟨Z2136,(R Z6495 u34 34),Z2136,Z2136⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7246,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z376 u4 4) u40 40),Z4526,(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨(R u90 Z1319 90),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2344,(R Z6748 u4 4),Z2344,Z2344⟩,⟨Z3345,(R (R (R Z7522 u34 34) u35 35) u88 88),Z3345,Z3345⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4792 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1481,(R Z5796 u102 102),Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R (R (R Z6868 u4 4) u40 40) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3619,(R Z7684 u122 122),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z755 79),(R Z5008 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),(R Z6067 u35 35),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7098 u35 35),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R Z5277 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6570 u35 35),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3177,(R Z7308 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z406,(R Z4620 u102 102),Z406,Z406⟩,⟨Z1362,(R (R Z5404 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2369,(R (R Z6769 u4 4) u34 34),Z2369,Z2369⟩,⟨Z3456,(R (R Z7545 u88 88) u122 122),Z3456,Z3456⟩⟩,⟨⟨Z671,Z4891,Z671,Z671⟩,⟨(R u90 Z1527 90),Z5818,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2577 113),(R Z6936 u34 34),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3703,(R (R Z7741 u34 34) u40 40),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z792 79),(R Z5045 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1920 u102 102),Z6155,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2909 u88 88) u128 128),Z7126,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4092 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5101,Z917,Z917⟩,⟨Z2025,(R Z6266 u40 40),Z2025,Z2025⟩,⟨(R Z2989 u26 26),Z7186,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z275,(R Z4336 u102 102),Z275,Z275⟩,⟨(R Z1180 u88 88),(R (R Z5323 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2248 44),Z6695,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3253 127),(R (R Z7404 u40 40) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z472,Z4696,Z472,Z472⟩,⟨Z1402,(R Z5478 u102 102),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6816 u4 4),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3524,(R (R Z7604 u35 35) u122 122),Z3524,Z3524⟩⟩,⟨⟨Z711,(R (R (R Z4937 u22 22) u76 76) u86 86),Z711,Z711⟩,⟨Z1627,Z5864,Z1627,Z1627⟩,⟨(R u113 Z2731 113),(R Z6981 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3763,(R (R Z7832 u40 40) u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,Z5190,Z969,Z969⟩,⟨Z2107,(R Z6378 u88 88),Z2107,Z2107⟩,⟨(R u127 Z3061 127),Z7219,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4462,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R (R Z5365 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,(R Z6731 u4 4),Z2300,Z2300⟩,⟨(R u63 Z3272 63),(R Z7506 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4748 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1433 90),(R Z5718 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2515 49),(R (R Z6844 u4 4) u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3585,(R Z7650 u34 34),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z742 79),(R Z4962 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6015 u4 4),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R Z7052 u122 122),Z2781,Z2781⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4253 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5213 u102 102),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2142,(R (R Z6535 u34 34) u35 35),Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R (R Z7250 u34 34) u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z380,Z4546,Z380,Z380⟩,⟨(R u90 Z1326 90),(R (R Z5392 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2350,(R Z6752 u4 4),Z2350,Z2350⟩,⟨Z3392,(R (R Z7527 u34 34) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4796 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,(R Z5801 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R (R Z6883 u4 4) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3666,(R (R Z7690 u34 34) u40 40),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5022 u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1874,Z6087,Z1874,Z1874⟩,⟨(R u127 Z2841 127),Z7107,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4288 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,(R Z5283 u102 102),Z1075,Z1075⟩,⟨Z2189,(R Z6579 u35 35),Z2189,Z2189⟩,⟨Z3197,Z7321,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z415 1),Z4634,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R Z5409 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2375,(R (R Z6786 u4 4) u40 40),Z2375,Z2375⟩,⟨Z3463,(R (R (R Z7551 u40 40) u88 88) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z689,(R (R (R Z4905 u22 22) u76 76) u86 86),Z689,Z689⟩,⟨Z1536,Z5829,Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R (R Z6950 u35 35) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3735,(R (R Z7752 u34 34) u40 40),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5052 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R Z6178 u88 88),Z1934,Z1934⟩,⟨(R u49 Z2914 49),(R (R Z7130 u34 34) u40 40),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4052 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5073 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1998 u35 35) u40 40),Z6203,(R (R Z1998 u35 35) u40 40),(R (R Z1998 u35 35) u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z7144 u35 35) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4298 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,Z5297,Z1142,Z1142⟩,⟨Z2235,(R Z6603 u40 40),Z2235,Z2235⟩,⟨Z3213,(R Z7342 u122 122),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z440 65),Z4652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R (R Z5414 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2384,(R (R (R Z6796 u4 4) u34 34) u88 88),Z2384,Z2384⟩,⟨Z3489,(R (R Z7563 u88 88) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z695,(R Z4920 u76 76),Z695,Z695⟩,⟨(R Z1550 u86 86),Z5844,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2645 u116 116),(R Z6957 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3742,(R (R Z7765 u34 34) u122 122),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4106 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z948,Z5165,Z948,Z948⟩,⟨Z2065,(R Z6310 u34 34),Z2065,Z2065⟩,⟨(R u63 Z3024 63),(R Z7204 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4362,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1190,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1190,Z1190⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6715 u4 4),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3259 127),(R Z7445 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4712,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1413,Z5497,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6829 u4 4) u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3546,(R Z7612 u40 40),Z3546,Z3546⟩⟩,⟨⟨Z717,(R (R (R Z4944 u22 22) u76 76) u86 86),Z717,Z717⟩,⟨Z1644,(R Z5959 u4 4),Z1644,Z1644⟩,⟨(R u113 Z2743 113),(R (R Z6994 u34 34) u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4184,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 Z977 52),(R (R Z5197 u22 22) u86 86),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2115,(R Z6410 u34 34),Z2115,Z2115⟩,⟨(R u52 (R u44 Z3085 44) 52),(R Z7229 u35 35),(R u52 (R u44 Z3085 44) 52),(R u52 (R u44 Z3085 44) 52)⟩⟩,⟨⟨(R u79 Z341 79),Z4492,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R (R Z5370 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2327,(R Z6737 u4 4),Z2327,Z2327⟩,⟨Z3323,(R (R Z7513 u35 35) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z550 79),Z4781,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z5737,Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R (R Z6854 u4 4) u35 35),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3598,(R (R Z7659 u35 35) u122 122),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4982 u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6035,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7086 u35 35) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3845⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4266 u22 22) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1023,Z5245,Z1023,Z1023⟩,⟨(R u44 Z2152 44),(R Z6546 u34 34),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3154 127),(R Z7272 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z394,(R Z4597 u102 102),Z394,Z394⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5397 u22 22) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2357,(R (R Z6757 u4 4) u40 40),Z2357,Z2357⟩,⟨Z3412,(R (R Z7533 u35 35) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z648 79),Z4810,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z5807 u102 102),Z1499,Z1499⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6900 u122 122),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3680,(R Z7714 u40 40),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z765 15),(R Z5036 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1897,(R Z6114 u88 88),Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z7114,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4070 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5081 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2006,Z6227,Z2006,Z2006⟩,⟨(R u113 Z2956 113),Z7159,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,(R (R Z4304 u22 22) u86 86),Z249,Z249⟩,⟨Z1167,Z5309,Z1167,Z1167⟩,⟨(R Z2240 u108 108),(R Z6627 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3226 u122 122) u128 128),(R (R Z7361 u34 34) u122 122),(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4676,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z5441,Z1390,Z1390⟩,⟨Z2393,(R (R Z6802 u4 4) u88 88),Z2393,Z2393⟩,⟨Z3496,(R Z7589 u34 34),Z3496,Z3496⟩⟩,⟨⟨Z704,(R (R Z4928 u76 76) u102 102),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5852,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6971,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3749,(R (R Z7780 u35 35) u40 40),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z35,(R Z4114 u76 76),Z35,Z35⟩,⟨Z952,Z5180,Z952,Z952⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6354 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z3037 63),(R (R Z7208 u40 40) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4426,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1200,(R (R Z5352 u22 22) u86 86),Z1200,Z1200⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z6722 u4 4) u35 35),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3265 63),(R Z7472 u40 40),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4722,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1421 90),Z5508,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6835 u4 4),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3559,Z7639,Z3559,Z3559⟩⟩,⟨⟨Z721,(R (R (R Z4948 u22 22) u76 76) u86 86),Z721,Z721⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5990 u4 4) u34 34),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2767,(R Z7001 u35 35),Z2767,Z2767⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z113 u4 4) u35 35),(R (R Z4192 u22 22) u86 86),(R (R Z113 u4 4) u35 35),(R (R Z113 u4 4) u35 35)⟩,⟨(R u52 Z985 52),(R (R Z5202 u22 22) u86 86),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2133,(R Z6454 u34 34),Z2133,Z2133⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z7236,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z349,Z4508,Z349,Z349⟩,⟨(R u90 Z1315 90),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2339,(R Z6744 u4 4),Z2339,Z2339⟩,⟨Z3327,(R Z7518 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4788 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z5748,Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R (R Z6862 u4 4) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3616,(R Z7671 u40 40),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z751 79),(R Z5001 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R Z6062 u34 34),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7091 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4277 u22 22) u86 86) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1063,Z5261,Z1063,Z1063⟩,⟨Z2171,(R Z6563 u34 34),Z2171,Z2171⟩,⟨(R u127 Z3165 127),(R Z7293 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4612 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1343,(R (R Z5401 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2363,(R (R Z6763 u4 4) u122 122),Z2363,Z2363⟩,⟨Z3434,(R (R Z7539 u40 40) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z659 79),(R Z4870 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R Z5812 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z6916 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3688,(R Z7732 u122 122),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z786 79),(R Z5041 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1917,Z6139,Z1917,Z1917⟩,⟨(R Z2883 u40 40),(R Z7119 u35 35),(R Z2883 u40 40),(R Z2883 u40 40)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4080 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z904 90),(R (R Z5085 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2013,Z6250,Z2013,Z2013⟩,⟨Z2986,Z7177,Z2986,Z2986⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4308 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1176 u88 88),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2245 44),(R (R Z6651 u40 40) u122 122),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3236 63),(R (R Z7382 u40 40) u122 122),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z459,Z4686,Z459,Z459⟩,⟨Z1399,(R Z5474 u102 102),Z1399,Z1399⟩,⟨(R Z2400 u102 102),(R Z6810 u4 4),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3519,(R (R Z7596 u34 34) u122 122),Z3519,Z3519⟩⟩,⟨⟨Z708,(R Z4934 u76 76),Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5859,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6975 u40 40),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3760,(R Z7817 u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4128 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z965,Z5185,Z965,Z965⟩,⟨Z2083,(R (R Z6363 u34 34) u88 88),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R (R Z7214 u88 88) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4454,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1204 u22 22),(R (R Z5360 u22 22) u86 86),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2261 44),(R Z6727 u4 4),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3269 63),(R (R Z7502 u34 34) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1427,Z5637,Z1427,Z1427⟩,⟨(R u49 Z2510 49),(R (R Z6840 u4 4) u34 34),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3578,(R (R Z7645 u34 34) u40 40),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z728 15),(R Z4955 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5999 u4 4),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2777 u22 22),(R Z7036 u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4238,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R (R Z5206 u22 22) u86 86),Z1004,Z1004⟩,⟨(R u44 Z2137 44),(R Z6507 u40 40),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7247 u122 122),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z377 u40 40),Z4530,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1320 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2345,(R Z6749 u4 4),Z2345,Z2345⟩,⟨Z3375,(R (R Z7523 u34 34) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4793 u22 22) u86 86),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1482,(R Z5798 u102 102),Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R (R Z6873 u4 4) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3620,(R Z7687 u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z757 79),(R Z5009 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z6071,Z1817,Z1817⟩,⟨(R u127 Z2834 127),Z7099,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4282 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R Z5278 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6571 u35 35),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3194,(R Z7309 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z408 1),Z4624,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,(R (R Z5405 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2370,(R (R Z6779 u4 4) u88 88),Z2370,Z2370⟩,⟨Z3458,(R (R Z7546 u40 40) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z676,Z4893,Z676,Z676⟩,⟨Z1530,Z5820,Z1530,Z1530⟩,⟨(R (R Z2593 u116 116) u122 122),(R Z6947 u88 88),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3704,(R Z7744 u34 34),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z793 79),(R Z5046 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1922 u102 102),Z6163,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z7127 u122 122),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4096 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z5136,Z922,Z922⟩,⟨Z2027,Z6270,Z2027,Z2027⟩,⟨(R Z2990 u26 26),(R Z7187 u122 122),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z284,Z4340,Z284,Z284⟩,⟨Z1181,(R (R Z5324 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u44 Z2249 44),(R Z6699 u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3254 127),Z7412,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4704,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1403,(R Z5479 u102 102),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6817 u4 4) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3525,(R Z7605 u40 40),Z3525,Z3525⟩⟩,⟨⟨Z712,(R (R (R Z4939 u22 22) u76 76) u86 86),Z712,Z712⟩,⟨Z1628,Z5865,Z1628,Z1628⟩,⟨(R u113 Z2732 113),(R Z6982 u34 34),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3764,(R Z7839 u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4164,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,Z5192,Z970,Z970⟩,⟨Z2108,(R Z6386 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R Z7220 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4464,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R (R Z5366 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2317,(R Z6733 u4 4),Z2317,Z2317⟩,⟨(R u63 Z3273 63),(R Z7508 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4752 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1435 90),(R Z5719 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2518 49),(R (R Z6846 u4 4) u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3589,(R (R Z7651 u34 34) u122 122),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z743 79),(R Z4963 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6023 u4 4),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2790,(R Z7067 u122 122),Z2790,Z2790⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4254 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5219,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2143,(R Z6538 u34 34),Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R Z7255 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z383,Z4548,Z383,Z383⟩,⟨(R u90 Z1328 90),(R (R Z5393 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2351,(R Z6753 u4 4),Z2351,Z2351⟩,⟨Z3393,(R (R Z7529 u34 34) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4797 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R Z5803 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2539 113),(R Z6887 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3668,(R Z7693 u34 34),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5023 u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1892,Z6095,Z1892,Z1892⟩,⟨(R u127 Z2846 127),(R Z7108 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4290 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,Z5288,Z1129,Z1129⟩,⟨(R u44 Z2193 44),(R Z6587 u35 35),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3200,(R Z7322 u34 34),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z424 1),Z4636,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1370,(R (R Z5410 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2377,(R (R Z6792 u4 4) u122 122),Z2377,Z2377⟩,⟨Z3464,(R Z7553 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z690,(R Z4909 u76 76),Z690,Z690⟩,⟨(R u90 Z1538 90),Z5838,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2633 113),(R Z6951 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3737,(R Z7755 u34 34),Z3737,Z3737⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,Z6186,Z1944,Z1944⟩,⟨(R u49 Z2920 49),(R Z7131 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5076 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z6207 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),(R Z7151 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4300 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,Z5299,Z1153,Z1153⟩,⟨(R Z2236 u108 108),Z6607,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3223,Z7345,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z441 65),Z4656,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1387,(R (R Z5415 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2386,(R (R (R Z6797 u4 4) u35 35) u88 88),Z2386,Z2386⟩,⟨Z3491,(R (R Z7566 u88 88) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z697,(R (R (R Z4921 u22 22) u76 76) u86 86),Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5845,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u36 Z2664 36) 52),(R (R Z6958 u88 88) u122 122),(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,⟨Z3745,(R (R Z7768 u34 34) u122 122),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4108 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,Z5176,Z949,Z949⟩,⟨Z2066,(R Z6311 u34 34),Z2066,Z2066⟩,⟨(R u63 Z3025 63),(R (R Z7205 u34 34) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4364,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1191,(R (R Z5348 u22 22) u86 86),Z1191,Z1191⟩,⟨(R u44 Z2254 44),(R (R Z6717 u4 4) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3260 127),(R (R Z7446 u34 34) u40 40),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4714,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1414,Z5503,Z1414,Z1414⟩,⟨Z2454,(R (R Z6830 u4 4) u35 35),Z2454,Z2454⟩,⟨Z3547,(R Z7614 u40 40),Z3547,Z3547⟩⟩,⟨⟨Z718,(R (R (R Z4945 u22 22) u76 76) u86 86),Z718,Z718⟩,⟨(R Z1653 u88 88),(R Z5963 u4 4),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2744 113),(R Z6997 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4186,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z979 52),(R (R (R Z5199 u22 22) u86 86) u102 102),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z2116,(R Z6411 u34 34),Z2116,Z2116⟩,⟨(R u52 Z3086 52),Z7230,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4498,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R (R Z5371 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2328,(R (R Z6738 u4 4) u34 34),Z2328,Z2328⟩,⟨Z3324,(R Z7514 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4784 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,Z5739,Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R (R (R Z6855 u4 4) u35 35) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3613,Z7661,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z748 79),(R Z4987 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u102 102),Z6038,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7087 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4268 u22 22) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1046 u22 22),Z5251,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2155,(R Z6547 u34 34),Z2155,Z2155⟩,⟨(R u127 Z3162 127),(R Z7276 u40 40),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z397,(R Z4600 u102 102),Z397,Z397⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5398 u22 22) u86 86),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2358,(R Z6758 u4 4),Z2358,Z2358⟩,⟨Z3417,(R (R Z7535 u35 35) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z656 79),Z4812,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R Z5809 u102 102),Z1500,Z1500⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6903 u88 88),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3682,(R Z7716 u40 40),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z766 15),(R Z5037 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z6130 u34 34),Z1911,Z1911⟩,⟨Z2855,Z7116,Z2855,Z2855⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4072 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),(R (R Z5082 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2007,(R Z6238 u88 88),Z2007,Z2007⟩,⟨(R u113 Z2958 113),(R Z7172 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z256,(R (R Z4305 u22 22) u86 86),Z256,Z256⟩,⟨Z1168,(R (R Z5314 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2241,(R Z6631 u40 40),Z2241,Z2241⟩,⟨(R Z3227 u128 128),(R (R Z7363 u35 35) u40 40),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4678,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R Z5455 u102 102),Z1392,Z1392⟩,⟨(R Z2396 u102 102),(R (R Z6804 u4 4) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3498,(R (R Z7590 u34 34) u40 40),Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z4930 u76 76),Z705,Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5856,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 Z2669 52),(R Z6972 u34 34),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3756,(R Z7785 u35 35),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4116 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,Z5182,Z960,Z960⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6358 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3045 127),(R Z7209 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4428,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1201,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1201,Z1201⟩,⟨(R u44 Z2258 44),(R Z6723 u4 4),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3266 63),(R Z7490 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z503,Z4724,Z503,Z503⟩,⟨(R u90 Z1422 90),Z5606,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6837 u4 4),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3561,Z7641,Z3561,Z3561⟩⟩,⟨⟨Z722,(R (R (R Z4949 u22 22) u76 76) u86 86),Z722,Z722⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5991 u4 4) u34 34),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2774,(R (R Z7002 u35 35) u40 40),Z2774,Z2774⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4202,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u52 Z988 52),(R (R Z5203 u22 22) u86 86),(R u52 Z988 52),(R u52 Z988 52)⟩,⟨Z2134,Z6479,Z2134,Z2134⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7237 u122 122),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z353,(R Z4518 u102 102),Z353,Z353⟩,⟨(R u90 Z1316 90),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2342,(R Z6746 u4 4),Z2342,Z2342⟩,⟨Z3342,(R Z7520 u88 88),Z3342,Z3342⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,Z5752,Z1478,Z1478⟩,⟨(R u113 Z2532 113),(R (R Z6865 u4 4) u40 40),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3617,(R (R Z7672 u40 40) u122 122),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5003 u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),(R Z6063 u34 34),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7093 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1064,Z5265,Z1064,Z1064⟩,⟨Z2180,(R (R Z6566 u34 34) u122 122),Z2180,Z2180⟩,⟨(R u127 Z3166 127),Z7296,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4616 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1355,(R (R Z5402 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2364,(R (R Z6765 u4 4) u88 88),Z2364,Z2364⟩,⟨Z3451,(R Z7540 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z660 79),Z4876,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R Z5813 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2573 113),Z6921,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3697,(R (R Z7733 u34 34) u35 35),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z787 79),(R Z5043 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1918 u102 102),(R Z6143 u40 40),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2888,Z7120,Z2888,Z2888⟩,(R (R Z3986 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4086 u76 76) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z905 90),(R (R Z5086 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2015,(R Z6254 u34 34),Z2015,Z2015⟩,⟨(R Z2987 u26 26),(R Z7178 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4310 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1177 u88 88),(R (R Z5319 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2246 44),Z6659,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3238 63),(R Z7400 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z460,Z4688,Z460,Z460⟩,⟨Z1400,(R Z5475 u102 102),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6812 u4 4),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3521,(R Z7599 u35 35),Z3521,Z3521⟩⟩,⟨⟨Z709,(R Z4935 u76 76),Z709,Z709⟩,⟨Z1606,Z5860,Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z6976,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3761,(R Z7828 u40 40),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4156 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z966,Z5188,Z966,Z966⟩,⟨Z2104,(R (R Z6373 u40 40) u88 88),Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R Z7217 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4456,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1205 u22 22),(R (R Z5361 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6729 u4 4),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3270 63),(R Z7504 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z512,(R Z4736 u76 76),Z512,Z512⟩,⟨Z1429,Z5661,Z1429,Z1429⟩,⟨(R u49 Z2511 49),(R (R (R Z6841 u4 4) u34 34) u40 40),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3579,(R Z7646 u34 34),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4957 u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6003 u4 4) u40 40),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2778 u22 22),(R Z7039 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4242,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1010,(R (R Z5207 u22 22) u86 86),Z1010,Z1010⟩,⟨(R u44 Z2139 44),Z6519,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3124,(R (R Z7248 u34 34) u35 35),Z3124,Z3124⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),Z4534,(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨(R u90 Z1322 90),(R (R Z5390 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2347,(R (R Z6750 u4 4) u88 88),Z2347,Z2347⟩,⟨Z3378,(R (R (R Z7524 u34 34) u40 40) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z618,(R (R Z4794 u22 22) u86 86),Z618,Z618⟩,⟨Z1490,(R Z5799 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R Z6879 u4 4),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3661,(R (R Z7688 u34 34) u35 35),Z3661,Z3661⟩⟩,⟨⟨Z758,(R Z5010 u76 76),Z758,Z758⟩,⟨Z1871,(R Z6075 u40 40),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z7100 u40 40),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4284 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R Z5279 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2187 u122 122),(R (R Z6574 u35 35) u40 40),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3195,(R (R Z7313 u40 40) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z411 1),Z4628,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1366,(R (R Z5406 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2371,(R (R Z6783 u4 4) u34 34),Z2371,Z2371⟩,⟨Z3460,(R (R Z7548 u40 40) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z682,Z4895,Z682,Z682⟩,⟨(R u90 Z1532 90),Z5822,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u52 (R u49 Z2596 49) 52),(R Z6948 u88 88),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3706,(R Z7746 u34 34),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z794 79),(R Z5047 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1932,Z6170,Z1932,Z1932⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R Z7128 u34 34) u35 35),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4098 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z5146,Z936,Z936⟩,⟨Z2028,Z6278,Z2028,Z2028⟩,⟨(R Z2991 u26 26),Z7200,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z294 u86 86),Z4348,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1187,(R (R Z5325 u22 22) u86 86),Z1187,Z1187⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6711 u122 122),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3256 127),(R Z7413 u34 34),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4706,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1404,(R Z5480 u102 102),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6819 u4 4) u34 34),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3536,Z7606,Z3536,Z3536⟩⟩,⟨⟨Z714,(R (R (R Z4940 u22 22) u76 76) u86 86),Z714,Z714⟩,⟨Z1629,Z5869,Z1629,Z1629⟩,⟨(R u113 Z2733 113),(R Z6985 u40 40),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3765,(R Z7842 u122 122),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4168,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R Z5193 u22 22) u86 86),Z971,Z971⟩,⟨Z2110,(R Z6395 u88 88),Z2110,Z2110⟩,⟨(R u127 Z3063 127),Z7225,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4466,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R (R Z5367 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2318,(R (R Z6734 u4 4) u88 88),Z2318,Z2318⟩,⟨(R u63 Z3274 63),(R Z7510 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4768 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1438,(R Z5722 u102 102),Z1438,Z1438⟩,⟨(R u49 Z2524 49),(R (R (R Z6847 u4 4) u34 34) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,(R (R Z7653 u35 35) u40 40),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z744 79),(R Z4964 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1758,(R (R Z6025 u4 4) u122 122),Z1758,Z1758⟩,⟨(R Z2800 u102 102),(R Z7083 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4255 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1020 u116 116),Z5236,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2146,(R Z6539 u34 34),Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R (R Z7256 u34 34) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z386,Z4550,Z386,Z386⟩,⟨(R u90 Z1331 90),(R (R Z5394 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2352,(R (R Z6754 u4 4) u34 34),Z2352,Z2352⟩,⟨Z3395,(R (R (R Z7530 u34 34) u88 88) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4798 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R Z5804 u102 102),Z1495,Z1495⟩,⟨(R u113 Z2540 113),Z6889,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3670,(R Z7695 u34 34),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5025 u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1893,(R Z6099 u122 122),Z1893,Z1893⟩,⟨(R u127 Z2847 127),(R Z7109 u35 35),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4292 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,Z5292,Z1130,Z1130⟩,⟨Z2229,(R Z6594 u35 35),Z2229,Z2229⟩,⟨Z3201,Z7335,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z426 1),Z4644,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R (R Z5411 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2378,(R (R Z6793 u4 4) u88 88),Z2378,Z2378⟩,⟨Z3465,(R Z7555 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z691,(R Z4910 u76 76),Z691,Z691⟩,⟨(R u90 Z1539 90),Z5839,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2634 113),(R (R Z6952 u40 40) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3738,(R Z7757 u34 34),Z3738,Z3738⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1948 u40 40),(R Z6194 u34 34),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2921 49),(R Z7133 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R Z5077 u22 22) u86 86),Z864,Z864⟩,⟨(R (R Z2002 u35 35) u40 40),Z6211,(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,⟨(R u113 Z2953 113),(R Z7156 u40 40),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R (R Z4302 u22 22) u86 86),Z244,Z244⟩,⟨Z1154,Z5301,Z1154,Z1154⟩,⟨(R Z2237 u108 108),Z6615,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3224 u122 122) u128 128),(R (R Z7355 u34 34) u40 40),(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4660,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z5416 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2387,(R (R Z6798 u4 4) u88 88),Z2387,Z2387⟩,⟨Z3493,(R Z7568 u34 34),Z3493,Z3493⟩⟩,⟨⟨Z702,(R Z4924 u76 76),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5848,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 Z2665 52),Z6960,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3746,(R Z7770 u35 35),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4110 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z5178,Z950,Z950⟩,⟨Z2076,(R Z6323 u40 40),Z2076,Z2076⟩,⟨(R u63 Z3035 63),(R (R Z7206 u35 35) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4368,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1192,(R (R Z5349 u22 22) u86 86),Z1192,Z1192⟩,⟨(R u44 Z2255 44),(R Z6720 u4 4),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3261 127),(R Z7451 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z492,Z4716,Z492,Z492⟩,⟨(R Z1418 u26 26),Z5504,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2478 u40 40),(R Z6831 u4 4),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3553,(R (R Z7617 u40 40) u122 122),Z3553,Z3553⟩⟩,⟨⟨Z719,(R (R (R Z4946 u22 22) u76 76) u86 86),Z719,Z719⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5966 u4 4),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2745 113),(R Z6999 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3797⟩⟩,⟨⟨⟨Z87,(R (R Z4190 u22 22) u86 86),Z87,Z87⟩,⟨Z981,(R (R Z5200 u22 22) u86 86),Z981,Z981⟩,⟨Z2130,(R Z6423 u40 40),Z2130,Z2130⟩,⟨(R u44 Z3087 44),(R Z7231 u40 40),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4500,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R (R Z5372 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2329,(R (R Z6739 u4 4) u35 35),Z2329,Z2329⟩,⟨Z3325,(R (R Z7515 u40 40) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4786 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,Z5741,Z1465,Z1465⟩,⟨(R u113 Z2529 113),(R Z6859 u4 4),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3614,Z7663,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z749 79),(R Z4989 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z6046 u88 88),Z1808,Z1808⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7088 u40 40) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3848⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4270 u22 22) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1048 u22 22),Z5254,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2167,(R Z6555 u34 34),Z2167,Z2167⟩,⟨(R u127 Z3163 127),(R (R Z7277 u40 40) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4604 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5399 u22 22) u86 86),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2359,(R Z6760 u4 4),Z2359,Z2359⟩,⟨Z3418,(R (R Z7537 u35 35) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z657 79),Z4855,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,(R Z5810 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z6905,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3684,(R (R Z7717 u40 40) u122 122),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z767 15),(R Z5038 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,(R Z6131 u34 34),Z1912,Z1912⟩,⟨Z2859,(R Z7117 u122 122),Z2859,Z2859⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4076 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R (R Z5083 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2009,Z6242,Z2009,Z2009⟩,⟨(R Z2961 u122 122),(R Z7174 u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z262,(R (R Z4306 u22 22) u86 86),Z262,Z262⟩,⟨Z1171,(R (R Z5315 u22 22) u86 86),Z1171,Z1171⟩,⟨(R u44 Z2243 44),(R Z6639 u40 40),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3229 u122 122) u128 128),(R Z7377 u40 40),(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4680,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5460,Z1393,Z1393⟩,⟨(R Z2398 u102 102),(R (R (R Z6805 u4 4) u88 88) u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3500,(R Z7591 u34 34),Z3500,Z3500⟩⟩,⟨⟨Z706,(R Z4931 u76 76),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5857,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R Z6973 u35 35),Z2700,Z2700⟩,⟨Z3758,(R (R Z7796 u35 35) u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4120 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,Z5183,Z961,Z961⟩,⟨(R Z2080 u102 102),(R Z6359 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3049 127),(R Z7211 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4438,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1202,(R (R Z5356 u22 22) u86 86),Z1202,Z1202⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R Z6724 u4 4) u40 40),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3267 63),(R (R Z7491 u34 34) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4726,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1424 90),(R Z5618 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2504 u128 128),(R (R Z6838 u4 4) u122 122),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3572,(R (R Z7643 u34 34) u35 35),Z3572,Z3572⟩⟩,⟨⟨Z723,(R (R (R Z4950 u22 22) u76 76) u86 86),Z723,Z723⟩,⟨Z1659,(R (R Z5994 u4 4) u35 35),Z1659,Z1659⟩,⟨(R Z2775 u22 22),(R Z7007 u35 35),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4206,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z998,(R (R Z5204 u22 22) u86 86),Z998,Z998⟩,⟨Z2135,(R Z6494 u34 34),Z2135,Z2135⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7241 u40 40),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4522,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R u90 Z1317 90),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2343,(R (R Z6747 u4 4) u122 122),Z2343,Z2343⟩,⟨Z3343,(R (R Z7521 u88 88) u122 122),Z3343,Z3343⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4791 u22 22) u86 86),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1480,(R Z5789 u102 102),Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R (R Z6867 u4 4) u40 40),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3618,Z7676,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z754 79),(R Z5006 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R Z6066 u35 35),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2824 63),(R (R Z7094 u88 88) u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1069,Z5266,Z1069,Z1069⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6567 u34 34) u122 122),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3175,(R Z7307 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z405 u88 88),(R Z4618 u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1356,(R (R Z5403 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2368,(R Z6767 u4 4),Z2368,Z2368⟩,⟨Z3452,(R Z7542 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z669,Z4890,Z669,Z669⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5814 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2574 113),(R Z6932 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3701,(R (R (R Z7734 u34 34) u35 35) u40 40),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z788 79),(R Z5044 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),Z6147,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z7121 u40 40),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩,(R (R Z3988 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4088 u76 76) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u86 86),(R (R Z5087 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2024,(R Z6255 u34 34),Z2024,Z2024⟩,⟨(R Z2988 u26 26),(R Z7181 u40 40),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4312 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1179 u88 88),(R (R Z5320 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6667,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3247 63),(R (R Z7401 u34 34) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z470,Z4692,Z470,Z470⟩,⟨Z1401,(R Z5477 u102 102),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6814 u4 4),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3522,(R Z7601 u35 35),Z3522,Z3522⟩⟩,⟨⟨Z710,(R Z4936 u76 76),Z710,Z710⟩,⟨Z1617,Z5863,Z1617,Z1617⟩,⟨(R u113 Z2727 113),Z6978,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3762,(R (R Z7829 u40 40) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4158,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z5189,Z967,Z967⟩,⟨Z2105,(R (R Z6375 u40 40) u88 88),Z2105,Z2105⟩,⟨(R u127 Z3057 127),(R Z7218 u35 35),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4458,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1235,Z1235⟩,⟨Z2295,(R (R Z6730 u4 4) u122 122),Z2295,Z2295⟩,⟨(R u63 Z3271 63),(R (R Z7505 u40 40) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4740 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1431 90),Z5707,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2514 49),(R (R Z6842 u4 4) u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3582,(R Z7648 u34 34),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z741 15),(R Z4960 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6007 u4 4),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2779 u22 22),Z7051,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4250,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1017 u88 88),Z5211,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u44 Z2140 44),(R (R Z6534 u34 34) u35 35),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3127 63),(R Z7249 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z4538,(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨(R u90 Z1325 90),(R (R Z5391 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2348,(R Z6751 u4 4),Z2348,Z2348⟩,⟨Z3380,(R (R Z7525 u34 34) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4795 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R Z5800 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R (R Z6880 u4 4) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3665,(R Z7689 u34 34),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z759 15),(R Z5011 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,Z6079,Z1873,Z1873⟩,⟨(R u127 Z2840 127),(R Z7106 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4286 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R Z5282 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6575 u35 35) u40 40),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3196,(R (R Z7319 u88 88) u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),Z4630,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1367,(R (R Z5408 u22 22) u86 86),Z1367,Z1367⟩,⟨Z2374,(R (R Z6784 u4 4) u35 35),Z2374,Z2374⟩,⟨Z3462,(R (R Z7550 u40 40) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z688,Z4898,Z688,Z688⟩,⟨(R u90 Z1533 90),Z5823,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R (R Z6949 u34 34) u88 88),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3733,(R (R Z7747 u34 34) u122 122),Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5051 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1933,Z6175,Z1933,Z1933⟩,⟨Z2912,(R Z7129 u34 34),Z2912,Z2912⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4100 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z939,(R Z5161 u102 102),Z939,Z939⟩,⟨Z2029,Z6286,Z2029,Z2029⟩,⟨Z3018,(R Z7202 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u102 102),Z4352,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1188,(R (R Z5326 u22 22) u86 86),Z1188,Z1188⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6713 u4 4),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3257 127),Z7436,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4708,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1411,Z5492,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6827 u4 4),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3540,Z7608,Z3540,Z3540⟩⟩,⟨⟨Z715,(R (R (R Z4941 u22 22) u76 76) u86 86),Z715,Z715⟩,⟨Z1630,(R Z5955 u4 4),Z1630,Z1630⟩,⟨(R u113 Z2738 113),(R (R Z6992 u34 34) u35 35),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3771,(R Z7851 u122 122),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4172,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R (R Z5195 u22 22) u86 86),Z972,Z972⟩,⟨Z2112,(R (R Z6398 u88 88) u122 122),Z2112,Z2112⟩,⟨Z3068,Z7227,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),Z4470,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R (R Z5368 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2319,(R Z6735 u4 4),Z2319,Z2319⟩,⟨Z3317,(R (R Z7511 u88 88) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z530 15),Z4769,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1445 u76 76),(R Z5723 u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2525 113),(R (R Z6848 u4 4) u35 35),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3595,(R Z7654 u35 35),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z745 79),(R Z4965 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6027 u4 4) u122 122),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2801 u86 86),(R Z7084 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3842⟩⟩,⟨⟨⟨Z173,(R (R Z4262 u22 22) u86 86),Z173,Z173⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5238 u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u44 Z2148 44),(R (R Z6542 u34 34) u40 40),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3152 127),(R Z7263 u35 35),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z390,(R Z4592 u102 102),Z390,Z390⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5395 u22 22) u86 86),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2353,(R (R Z6755 u4 4) u35 35),Z2353,Z2353⟩,⟨Z3397,(R (R Z7531 u35 35) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z646 79),Z4802,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R Z5805 u102 102),Z1496,Z1496⟩,⟨Z2541,Z6890,Z2541,Z2541⟩,⟨Z3672,(R Z7703 u35 35),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5026 u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1894,Z6103,Z1894,Z1894⟩,⟨(R u127 Z2849 127),Z7110,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4294 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1135,Z5294,Z1135,Z1135⟩,⟨Z2230,(R Z6595 u35 35),Z2230,Z2230⟩,⟨Z3211,Z7339,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z434 65),Z4646,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R (R Z5412 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2380,(R (R Z6794 u4 4) u88 88),Z2380,Z2380⟩,⟨Z3467,(R (R Z7556 u88 88) u122 122),Z3467,Z3467⟩⟩,⟨⟨Z693,(R Z4915 u76 76),Z693,Z693⟩,⟨Z1542,Z5841,Z1542,Z1542⟩,⟨(R u113 Z2635 113),(R Z6953 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3739,(R (R Z7758 u34 34) u122 122),Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5057 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z6195 u34 34),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u49 Z2927 49),(R Z7135 u34 34),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29044 ok29044)
