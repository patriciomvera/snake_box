import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s25518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 9298140881439586730008) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241755211) (lf 516152) (lf 6241755211) (lf 6241755211)) (node (lf 16040960209) (lf 108856349229104) (lf 16040960209) (lf 16040960209))) (node (node (lf 92919001325703) (lf 963877532842246168) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176664260750) (lf 8043645199630836695080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 90169080578056) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440295481) (lf 936856480001851448) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182728842672787832836) (lf 1008922877850550356) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 963880277192048712) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 9932570644) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 936857581124190278) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 900825483422728208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 14966489108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 11006705700) (lf 1876069) (lf 1876069)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 864791188308672540) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 1004418178778546244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 1098981670956531760) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 116561319460892) (lf 5033517067) (lf 5033517067)) (node (lf 12282388627) (lf 9298140890235679752232) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785941) (lf 846751500763332616) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 1098999263142838328) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 1008889885857349648) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1008926169741606988) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 8117513229723985657876) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248821441) (lf 13959495760) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 123151745384464) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 105014367158308) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008066820014244) (lf 103365233573926) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 107213658325008) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578863022218) (lf 117653516156956) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523123217) (lf 14966931530) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114419) (lf 13556596784) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154255887) (lf 1135014320159031342) (lf 3154255887) (lf 3154255887)) (node (lf 16443023509) (lf 8265069182209072152622) (lf 16443023509) (lf 16443023509)) (node (lf 12618104422856248672278) (lf 114358336749576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245805) (lf 9002956967253887303740) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598984) (lf 819747494782369808) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516155) (lf 9298276025712291807322) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 93469494558756) (lf 1827031) (lf 1827031)) (lf 3293449)) (node (node (lf 352291) (lf 83567984214040) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 1004413778987139114) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 11408900138) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162443))) (node (node (node (lf 13355786375) (lf 119859854393360) (lf 13355786375) (lf 13355786375)) (node (lf 892977) (lf 7084333443002902364200) (lf 892977) (lf 892977)) (node (lf 63227757764691) (lf 16376127604) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147495) (lf 1099008059235991600) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 981894683016511560) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161174) (lf 1116994970222952506) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825607806998102042) (lf 765693303735009300) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457138689183988937637950) (lf 8117504248913009967172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85232590957988797898440714) (lf 954858784151683088) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 140750441922720) (lf 1004410478170505224) (lf 140750441922720) (lf 140750441922720)) (node (lf 106994141370981130044981282) (lf 103365099356196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 88859811084653856798556166) (lf 819738700165857304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 134153237332016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501005) (lf 7674728333653995716650) (lf 8389501005) (lf 8389501005)) (lf 3539287)))) (node (node (node (node (lf 155655) (lf 3260777) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 783718697226534940) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448837) (lf 12818645048) (lf 5436448837) (lf 5436448837)) (node (lf 15973843152) (lf 458800) (lf 15973843152) (lf 15973843152))) (node (node (lf 110511187370117) (lf 107214061027356) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477615) (lf 900812289551695912) (lf 4362477615) (lf 4362477615)) (node (lf 51132995625029) (lf 747672311913824264) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 1098986069003108408) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876947) (lf 1008923977362178134) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 1135017065582264392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 103364025614356) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 114362765934666) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564833) (lf 963875879145439248) (lf 1564833) (lf 1564833)) (node (lf 1026937276696404162) (lf 1004400584444756004) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258149) (lf 6936741474914936373286) (lf 7047258149) (lf 7047258149)) (lf 3277107))) (node (node (node (lf 73733) (lf 3375485) (lf 73733) (lf 73733)) (node (lf 92919873962120) (lf 102259682131996) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858267791) (lf 107764958167108) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 13153894448) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 138551552344092) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 7084387489496965791790) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206597) (lf 103363220307976) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315739) (lf 107764756545596) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429659287) (lf 95660598853648) (lf 14429659287) (lf 14429659287)) (node (lf 8389107771) (lf 1135030259721961548) (lf 8389107771) (lf 8389107771)) (node (lf 123160135155924) (lf 129752305074196) (lf 123160135155924) (lf 123160135155924)) (node (lf 3227907) (lf 129756465823826) (lf 3227907) (lf 3227907))) (node (node (lf 2214797329) (lf 1117005965339246608) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 12819152934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274567) (lf 107763280150566) (lf 7047274567) (lf 7047274567)) (lf 3506497))) (node (node (node (lf 1105927) (lf 102258473984016) (lf 1105927) (lf 1105927)) (node (lf 401451) (lf 138546787221532) (lf 401451) (lf 401451)) (node (lf 53331750395921) (lf 13960208464) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028069) (lf 13959299120) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 927848737836482614) (lf 11745222795) (lf 11745222795)) (node (lf 134152365310100) (lf 864791189114060854) (lf 134152365310100) (lf 134152365310100)) (node (lf 135804116066455) (lf 9002956938666584981512) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653533) (lf 134153036005436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 720660063086346376) (lf 92364077334544) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564859) (lf 1826879) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695200) (lf 90163711967268) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457297)) (node (node (lf 1400995) (lf 1116976278524887064) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 105014769811498) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 1098971775351783466) (lf 7315742795) (lf 7315742795)) (lf 3408207))) (node (node (node (lf 13355901063) (lf 138549404860432) (lf 13355901063) (lf 13355901063)) (node (lf 892989) (lf 7084369471799921393704) (lf 892989) (lf 892989)) (node (lf 102158438020455122562727954) (lf 129755190755432) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 120958225186866) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 117660831105100) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 954868679756578880) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 765693307493105684) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 8117513256112264724548) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 1116988373152940048) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 14966390792) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 107763145932836) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 127005338443943) (lf 864774696439644184) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509461643) (lf 1004410480989077554) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554371817700) (lf 936842187961401386) (lf 138554371817700) (lf 138554371817700)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 1008898681950502940) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241755205) (lf 1004413780195098684) (lf 6241755205) (lf 6241755205)) (node (lf 1990771) (lf 134148203675696) (lf 1990771) (lf 1990771))) (node (node (lf 900803497552822404) (lf 105564055535644) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288670225) (lf 954855485617045544) (lf 3288670225) (lf 3288670225)) (node (lf 46734814781461) (lf 93467615510536) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712122612) (lf 990902974870536248) (lf 16712122612) (lf 16712122612))) (node (node (lf 117108257235077) (lf 756688302966505488) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916399583387) (lf 1008919572671742028) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057741) (lf 8117450179329202356244) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105597) (lf 8117513259410799607882) (lf 2105597) (lf 2105597))) (node (node (lf 1564827) (lf 1135012667535654928) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 909832139095752740) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 846767993437683750) (lf 7852564517) (lf 7852564517)) (lf 3424567))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 954868679756480540) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297806) (lf 945864786217418822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867109) (lf 1098986069003108400) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5167620107) (lf 878301994572759086) (lf 5167620107) (lf 5167620107)) (node (lf 12685041813) (lf 864786791067549742) (lf 12685041813) (lf 12685041813)) (node (lf 1098999269653364932) (lf 7748515291257270468616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846119099) (lf 7748542341442337062972) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 109955994845200) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 8265123246295321624660) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553499295956) (lf 91270471270436) (lf 138553499295956) (lf 138553499295956)) (node (lf 3318163) (lf 14764802140) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 1117012562409111568) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 1004400584847409194) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 11140923430) (lf 16040911015) (lf 16040911015)) (lf 3195205))) (node (node (node (lf 4764803079) (lf 105564055535632) (lf 4764803079) (lf 4764803079)) (node (lf 7315218469) (lf 981902372551442460) (lf 7315218469) (lf 7315218469)) (node (lf 12396644407632368042000) (lf 1004423677276291154) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712114405) (lf 14764703792) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 927848738104918074) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 9150485880549023481910) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 134149546344456) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664395965) (lf 108864805060676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87971199107208) (lf 1116985074618007568) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738222010417) (lf 105012487651336) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564941984) (lf 90166933192740) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277077)) (node (node (lf 11342749829) (lf 7379454317788934766616) (lf 11342749829) (lf 11342749829)) (node (lf 936859236700815496) (lf 122608163455024) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846266603) (lf 990885382684344362) (lf 16846266603) (lf 16846266603)) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 878301993096364056) (lf 22541666230281) (lf 22541666230281)) (node (lf 91276186993368266130636814) (lf 8264961092519480180776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 118211795902611) (lf 7748299118475156291592) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880279) (lf 882808885621522488) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 138546787221571) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 8265069192104676802624) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 882786895388868628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 129755526299716) (lf 2056415) (lf 2056415))) (node (node (lf 4093878293) (lf 1008906378532012048) (lf 4093878293) (lf 4093878293)) (node (lf 1663171) (lf 1099000913752653832) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 108862657576996) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 6715398561535624495238) (lf 9150485864056349065240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 14966734898) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1958119) (lf 134151828045866) (lf 1958119) (lf 1958119)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 864786790262095900) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139655) (lf 105015977771068) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 12616958000) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 10939367452) (lf 1138699) (lf 1138699)) (node (lf 11289668611578869858322) (lf 1134999473396219944) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045589) (lf 9127198728) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615723) (lf 14764703800) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237015) (lf 864774695634010128) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 981901273039798348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51132995575837) (lf 8707773011286746021908) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018081) (lf 134153975529546) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 1117002666804314128) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 12819136548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1098969576328527910) (lf 15906676901) (lf 15906676901)) (lf 3326265))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022219) (lf 109956263641116) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523156041) (lf 108864469794886) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724936101522781798484) (lf 990900775847247920) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 630801) (lf 107214061273134) (lf 630801) (lf 630801)) (node (lf 16443138197) (lf 8265006131814288850990) (lf 16443138197) (lf 16443138197)) (node (lf 9003002017000365523092) (lf 9002893888271801679880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419772) (lf 9002920938456868274236) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759301653) (lf 123151744991248) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091067) (lf 9298167936022699835476) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 6936741473815424745508) (lf 778327) (lf 778327)) (node (lf 3383707) (lf 16375513192) (lf 3383707) (lf 3383707))) (node (node (lf 15101075617) (lf 1135043453861691408) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874311) (lf 882810541734133802) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720617126) (lf 93462246850602) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 13086851088) (lf 4765048839) (lf 4765048839)) (node (lf 401445) (lf 1135026961187029020) (lf 401445) (lf 401445)) (node (lf 15101206729) (lf 14967079004) (lf 15101206729) (lf 15101206729)) (node (lf 16980549845) (lf 120953259130928) (lf 16980549845) (lf 16980549845))) (node (node (lf 5436219409) (lf 109964249628744) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407757334) (lf 9150539923744552026166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 7231871355800711905300) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345000124) (lf 8117477227315245695044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946378251) (lf 864786790262095888) (lf 1946378251) (lf 1946378251)) (node (lf 106115624304800) (lf 105012487716872) (lf 106115624304800) (lf 106115624304800)) (node (lf 942181) (lf 891802890870915108) (lf 942181) (lf 942181)) (lf 3424537)) (node (node (lf 30239724216359) (lf 7084333434206809341976) (lf 30239724216359) (lf 30239724216359)) (node (lf 114362699776136) (lf 122609640030256) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040943787) (lf 103365502009386) (lf 16040943787) (lf 16040943787)) (lf 3359063))) (node (node (node (lf 79791760533807327459983364) (lf 107212584878104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218744414351) (lf 7379562412976084877352) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 6125057697579801018376) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 103361072824376) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 981897981551394894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 9150548936441364922432) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555817037) (lf 1062930883168043028) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023615) (lf 1062957271447568452) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 102259682131984) (lf 270359) (lf 270359)) (node (lf 97926681115943860034904130) (lf 860290892853379092) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 8707773020082839044132) (lf 1925283) (lf 1925283)) (lf 3359023)) (node (node (lf 8486322024707295297670) (lf 1008889885857775640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448843) (lf 107764957872184) (lf 5436448843) (lf 5436448843)) (node (lf 16040943791) (lf 97863514603568) (lf 16040943791) (lf 16040943791)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 9150593950447406153752) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315497035) (lf 1564728) (lf 7315497035) (lf 7315497035)) (node (lf 17248919761) (lf 111055640920112) (lf 17248919761) (lf 17248919761))) (node (node (lf 110511187370119) (lf 1008913529116033048) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664227982) (lf 8265006128515753967656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206032956583854226) (lf 738665112659066888) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926621122665) (lf 13153894456) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83418980732527781374738436) (lf 1117009268907638868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064487963) (lf 981894675969966152) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398294557) (lf 990873288056438804) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 115462009143366) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 105558217064464) (lf 1319067) (lf 1319067)) (node (lf 117111478853765) (lf 105013293416468) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 129753378816036) (lf 7315726437) (lf 7315726437)) (lf 3326257))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 100060658843676) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 13154902084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 891820483057057840) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 117660831105052) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 9298167911833444024360) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 9127264264) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599019) (lf 129749620686904) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893331) (lf 1116976278524854288) (lf 10268893331) (lf 10268893331)) (node (lf 4362575931) (lf 1117012562409111628) (lf 4362575931) (lf 4362575931)) (node (lf 139103053766869) (lf 9002956945263654748180) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 134154378182736) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 136347495530512) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 1099000915631702052) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 846767996390572070) (lf 1892455) (lf 1892455)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 95668450738192) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 119852807847964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 1004423676739420234) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576213) (lf 990902974870536240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301739535) (lf 878307492667850806) (lf 5301739535) (lf 5301739535)) (node (lf 103366039732372) (lf 9150539919346505515054) (lf 103366039732372) (lf 103366039732372)) (node (lf 12618104422856248573974) (lf 936823496263729160) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180253) (lf 120958896275516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345582600) (lf 837761893560287248) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516151) (lf 9298276029010826690656) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 8117333094534983532580) (lf 1827023) (lf 1827023)) (lf 3326217)) (node (node (lf 417827) (lf 954846689523630104) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 1004418177033715754) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757367775272) (lf 990885382684278826) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3195211))) (node (node (node (lf 11208351879) (lf 123156241842192) (lf 11208351879) (lf 11208351879)) (node (lf 499749) (lf 7379481348182792060968) (lf 499749) (lf 499749)) (node (lf 47834460741651) (lf 16376389748) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147479) (lf 11945836594) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 1008916280780783688) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220062870) (lf 900825483691229248) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733439179) (lf 765693304271880212) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 936856481612562500) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 963865983540641808) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 891817738707189768) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 8117414159328276348964) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 88859811120682653817520134) (lf 9150404799263056248856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 134155384815664) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788191944845590604) (lf 7674737340853250474026) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 819747494782369820) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625501773) (lf 882810542942093372) (lf 59929625501773) (lf 59929625501773)) (node (lf 140753462198480) (lf 120952453529648) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 110512261111941) (lf 107214597963804) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719377) (lf 7600959370658021179432) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045651) (lf 765686706665242632) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477940) (lf 13288128568) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117108257235091) (lf 1008926176385433690) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550665754) (lf 8265069196502723313736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767885) (lf 9002857866071852417044) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658034753) (lf 8117504252211544850506) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826977) (lf 981890277923356688) (lf 1826977) (lf 1826977)) (node (lf 954873085387358340) (lf 1004406082002976804) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852630117) (lf 93469628776486) (lf 7852630117) (lf 7852630117)) (lf 3309875))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 11342758024) (lf 1116994970222805020) (lf 11342758024) (lf 11342758024)) (node (lf 113813078204559) (lf 1062957277017636932) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 990899676335603760) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 900827139132686376) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 8264979110216524578862) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 8707709954294892953608) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 8707746011679214305340) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 100059182235664) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 1135043453861691468) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520916) (lf 134150351650836) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3252619) (lf 134154512400466) (lf 3252619) (lf 3252619))) (node (node (lf 4362346521) (lf 1135020364117164048) (lf 4362346521) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 14966636582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 9002893904764476096550) (lf 7047274535) (lf 7047274535)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 102265520603152) (lf 1006706695) (lf 1006706695)) (node (lf 7315267627) (lf 981901273039798300) (lf 7315267627) (lf 7315267627)) (node (lf 53331750363153) (lf 14966980688) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028053) (lf 114356189265968) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 1008913531129298998) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675118133396) (lf 7822284278442500816950) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1108007568553951430) (lf 120955406614536) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653501) (lf 1062952873401057340) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 720660063086346376) (lf 927833887449874448) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564855) (lf 860268901815189512) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095471648) (lf 846766893926055972) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490065)) (node (node (lf 1466531) (lf 1134990677302804504) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 105015306240048) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 97867943788586) (lf 7315742763) (lf 7315742763)) (lf 3440975))) (node (node (node (lf 13356032135) (lf 138551552344080) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 7379517376979811090472) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 134153237332072) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 11946229810) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 119859854393420) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 981890277923455040) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 9002776801278559600660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 9002956971651933814852) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 1135002771930857488) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 105012488110088) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 8117450188125295378468) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 100616656707719) (lf 8265006119719660945432) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 945860937054306354) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 115460130095146) (lf 1957999) (lf 1957999)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 1116985074618007580) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315497029) (lf 1004418178241675324) (lf 7315497029) (lf 7315497029)) (node (lf 7852679251) (lf 882808885621522480) (lf 7852679251) (lf 7852679251))) (node (node (lf 900812293645844612) (lf 107215269134364) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477585) (lf 981877083783921704) (lf 4362477585) (lf 4362477585)) (node (lf 64327135158293) (lf 8117333079141820743688) (lf 64327135158293) (lf 64327135158293)) (node (lf 17181909238) (lf 1062960569982206008) (lf 17181909238) (lf 17181909238))) (node (node (lf 14295441557) (lf 783709901133381648) (lf 14295441557) (lf 14295441557)) (node (lf 138001394393259) (lf 1117005965339246668) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555702301) (lf 9002893894868871446548) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050849) (lf 8707809069770579001418) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 109956263641104) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 1004413778584485924) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 882796790993518630) (lf 6778560549) (lf 6778560549)) (lf 3506487))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 7181033515) (lf 1008911876090232860) (lf 7181033515) (lf 7181033515)) (node (lf 8781650092566125265038) (lf 13289119814) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867093) (lf 936857579513495600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 139269) (lf 878307492130979886) (lf 139269) (lf 139269)) (node (lf 16443220147) (lf 7600923345159537033262) (lf 16443220147) (lf 16443220147)) (node (lf 990909030104334484) (lf 107761266884616) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072701) (lf 111063291478076) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 5100503056) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 9150566961834990714964) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 747687705076613156) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 129757136912476) (lf 3326211) (lf 3326211))) (node (node (lf 6510092321) (lf 1135026961187029008) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453701) (lf 846770192662364202) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 129753513033766) (lf 16577781959) (lf 16577781959)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 107215269134352) (lf 2617368583) (lf 2617368583)) (node (lf 499755) (lf 1008923970718318620) (lf 499755) (lf 499755)) (node (lf 123709085573321) (lf 1062972121699680338) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712114389) (lf 852016) (lf 16712114389) (lf 16712114389))) (node (node (lf 44531361898505) (lf 107215269232704) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 954863182198439990) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 90169885884436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 891820485338775620) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87971199090824) (lf 1134999473395925008) (lf 87971199090824) (lf 87971199090824)) (node (lf 96718788228421268288241696) (lf 122604673695752) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005126304) (lf 1062939679261065252) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293461)) (node (node (lf 15369314469) (lf 756688305382555672) (lf 15369314469) (lf 15369314469)) (node (lf 936859236700815496) (lf 107764957872176) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 7231970447087142141994) (lf 15906726091) (lf 15906726091)) (lf 3162451))) (node (node (node (lf 40133852274697) (lf 878307490654584856) (lf 40133852274697) (lf 40133852274697)) (node (lf 91277957943850287122169870) (lf 9150404808059149271080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361361107) (lf 81372987424776) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880247) (lf 936852081955274808) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 138551552344140) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 9150512907644345892928) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956382669815962) (lf 9932505108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 134153572876356) (lf 2056383) (lf 2056383))) (node (node (lf 6241361941) (lf 1116992771199516688) (lf 6241361941) (lf 6241361941)) (node (lf 1728707) (lf 860277698713649172) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 8707755005684329529380) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 8486322024707362447522) (lf 927825091357147160) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8634058124478159274122) (lf 105015306682418) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958095) (lf 97860293378096) (lf 1958095) (lf 1958095)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 95662612267036) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028331806791) (lf 1099000917242314812) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 990895278289027120) (lf 16577896691) (lf 16577896691))) (node (node (lf 352267) (lf 5100822556) (lf 352267) (lf 352267)) (node (lf 11289920813158002606098) (lf 8265069178910537269288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135043605) (lf 74773770403848) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 852024) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 83567984181264) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 1008922871206674508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 114359142055956) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018049) (lf 9003002010946742485066) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 113254932774928) (lf 1564815) (lf 1564815)) (node (lf 118211393167559) (lf 11006631972) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 801731996895559718) (lf 16443547845) (lf 16443547845)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 107212584452112) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 1117002666804314140) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412365) (lf 1098987173548294214) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724936103172250566740) (lf 108858631045168) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 630813) (lf 927848737299611694) (lf 630813) (lf 630813)) (node (lf 12684927125) (lf 9150449847353957941294) (lf 12684927125) (lf 12684927125)) (node (lf 1098999269653250196) (lf 7674737322161552801800) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658288700) (lf 114361826410556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759285257) (lf 136347495137296) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 8265123247394833252438) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 7231889378995314442276) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 134156257230956) (lf 3178761) (lf 3178761))) (node (node (lf 123158188531864) (lf 783709901133414424) (lf 123158188531864) (lf 123158188531864)) (node (lf 44535120453641) (lf 1004410480452206634) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 846770192460939306) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 113262784528400) (lf 9597689991) (lf 9597689991)) (node (lf 7315267621) (lf 1117015860944044060) (lf 7315267621) (lf 7315267621)) (node (lf 123159329751240) (lf 1564776) (lf 123159329751240) (lf 123159329751240)) (node (lf 16443547861) (lf 1062970465587003440) (lf 16443547861) (lf 16443547861))) (node (node (lf 82209907429036952849072136) (lf 927851487487967304) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968418983) (lf 864793388137316410) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072629275) (lf 7748380189865518874644) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056879) (lf 8707773037675025088580) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 900815587817930768) (lf 3959660571) (lf 3959660571)) (node (lf 140750441922748) (lf 860290892048072712) (lf 140750441922748) (lf 140750441922748)) (node (lf 876647) (lf 11006312484) (lf 876647) (lf 876647)) (lf 3490073)) (node (node (lf 30239724199943) (lf 6863008534118911098904) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 1564720) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 8117414162626811232298) (lf 16846250155) (lf 16846250155)) (lf 3408215))) (node (node (node (lf 79791760605864921497911300) (lf 927848735823216664) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971431) (lf 864783492532666408) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361344659) (lf 6272631650169745866760) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 1062952873400696888) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 1008919579315667022) (lf 1220629) (lf 1220629)) (node (lf 11511056563710617518104) (lf 9298276011418640646208) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725987057755) (lf 97866467393556) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 1098986069003403332) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 927843783054671888) (lf 221207) (lf 221207)) (node (lf 97926090784102505085681668) (lf 882810540257738772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 114360215797796) (lf 1990851) (lf 1990851)) (lf 3506479)) (node (node (lf 1384489) (lf 1116976278525280280) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 122608700391480) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 1062947375842476080) (lf 16040911055) (lf 16040911055)) (lf 3539297))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 31339370061863) (lf 9298167903037351002136) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132727140421) (lf 778296) (lf 51132727140421) (lf 51132727140421)) (node (lf 140753462198480) (lf 114354578456624) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 110512261111943) (lf 1116999920173121560) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781505959233624260750) (lf 9150449844055423057960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 8707601867903835865096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 990899676335603768) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981044251920580612) (lf 1135023667417153620) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 67624059232307) (lf 1008916274136842312) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725718605901) (lf 1098959680723943444) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067553) (lf 13288407110) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 927847081589604368) (lf 1319063) (lf 1319063)) (node (lf 125907571875973) (lf 860280998322323492) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 134151425392676) (lf 7852597349) (lf 7852597349)) (lf 3162419))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919873962120) (lf 1116992771199516700) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858300615) (lf 14966882372) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 909834881834975280) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 123158389325852) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 7084369475098456277038) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 74773770469384) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 134148204068920) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893319) (lf 1134990677302771728) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 1135026961187029068) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 120956211920916) (lf 139103322218709) (lf 139103322218709)) (node (lf 3187075) (lf 120960372670546) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 138546787221520) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 91263693422630) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 8707709970787567370278) (lf 7449944167) (lf 7449944167)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 107214061027344) (lf 13221666949) (lf 13221666949)) (node (lf 3288686629) (lf 123151745384476) (lf 3288686629) (lf 3288686629)) (node (lf 53331750395977) (lf 1062960575552520266) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549875) (lf 1062960569982206000) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239499) (lf 900827140072210486) (lf 3154239499) (lf 3154239499)) (node (lf 134153036513444) (lf 9298167915131978907694) (lf 134153036513444) (lf 134153036513444)) (node (lf 135804116164807) (lf 115457848393736) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180221) (lf 12617318460) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84122774184073) (lf 864783491727163408) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 122606552866852) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 765702103586127908) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 1351843) (lf 981868287690506264) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 12819185706) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757233557544) (lf 93465468076074) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3260747))) (node (node (node (lf 13355835527) (lf 123158389325840) (lf 13355835527) (lf 13355835527)) (node (lf 7315365925) (lf 783718699239850024) (lf 7315365925) (lf 7315365925)) (node (lf 102158438020456222141603906) (lf 1062972122370768988) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 103366038880306) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 113262784528460) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 9150485886046581620800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 6936741465019331723284) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 8707800059272789360708) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 981880382318559248) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 1004418174752014344) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8707709969688055742500) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 100617059377319) (lf 7084387477402337886232) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 1004406082942500914) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 108863060230186) (lf 16980484331) (lf 16980484331)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 864783491727163420) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241787981) (lf 1004410481660166204) (lf 6241787981) (lf 6241787981)) (node (lf 17181819088) (lf 6979780656) (lf 17181819088) (lf 17181819088))) (node (node (lf 110512261243017) (lf 102265520603164) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622097) (lf 9150485872852442087464) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132995624981) (lf 6936741458422261956616) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477940) (lf 936859778536783928) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14295408787) (lf 1135030264486920288) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550600218) (lf 9150539933640156676168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 7748515297854340235284) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 8707800062571324244042) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 1008911876090232848) (lf 1269911) (lf 1269911)) (node (lf 1026930679425286276) (lf 882810541331480612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 801731996492890150) (lf 7315693637) (lf 7315693637)) (lf 3326259))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 11342741640) (lf 1135009369000722460) (lf 11342741640) (lf 11342741640)) (node (lf 8781650092566125297862) (lf 1062972120760156228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 107759119401008) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 909820593553129611) (lf 107213658619944) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 8929061901273685835922) (lf 9150422825756193669166) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 7305793433487435923464) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 9002893916859104002108) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 102258473926672) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 9150539936938691559502) (lf 4362575901) (lf 4362575901)) (node (lf 138553499295962) (lf 9003001981259928535060) (lf 138553499295962) (lf 138553499295962)) (node (lf 3260675) (lf 9003002015344788996178) (lf 3260675) (lf 3260675))) (node (node (lf 6509830169) (lf 1117009263874179088) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 105014769352746) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 114360350015526) (lf 6912794663) (lf 6912794663)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 102259078152208) (lf 1543577607) (lf 1543577607)) (node (lf 4093992997) (lf 1008922871206674460) (lf 4093992997) (lf 4093992997)) (node (lf 12396644407632502292552) (lf 14094426194) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980582645) (lf 1062963868517138480) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222791) (lf 1116999922186387510) (lf 11745222791) (lf 11745222791)) (node (lf 134153036398740) (lf 9150449851752004452406) (lf 134153036398740) (lf 134153036398740)) (node (lf 999917328870719638) (lf 9127657480) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527069) (lf 9003074060844199149628) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 87971199107220) (lf 954855485616750608) (lf 87971199107220) (lf 87971199107220)) (node (lf 1564847) (lf 860277697908342792) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450596896) (lf 936838887815643172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178773)) (node (node (lf 1351717) (lf 6715371531134182948888) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 12818251824) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181262891) (lf 846770192461004842) (lf 7181262891) (lf 7181262891)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 107212584484888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 819747496258879528) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953392339) (lf 6051198663690790535176) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130775) (lf 129754318340146) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 123158389325900) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 1008911876090331200) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191345281055680184474) (lf 81367618945044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 120959433146436) (lf 2056439) (lf 2056439))) (node (node (lf 981886983751221386) (lf 837769590141796368) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1614019) (lf 1062954524547579912) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 8707745998485074772004) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 127005875314855) (lf 9150449835259330035736) (lf 127005875314855) (lf 127005875314855)) (node (lf 981897982089117834) (lf 1004418177570586674) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 11409358890) (lf 7449731119) (lf 7449731119)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 1134999473395925020) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315628109) (lf 14966816828) (lf 7315628109) (lf 7315628109)) (node (lf 7852679219) (lf 891816085010481200) (lf 7852679219) (lf 7852679219))) (node (node (lf 900812294652502150) (lf 109964249595932) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11215908654132681310224) (lf 1008898681950797864) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327672045637) (lf 74770549178376) (lf 64327672045637) (lf 64327672045637)) (node (lf 17181909236) (lf 13959299128) (lf 17181909236) (lf 17181909236))) (node (node (lf 14295408773) (lf 819738698689216528) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109995) (lf 1135020364117164108) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 111060607123476) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050817) (lf 120959835799626) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 927851479636181008) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 1004418176631062564) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 11140464678) (lf 16443613413) (lf 16443613413)) (lf 3522871))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 102816082649227) (lf 1116998268757737500) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 14966898758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 945864778902454320) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 237585) (lf 900827139535339566) (lf 237585) (lf 237585)) (node (lf 12013838485) (lf 7822284274044454305838) (lf 12013838485) (lf 12013838485)) (node (lf 1098999269653364884) (lf 8117450172732132589576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727732084845) (lf 8117477222917199183932) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7896026202252887867526) (lf 113254932381712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559227) (lf 9298140914424935563348) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 765702099828031524) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 134155183489116) (lf 3350935) (lf 3350935))) (node (node (lf 12953329817) (lf 1117015860944044048) (lf 12953329817) (lf 12953329817)) (node (lf 57729259987013) (lf 846770194809847850) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 134151559610406) (lf 16577781927) (lf 16577781927)) (lf 3260741))) (node (node (node (lf 4764852231) (lf 109964249595920) (lf 4764852231) (lf 4764852231)) (node (lf 892971) (lf 1008926169741606940) (lf 892971) (lf 892971)) (node (lf 14027448521) (lf 1099000918718709842) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461525) (lf 15838576688) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3288473609) (lf 1008913531800387648) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 981884780365316150) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 747678905225494548) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 7674755369545411149892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 819750793317302288) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288176160) (lf 860285394489851912) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153045214564843680) (lf 1098968476816900132) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326229)) (node (node (lf 1026913085091496068) (lf 7822176175558769311768) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 110514207752328) (lf 108864469516336) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906726059) (lf 7453331375972059414570) (lf 15906726059) (lf 15906726059)) (lf 3277139))) (node (node (node (lf 40134926016521) (lf 900827138058944536) (lf 40134926016521) (lf 40134926016521)) (node (lf 91277957943850287122137102) (lf 7084387486198430908456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410819158163) (lf 8117233999950018412552) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781975) (lf 12616958008) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 954876383787122766) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 9150539929242110165056) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 990873288056373268) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 8707854102468317904964) (lf 2023663) (lf 2023663))) (node (node (lf 6241624093) (lf 1135007169977434128) (lf 6241624093) (lf 6241624093)) (node (lf 1613893) (lf 860280997248581652) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 111061680865316) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 8486285992611741450374) (lf 954846689524023320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921925) (lf 1062972119552196658) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958063) (lf 882803388063301680) (lf 1958063) (lf 1958063)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 927837185984806940) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028197523471) (lf 891820491177246788) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846332147) (lf 103361072824368) (lf 16846332147) (lf 16846332147))) (node (node (lf 614411) (lf 13086851100) (lf 614411) (lf 614411)) (node (lf 11289920815357025861650) (lf 9150539916047970631720) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510330785989) (lf 1062924286098276360) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 15838576696) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 954846689523597328) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 1117009263874179148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718491165) (lf 8117504222524730900500) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105569) (lf 9003074068540780544074) (lf 2105569) (lf 2105569))) (node (node (lf 1826959) (lf 116553870311440) (lf 1826959) (lf 1826959)) (node (lf 127007486189767) (lf 14966620196) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547813) (lf 846767993437749286) (lf 16443547813) (lf 16443547813)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 10938974224) (lf 10000343173) (lf 10000343173)) (node (lf 1053944579064422562) (lf 113254932774940) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523155985) (lf 1004418179181199434) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028083) (lf 936859778536783920) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797112474236436484) (lf 954870335063883822) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 16443220133) (lf 9298023799943902789678) (lf 16443220133) (lf 16443220133)) (node (lf 1761367) (lf 108860778528776) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 8117504244514963456060) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330320810210796666888) (lf 138546786828304) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138551351550138) (lf 9150593986731289870426) (lf 138551351550138) (lf 138551351550138)) (node (lf 1843423) (lf 7305676355290286866468) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 1099008059235991656) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 819738698689249304) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 891817740988891178) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004648) (lf 882798990016774186) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 116561319460880) (lf 10134560903) (lf 10134560903)) (node (lf 499761) (lf 1135030259721961500) (lf 499761) (lf 499761)) (node (lf 1728595) (lf 1826920) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 129749620686896) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1204243) (lf 954873085252239432) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 9150449853951027707962) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961242) (lf 91269397528596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 9002920942854914785348) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 95662612267024) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151776) (lf 1004406080123928584) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942183) (lf 90166933258276) (lf 942183) (lf 942183)) (lf 3244315)) (node (node (lf 56628540203047) (lf 7084369463003828371480) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 778288) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 846770195413827626) (lf 15772246187) (lf 15772246187)) (lf 3424599))) (node (node (node (lf 79791760605869319544422404) (lf 954870333587488792) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 855780147877691534) (lf 7600923341861002149928) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056162730178) (lf 738665108900970504) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 891820483057057848) (lf 2039929) (lf 2039929))) (node (node (lf 46730922074131) (lf 1135020368882270286) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511308769138242404392) (lf 927851479636213832) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 53332555816989) (lf 846758097833099284) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 9003074065242245660740) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 1008908577555300368) (lf 221199) (lf 221199)) (node (lf 97926681079912863791333380) (lf 891817739512496148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 936838889426518052) (lf 1990819) (lf 1990819)) (lf 3522863)) (node (node (lf 26940786663461) (lf 9150539907251877609496) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 108864469516344) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 103358120001584) (lf 16040911023) (lf 16040911023)) (lf 3162467))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 9298275989428408090648) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 1826872) (lf 59928820162629) (lf 59928820162629)) (node (lf 17181819116) (lf 115454224302128) (lf 17181819116) (lf 17181819116))) (node (node (lf 92919001325701) (lf 95668450738204) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719401) (lf 9298023796645367906344) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 747672308692598792) (lf 1744981) (lf 1744981)) (node (lf 70926621024313) (lf 1062957271447273528) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10182981046450943836164) (lf 981902379597906006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94902964506261946789871642) (lf 1117002666804346952) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398229021) (lf 7674692292762348781588) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067521) (lf 129755660517446) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 954868679756480528) (lf 1319055) (lf 1319055)) (node (lf 125908377182341) (lf 122606552743972) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 1062939679261524004) (lf 7047258181) (lf 7047258181)) (lf 3195187))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 11342758052) (lf 864793387331960860) (lf 11342758052) (lf 11342758052)) (node (lf 131405666967751) (lf 1004423676336767044) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 936856480001851440) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 138549404860444) (lf 11476885643) (lf 11476885643)) (node (lf 16308986035) (lf 8264961095818015064110) (lf 16308986035) (lf 16308986035)) (node (lf 134704470319253) (lf 1062924286098341896) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980598971) (lf 7453367414664683094076) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282175639) (lf 92361661317136) (lf 12282175639) (lf 12282175639)) (node (lf 4094124061) (lf 1117015860944044108) (lf 4094124061) (lf 4094124061)) (node (lf 1135030266232520916) (lf 9932963860) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3219847) (lf 14093713490) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 1008919572671741968) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 91265840906278) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986815079) (lf 7748515307749944885286) (lf 7986815079) (lf 7986815079)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 107214597963792) (lf 13221798021) (lf 13221798021)) (node (lf 4094042155) (lf 136347495530524) (lf 4094042155) (lf 4094042155)) (node (lf 44535388905489) (lf 1062972121162809418) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662549) (lf 1098989367538040880) (lf 16443662549) (lf 16443662549))) (node (node (lf 5301985295) (lf 107214598144054) (lf 5301985295) (lf 5301985295)) (node (lf 134153036513428) (lf 7379562420672666271798) (lf 134153036513428) (lf 134153036513428)) (node (lf 118211661586583) (lf 8117513223126915891208) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719085) (lf 129754989428796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88520954912905) (lf 900812289282998288) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581247) (lf 14965792816) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695248) (lf 9002776810074652622884) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3375377)) (node (node (lf 1368227) (lf 1008889885857382424) (lf 1368227) (lf 1368227)) (node (lf 114912455614661) (lf 1004423674591936554) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 1062942977795948586) (lf 1925227) (lf 1925227)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 136352529055760) (lf 11208417415) (lf 11208417415)) (node (lf 892965) (lf 9150368779262130241576) (lf 892965) (lf 892965)) (node (lf 102158438002440724053245970) (lf 1099000919389798492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 107764085456946) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 116561319460940) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 927847081589702720) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 93468420816916) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 115461874925636) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 1008901980485435408) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 12818907144) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7674728330355460833316) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 96218610196615) (lf 7379562404179991855128) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410416439435) (lf 882810542271004722) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484325) (lf 114360618450986) (lf 16980484325) (lf 16980484325)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 31339370061861) (lf 92364077334556) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315529805) (lf 891817742196850748) (lf 7315529805) (lf 7315529805)) (node (lf 17181802704) (lf 129749620293680) (lf 17181802704) (lf 17181802704))) (node (node (lf 756688309476966532) (lf 107214866432028) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362477609) (lf 927833887450169384) (lf 4362477609) (lf 4362477609)) (node (lf 64327135158341) (lf 7453250292487068925960) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200477940) (lf 13556596792) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10268876933) (lf 83564762955792) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648939) (lf 981897974504865868) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767837) (lf 107762072190996) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050873) (lf 115462277578826) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1116998268757737488) (lf 1269903) (lf 1269903)) (node (lf 8412670170696942895236) (lf 1004410480049553444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 91263223595046) (lf 7852564549) (lf 7852564549)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 105558217064476) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 1098986074036666436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 1062957271447273520) (lf 2007157) (lf 2007157))) (node (node (lf 139275) (lf 927848736896958504) (lf 139275) (lf 139275)) (node (lf 12685041829) (lf 7379562416274619760686) (lf 12685041829) (lf 12685041829)) (node (lf 134704470204565) (lf 7674728314962298044424) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 108864268189756) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 105557411463184) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 9150593980134220103758) (lf 8389140541) (lf 8389140541)) (node (lf 138553297944788) (lf 1098959680724336660) (lf 138553297944788) (lf 138553297944788)) (node (lf 3285391) (lf 1098993765584797778) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 1135023662652096528) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 122606955397162) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 9002956955159259398182) (lf 16040911047) (lf 16040911047)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 107214866432016) (lf 2617319431) (lf 2617319431)) (node (lf 352293) (lf 1135023662652096540) (lf 352293) (lf 352293)) (node (lf 12396576851988690042896) (lf 14966997074) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905641205973) (lf 14093533232) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13892706439) (lf 900827140340645946) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 900819986133090358) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 129751499767816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527037) (lf 7674737355146901635140) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84122707067016) (lf 1008898681950502928) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 860280996443275272) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 11006246948) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195157)) (node (node (lf 10773348921001831055364) (lf 7084306412609045069848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114362699792580) (lf 105015977410608) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040960235) (lf 11408965674) (lf 16040960235) (lf 16040960235)) (lf 3490127))) (node (node (node (lf 1122313) (lf 878297595049787416) (lf 1122313) (lf 1122313)) (node (lf 61026184060971) (lf 7822239234749645635624) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605092925651) (lf 7231790284410349322248) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130743) (lf 134152364916786) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 136352529055820) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 1116998268757835840) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 846758097833033748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 13154189380) (lf 2056431) (lf 2056431))) (node (node (lf 6241361947) (lf 864791188308672528) (lf 6241361947) (lf 6241361947)) (node (lf 1630403) (lf 1098983321566609416) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 7674737337554715590692) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 127005875364007) (lf 900803493458673688) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 12819251250) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958123) (lf 129753781469226) (lf 1958123) (lf 1958123)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 819750793317302300) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 1004423675799896124) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 945859281344233520) (lf 8255332403) (lf 8255332403))) (node (node (lf 900812294652502148) (lf 5100560412) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466419) (lf 1116985074618302504) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 936823494652854280) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 14093533240) (lf 2056315) (lf 2056315))) (node (node (lf 954846693886673028) (lf 837753097467133968) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010609527555859234970) (lf 963886874261880908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556749) (lf 8117477200926966628372) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105593) (lf 129755928952906) (lf 2105593) (lf 2105593))) (node (node (lf 1564823) (lf 1008916274136809488) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 11006369828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 1062940778772693030) (lf 15906676933) (lf 15906676933)) (lf 3277113))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 1135012667535654940) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 990900782491205702) (lf 1712209) (lf 1712209)) (node (lf 13724918087124272316500) (lf 13288128560) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5167620113) (lf 95668450983982) (lf 5167620113) (lf 5167620113)) (node (lf 16443138213) (lf 7896071250339426730030) (lf 16443138213) (lf 16443138213)) (node (lf 1098995421161226388) (lf 882780300735184904) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366109) (lf 8707773033276978577468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1253401) (lf 116553869918224) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 9150593983432754987092) (lf 139101174472891) (lf 139101174472891)) (node (lf 778331) (lf 765702100364902436) (lf 778331) (lf 778331)) (node (lf 3449251) (lf 15838576744) (lf 3449251) (lf 3449251))) (node (node (lf 15100813465) (lf 1135030259721961488) (lf 15100813465) (lf 15100813465)) (node (lf 40136939708425) (lf 1004406082405629994) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 801734195516145706) (lf 15503777959) (lf 15503777959)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 10939367440) (lf 4764917767) (lf 4764917767)) (node (lf 4094042149) (lf 1117012562409111580) (lf 4094042149) (lf 4094042149)) (node (lf 15101206735) (lf 14765514844) (lf 15101206735) (lf 15101206735)) (node (lf 16980549861) (lf 16375513136) (lf 16980549861) (lf 16980549861))) (node (node (lf 5435957257) (lf 1116999922857476160) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407855638) (lf 1116992771199696950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 747678905762365460) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 111063828348996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1946378259) (lf 837765192095219728) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268019740704) (lf 1004400582565707784) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 843877) (lf 97867541135396) (lf 843877) (lf 843877)) (lf 3375385)) (node (node (lf 1368103) (lf 9150341748868272947224) (lf 1368103) (lf 1368103)) (node (lf 114362699792520) (lf 122609103093808) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040943819) (lf 7674692304856976687146) (lf 16040943819) (lf 16040943819)) (lf 3342675))) (node (node (node (lf 40134926082057) (lf 89620398833688) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943849737030778894) (lf 837761894768394280) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361377491) (lf 9002677715489687502856) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 990895278289027128) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 963883583041880142) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 9298113881832055013440) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555817045) (lf 81370840170516) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 9003002007648207601732) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 864793387331960848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 105013292957716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 8117477209723059650596) (lf 1925315) (lf 1925315)) (lf 3211559)) (node (node (lf 8486322021408760414342) (lf 981868287690899480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140427) (lf 1099000916571226162) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943823) (lf 11945787440) (lf 16040943823) (lf 16040943823)) (lf 3490145)))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 1008901980485435420) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 1004413780731969604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 1062952873400696880) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885804043) (lf 113262784528412) (lf 2885804043) (lf 2885804043)) (node (lf 12550856883) (lf 8265123222106065813544) (lf 12550856883) (lf 12550856883)) (node (lf 134705007206611) (lf 97865662087176) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 16375513144) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659603) (lf 981868287690473488) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 1135023662652096588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890978005) (lf 115458653700116) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105537) (lf 120960238452816) (lf 2105537) (lf 2105537))) (node (node (lf 8191210140627507527822) (lf 119852807847952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 1004423674189283364) (lf 113812943986823) (lf 113812943986823)) (node (lf 15369543845) (lf 11140530214) (lf 15369543845) (lf 15369543845)) (lf 3522875))) (node (node (node (lf 11074084997) (lf 13086457872) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 116553870311452) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750412361) (lf 13557555274) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641320661) (lf 945866977925742640) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 16443220117) (lf 1116988373153185838) (lf 16443220117) (lf 16443220117)) (node (lf 12617996332616565440534) (lf 891787499989942280) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792886373586534460) (lf 115461338054716) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428900450345598996) (lf 783718697226534928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 532543) (lf 9298167939321234718810) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 7674611236765148987428) (lf 1827035) (lf 1827035)) (lf 3260681)) (node (node (lf 319523) (lf 864774695634042904) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 909832139498405930) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 936842186350526506) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342663))) (node (node (node (lf 11208302727) (lf 117660831105040) (lf 11208302727) (lf 11208302727)) (node (lf 7315365937) (lf 1135043453861691420) (lf 7315365937) (lf 7315365937)) (node (lf 50033618231379) (lf 15839518828) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 134148204068912) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 963880284506996808) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 9298023806540972556346) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357895706) (lf 9002758786880050085908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 114362363281476) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 927837185984806928) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 882810539452432392) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942187) (lf 1062939679261130788) (lf 942187) (lf 942187)) (lf 3490077)) (node (node (lf 88859811120685952419553314) (lf 7379517368183718068248) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99739700883462732043010058) (lf 1826864) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 8707709972986590625834) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 79791760605869320014209028) (lf 963859940656201752) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1071961176664260774) (lf 7822284270745919422504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8043744303020015894674) (lf 738665109437841416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440393785) (lf 909834881834975288) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190542357) (lf 981901280086278228) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 954873077803089992) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 882786895388934164) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 114362497499206) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 1135009369000722448) (lf 188431) (lf 188431)) (node (lf 97926681115941660810297348) (lf 12819005460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 115459727441956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178801)) (node (node (lf 31338833174565) (lf 8265123213309972791320) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996997) (lf 122609640030264) (lf 5167996997) (lf 5167996997)) (node (lf 16040714415) (lf 107756703383600) (lf 16040714415) (lf 16040714415)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p25518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda42c0837d0f621c9c40387b30e56203c2058e950b0216fc2e285e30b4e169434186b70d6a1b8441787390fde151c0e98a8908b22a52205c59f086e0f640e98a8884cb00bc0168f9b1d0501e61328f911d3e15a42b2807906ca0d9c1b58e831d163a5c2cb8e9d07e20fbc27184e7084a3a6474a86b7081623c4232c7110da901e603c87c0823f06f40e7407984ca15a42b2807907e1038e10f8e0881a71f64418875680f301e474c8f911d3e1dbc132809919460f0c7c487af0e4a1eec1ba85690aca158c1f78f951d2a0f642028aff096212ec22e84e908da03ec58080d3009201447d240d386ea02647c88e9f04ca328c1e18f890f5e1c943dd8f9507b2105c3d887270e7a15a42b18f5f1d16034c1d6811d00d601f41068d9e81a7026465185690ac6300c6038c051d1612fc1d6842b0fb201a40358739033e367c3ab81a1041a04fc03e40799f223a7c3b782650132328c1e18f890f621c9c39e87af0e4a1f4c3dd83750ad215946008c051f1a13542718f7d1d2e184c23484650012047c07183ef1f2a3a541ec840909ea2bfc291851f14722c2458281a70e0a15247bf87f301a61cdc03c8759027d3e3613285690aca0fc23b7c49b092a123c6808e991d2e03b43b74f898b0215a42b2837f092a123c7c983f08f833a0c2cb8e9d0b3e3e3a132c0ab0f82373a04cc2651f123a742cb8e8301321f046e780ab1f591dbe2b48567090e123c7c640999f123a742c082650b2e3a0c04c87510f6e1cc43b885991ab606f47ce8f968ea30d9401a837c84cb3e8c6ad82651d061cbe2cb8f9884cb3ea47c88e9f0ad215947d5876b0e4a1f4c132803d1a020ffc208849b1d1e3a647be83f084cb3eac3b887310f6e1dbc39787511f46356c01d836504ca3e4474f85810ad615a401280dd1f4e340424d837f020a0ec409b80909f5b0ffc7474fa781ba1dc439887b70ed61c943e983651f223a7c2c080eb01da398c74b8615091e119c1bf84bd1f4d3eae7d18d5b007606f42c08f969f533e8c6ad803b06ca06f47c88e9f0b023ea401e8d011f563e127d4cfa31ab600ec0de82651f223a7c2c0856b0ad200947d48fab8f6e1cc43b88f969f4709942b58569007e00942cc8e9d0b3e3a0c7c88e9f0b02104c01a8fa31f530d947c283811a02123c0768e969f47166474e856b0ad200fc01280dd1d3e15943d787250f0a3e8c1578e630386185414e82ff048209546e74fa78ad2158c1d883b51f4b0eb47454fa39cea166474e825f1c113e863da872f0ea2041a3bac5bf0b56367a132c77504ca39d47d0859f1d0600e415d8d009f431dd40198d5a9f3b16642cb8d5b00763a0a132c7751f3a356c01d8e830b2e099474e4f9d8eea167c01a8e828eeb1dd47ce8d5b0b323e2474e4f9f903a203a7cec05f1b3e06fc2c08203039d1dd60308e8b0092005c7ce8e830eea3e6e2cf8d5a8eeb01240308e8b0ed61c943ba805f1b3e06fc2d4820303c23e6c6e7826d1c113e763b887310f6e1dac39287bb0b520d9c7c88e9f0b0215a42b383b507320dfc25e8487091e120474b4f9b8aca15ac0308e8b0b52017c6cf876b0e4a1dd402481bf04060784135823e9f333a7412d8e089f2f3e5c0e74099876202627cbc2131c113e5620b84251d1616a402883969f273a642718e969f1719e409982e09f13098470447c184aa093c74e85991ab5026604c8f8b1d1d026674d80351f121ebc39287c106ca158c04c801f002a0ed474583ab082e0f842e48e9d0b32356c12c8e089f133e2474f8f918b2a167474e8f8f84ce356a7c4c3650b020e042438567003e00747c2848f1a023a5c2418f8f1f123a2a7c7c01f0ace007424181690902158c00a800f1806301c1d584c70196067c08b814719460f0c74d4f89876e3e246514f8b9f163a2c1da8e9a9f1b3a5c27184829f17158c00f80150756109474a83bf1d353e260b48015001e02446018c07028e05140cf80a31b9e09247044f87828e05140cf4f858b1e00e424d83809f07124c07081069f0319e409984ce9eff069c0c085490ec620c43f74f7d89aa138c74b836b0c2603842344f7b90221d42305c5f30c153de60c3818505061bd41714f778baa15fc00f82409eeb17d41414f738d4a13ba04bc25904c2321204ac097001a02527b8c53d0aa9183e1b88f708c131824373860e9ee3177405583ee9a0b33f415e8d0481d31abc18c40e781d2039c0cf4f6f899219ea7b6c785104a20527b0cf610ee93dae2ff843085030d341404f698a8617fc21a4f67824e05227b2c54308613d8e41287c09eb31c943dd4005800a000c7ac4f61904a20127aac36d1ea91ef63de87c28f3304a40cf47358e6a1e623eac72f0fa93d7e2d483969ebb17047adc727100d3d66180861505391e2639787888f7b1c9c3de47778eee209c3c34f57904e1dda7aac59b095e0e4213ec34d04f93d4e41287749ea31fd43a4c8130e9104b6096813100490496097812b0049048e092812300490d7e1a3835e9e9f030414680da9e9b01ac0fb4f4b8f3620c44144f49867e0d527a3c25904ce371a7a2c1c704f208ea7a1cd8304c2353a6efc2610492377a748cf431d0a0ffc7484f438802104473f4e939e863a4c2098e7e9e87100c1ff8e86997b0ed41e18cbc888f11142238439134d3d060318067033d31b60148031006631b2799c41308223cca79fc1b306a5) (q (ReplayFast.packedGroup 6 0x1d940c047338ec606020b0c75d02c1002e399800a8e5b1cb400547298e52002a391c7230015401e02284ab07210c1e1a0830686170d04185430d86820c32270c53709c1137629b84dc898314e426044c38a72130a211c53b0845108629d842087bf0da41ef43e386d20f8a234c36b08d1401629a85489fdb0db47f64f738a7e3dca7efc1b31fbd3f6e1118fda9fa70d247e94fd186da3f422aac53d0aa93f1e1118fc686c306e41b04acd8a7a2b327dcc1c71f713f161b68fc49f1315047c44fc983923f227d8c3491f613f0e1b98fc28d2b1c3434a480f8c56203a7c2c3651f091a461a0869089d30db4274472b8a7e1caa7bac34d1ee903a61a480e884ff0d3413f4285869a0a1221ac543086908ee0e4823a847f072411f423d839208f21c7c36d071d0e361b6838c89d714fc275438b86da0e2a1c8c36d07210e261b6838887e70dc41f943ed86e20fb21f5c37107d510be2a1842e885b150c21644338a8610ca16fc34b05bd0b8e1a582e285cb0d2c172447d86e611f218fc349063d0c661a48318862f0d2418b41f7838e07da0f9c1c703e507e60e381f8848307241204f4581463d12242c373090911fe1b9847e83e3071c0f843ad86de0eb2269c54109a513462a084d0899f150426742dd86960b72170c34b05c10ab60e582ac8487072412143af86de0eba1d5c36f07550e9e1b783a687530dbc1d443ef86e20fba1f8c37107e1120e1b984828997150426544cd8a8213321adc34706b50d661a383588aa314f42a844f38a7e13ca277c53f09dd13b629f84ec89e314fc278454f8a7a153a2a9c53d0aa53f9e1b78fe69f6f0dcc7db4fa583923e927c0c5411f013e2e1a58f8a9eab01147aa50038bea1832800c06303e93ffe09f8ffd8fe61d6641187589ff703b40738f890f813fe601c837e8fbf1fe43ef479190461e427fbc5f50c0d3fd631b8ff386fe3fc63db881a99bf037c5394cd999b2337a7f7c75310353fb62cb83909fd717942f3857e9ee705a47b94fe980be01ac1ea4fe780d616dc1d74fe5819a0324012437f86ca0dfa7f1c0130ad207527f0c571003607d27efc5350e1a15227eec5250aa133d667a81711c35369e243848119b7336c249848f1a1d336e68f849b1dcd12061b9848099b3336466d849b1b4d3366249848f19b13f6e0e2803f1f723f662b181d49dd30694192815b02ed1f6e2498ee882f31c2429c8fd508be1f8c3f28831105a1fbc3ed854902f213027ebc7090a1e27740d387fb02ee1d863d687609f9706cc7e54fd582be1a7c22f84dc9fa71a9c18c454d8a6a15327e8c041071d3f3e2f885ef0afd3cb61a5812705b93bde3f98821904620824eec535034e143c2a449cd93ba3bdc4e782eb13993bde17b82f114d1277617c82ef05ea2772772c05f1d8300f40474e8f8b3e3a3a756c29b0f0a1eba6d7cd2d1dee12447964a7386ca00e40828ee506fd1206315848093af29cc4eb4add86e60db425b4a2b95ba28d41918a2a9b57150433a83a109a1337e66f8daf092236aa685cd0b1d8212447564fcd836e0532240c0f70901151e38885471f6a15fa7e5c5350e1a15243928f489f930dc42ee857e86370d2418d4fc7807e017c0474acd836e1542539cacd05e60ba45394acd950a0bb45664fc5808e0e424ebc9e313ae0b9c4f64fc381da120a7e0c0130036023a7dfcfb51f713ef600b808e9f7735fc2448d689f73017c0fb4fb78a7e150423e4fb58b6a16c437f429b83860a6a56ec327065a2b727d9c37301da12027d8c6a70635151e38885469f5f0dcc2404fad8b3207527d5c5a900a2170403e87ed90161d063f6874086bb0d1c0da833b06b93ea60608274863b0d2418e4fa786921a9c18e4fa58bba02ac1204283869a0a0a6efc25d1bbd3e8e2c385c09f3b09fc2fec5fd0bf215fa1bdc36506f5155622c871d0aa93e6e4c980b514713e667cc8eef077a3b427ccc3c3076e3c127cbc9c9016a248a1b0c72106c13e561e1858706fd3e4e0e282e103f13e46206840907f23b627c6c6ed0dc61a4a7c4c129099d3bd620083ff1de93dae01a8f6a9efb060c0c6814a9ed716341c047b78fda1eda3a9c7ed0ea53d3617c86369e1b0d9420881731f0a0ff4772c7b90eab1e843aa4e8f808e075239ec5b70e79301639081b906bd0d56382833f03660cbc1aa4c018e0e0d4a584c365080e16341be4b0186de150c2a083ae82a71c840a94785904a1e120a9c53d037215520a7c14f030a054a478c1130975203e07b848485af0d0c16b480781321ec234ac33f0d291fde017837c8f830dbc03280d1075d1eee3d1877990621de23b7c12902a11a8e35186a10afd07560e281d483eb071c0fa473d838e3d3239cc3470e360d8239bc7371dca100c76a473787fe104c7864731868e0d82397c54301a23daa218c36f050610c403583ae8e571aa423984ee8e4f14d40d986950a961c963d486b58ff21fda34ac1b306ad1a4634f815f0615169e1a486af0a8f17bc37f44e9808a0e321fec49b01be041a0e7c589039d099603d80e38eda0266413873c80f33a6c0718d5b0e5e026465180e31ab608640de82650b02073c04c8ca31d060f0c13280791d1e0da42c087710e621edc1ff837c81c7026465180e307f912fe35386fe88171a54372869087fb166474e8c0518023e4474f80991946167c74183c304ca01e474783fd0b92) (ReplayFast.packedGroup 6 0x44060e481c704fd43fe38f8f9ca1fb117c1ee84ff1e2143ee38b8606a0d718a483546bd8d3a1af287cc6e50dea181a87bc663023a130a87ac1b506b143ce01682150b2243c603e80e381c6047a877c16b0d6213ba325c70f0c961a3a854c7052151405e80b83568617056c34e830a8e4306e439050ed8362112c2a650eb8cce048416c50e9866608c482c4d5d823a198c2604c95842a3542108cc9521d235741088e0ca1d3087c10c8d48992b3254652821318fd439e34e8ffaa1cb300480250e38a9a43643ca87faa1c3049401282a105c1437e152831aa1bb14242818b38a1b71c7c39840f585e203d286cc2f10236199416c4f3384ce09846a84d5f84b2357a416c82d1e663b5a86bcfa5039213cc0538165048215dc0124f439e86099c12c8e54a1ab085c72950d38266134a4e5c4fb1395434634d8ffaa19f06b40a04b2f8cc61a2207ac11b165d03c607a80f1033d433634e90289e2f3c5c1ff8ef0a197144428984f914b143267998eeca18f0f3484550c5a066049c158814ca08f1444289850b149d2cbe38481ad208d0d861a5836093532cbc4da843b13512cbe224843d165d421e06785f3210d430e371860c965b01cc83b49ad965a110c4d650c18bfe034421950bf9a96093c6dd50a38242428a85ec3c9045940562ea823e932b06cc80a4445887611242228994a177042c08880249ea306c47a880daa17311b42674fab8a6a04747d5854ca16f013c0f150a58bfe429285ac073028142ce34d86bca16342c452d851d164d42c628a8511148d42be01e80908f9b1f343fa50ad8a1a06b485450ab82661342854d0051fea1aea7fdc7051ff5429e7f2828289db0dcc1b884eca14b034414150a38cce0b5a827c72f1f4a40323aec75d02811f2e82787ca8e431c842a950a189e2063c7b2509f8e621b9437390988ebb1d643ae509d82523d7a84dc15d09b942560f2827f04fa1bd484a509983ca425e1419095832a0b8a849c46d1f014036068900ca1233d6c3d8508f80de41ea836c34920d93ea67d4808ea11b3fd4802508b80820e2a844c7590f4e0d5a0a1c1a701fe050c4ee50138366404a843c39f0865421680b8694a107410c1bf50818e3a3dc283fc1871ee141f62f7823e8c4b189433d472d8f121cb282bc15b20ad41ee0eb822aa0f304a426850578656415a83bc11b02811f263f287c8a0eb15340a1cffd028541ce1c98420a0e30ffc717506f8ce21bfa20fc3dd0bda107a836c6ab063641ae31286fea0d33d6c3b650678f521ad42a65065a0ca10442008e24a0cb38ac1ff8e42a0c71abc18e50618dda133a82fc3310e0e3d2282ec5150e0a0f8282dc6ef063941660ad90578d3a0c3282ac5d504791e662a08798a0a71c7c30650519e921af440c87a4a09f1f74261504d80e6036a80dc0bf02fa406a825c46d1f1141260d88073208f15347fe8140a08b09f414185f90481410e3b987b89ea33d442a650418d3e0f7426f475b86a61d6c0a0503f824a0b8a81ec0c7084140ee35884f2a07313cc278846d0a6140de33390358242130a819c12705c10aae355816305560c7a818c187032a052a817c12705c540b602f81f4a05708fc18f50298e0a14442f08ffb9ff60f82813c597071140962db83aca0471b3c25d502182d61ac4278501f873610cc80ec6f509a1406e186822f050140660d383e0a02f1d2c3d450158e1a3d22809c70d1e921c941f05011824e05323adc75b0f51403e2fa8280a01b17fc140500b8bda09d2804c19502a13fee35e8ff590321fc27eecf5101b53f561a383609f7f1ff43f74fab8e661fba7d4c05b00ba067a7cec1b50e613e560c088009eff17cc2194f79802a023a7bbc58f1fe93dae33c8f5f873613427a7c0c301b53cfe2f9860c9e1b397412a8dc49deb17d413f4c018f3e1fea4ebc34d1ff5151e0e3854688630d3421849cd8a6a3dfa0bcc66302f120e61a68f9c906f0ef47d54835838e3efa2a4c7090a9120ce0e48f768e4f0cfc39348318a7a3f72417c5371fa920b62018ef49057104c7b54827805e3e52412c3451f51208e4e689d6903b0cfc60047f786ca1fda409c0391e191fe60c48f788fd30d9c7af41cf837a073a1fec03907f90a660e1829886af0cfc1ab4273868a09ca2a5c1af1e9d0f8629a854a87330d9c1cc42d986860b620f1c1bf03c5077e0df81de83c306fc0f04275868a09d2138c34504e10da61b483e086130d041844277868a09da14ec1c305391eb619f8f3e86a70cfc1a9437d86ca0df21bcc36506f10e061b2838088cf0dac233439786ce0e5a235c36b08d5137e29b84de883f14ec20f47638f5a1d8a3d5c7ad0f551e7e3d6879e8f2b1eb43ca477d8f5a1df20c0c7f903011d7e3fc875e8f9f1fe43e747a18ff21fa23a5c7f90e951d6e3fc875a80171e8400547838f421e0a3b9c7a10ee51d163d087448e871e843a1478d8f421e323e6c8130f991f7641187dc903320b441547e5905a1f923cec82d0f391ff641887fc8e6720c439947e390621f8a3ecc8310fb11f1e41887c68f3720c43cd478f90621e3a408c81110311e5e408879682c320740b047d1904e1f423b3c8250ecd1c8e41287228fa720943e946e190721b82401c8330dc1200641b86e08fff20d437047fd905e1b822b0c8010ac11da63ff85608ecf1ff42b04765900615820c0c76703011d8e3b481808ebb))) (q (ReplayFast.packedGroup 6 0xd347ec81f28ab30ed41e18b6287331d0c4068243073200bc01c85cb16962d641608bbf1f4608745a84399a24a15641cc81fb0f7e0e640fd8743101a315c1269125177a2f5415e87d7848e303a3dfc7430f720dfc1a486eb0df20d1c34687bf0fae30ec342849b16fa0aec5158c0e8faf1d0c4068c568f7f20343df455986960d342ac47bf97fa16a43df45598ac6074c0f9439f8ada17a21ccc34b069a07c400681d4849b0d241a5834d047a0e7c11d4049809230a42c68c69049a3fbc5e4424d809230a42c78c6b224a30e41218b6b076e00bc2ac8c0916d6065c1a4818906960d1c15b82bd05822fcc60c8b8302920c0409d80df13ca276c14e82e70f161d045f540498b06161c2c28c2b185e2f4c7f78bb9057a0122121c223220901261238c0a806f026c01b80490b12161c5c640499852164c5d0403798b62ea404d8b99082e1bac37c80370cfa1a342ca864d187e090c61f912506960d3401d811f0eda3d6c126806f0092168c11681f2849b172c2de40498076047c5b3876d16c63d6c1e18fa2806f2ea45cc8037186e0d9401d8c3f023e1dc43b687b71eb60934413848709360f0c892834b069a0e642d185a903f22ff45be800d0092005c8798137022d0e661e1862f223a3e8a126cb99007630fc08f876d1eb644942e585bd0b7e1a141da8bfc8487449460e85a916da090a01bcba9013600dc61191250fad00de5d48b99082e0d2c1a68037090e093401d837f0f721dcc08f81fb043207cc88285630ada2dbc32c85e8849b026c5d48c2f0b2a196412681fb043244145af424d9752449404d8c1d0b520e64121c34b069a047c0168b5f0bd2017c12140379752026c5cc8417187e30c44068773023e00ec01b8c2f16f63fbc15f8bb9049a302a61fc1fb042e08648828b58986330c461bc09b184530c65d48b99082e449401d811f0ee21edc1bf8c5718763fbc5de8c3116fa0afc1268c0e986316542488497186230dc30f8c3e98af16a42df4c4d81d60ab2624c2e715b131162ca8c3f8d9a1972619c8110c6d2fbe24d8cde96cf00ec5b3811e97d7014403e4bbf96de1a145ac4b91806e04ec10a90f096ff035403d4b738c3e03b42538fae932f0864016899696db41a42de4b678eda3d6c8844b4da106047a585c051027601f21c1c3830f61265e1cc81ce8fd316a41cc47d7876a30ca3dfcbfd076a16fa2e5d12506960d342d185a903f2017c5b144178dfa1bac30342438ada07e2058c349069a1774055824281372ea4892809b0b02167c2cd8597069a0d2c2b181f303f607e402f83490aca00541218567002e0ab4058804918b630cc1a4834d04862f145cc83bd005a31840e085a906ce1efc0e7876b1eb21d9c3f485cd0b96105c1f78c448f7f18545f740b196da2d341288b4e8137026c05846f38b9a0da2058c6fd0dd62d9c020838d079a183204dc09b0dd60d2c37c834700de02c43798b7f0d26300c09d89e913c20bac4fd46f380de02c47aa86eb0df21a2c1a5834718064474222c9fb0323064456b419b80220e420c8c2e905e22bba058c1970312052c02284450721026e5d486eb06961be41a3809b0336111405886931046300a058cba903361bcc5b3809b01620e340cd81910f7e2dfc02881fb0762316c63085a9132e161440685be8f7f01441d88487094612a48908b7f18b6315c62680e1132e1efc3eb87e9082e446c61f84d708d218645f782b70459265e01581fb0e8601f409d8c028de72ea48928c328323026c058838d0762121c8928f55200e129461981890dd615440c886f309de1be434581fb18b6318462b8c4d0b52184c88e85850b82202440886350a22141459e4915805a073a222c1970312044c0a5419b8336026c058838d079a31221cec91505d62462058d12506960d34006800f0022009c0228041008e07c40fc81fb0ada15bc2d18c3306920d3412180b108890e663b683839eb616fa058cb6706ce0d241a582ad069a090c02880b107e20e7404e8b9907060ef462d4383837a01441b3834906960ab41c18f590e460e6407080df097a12145f540b1890e44845f78b99037a037c05881cf023e164463540b18ed61dc439187530162041a04dd12506920d2c1a68fc507220e24006800f0022009c022804103e207e40fd856d0ade168c1218c33013611165b9824f16e9026e5e2836701362d9c1d88b9900a20d241a582ad037a0e0c7ac87230732038406f84bd1f5e2faa1c1c73b017201ea0cdd12506921bf40cd834b069a10dc21983831f8a0e44006800f03f215b412183ef07f20e765df824f17210e0e21b819b0dfa449421986eb03120e741c18f7107ef11142238b0b087a265a1cec437071a0e741fb911b223e44863798191094612a427743f7871a448462b83f7187d44961a5834d224716dc03581f8a24312a488fc4370dd606247b8839d0df21a2c4d4911d980631843428c5aa2370d2c1a6911987d60fb41cfc56d002a07e21cec6fd03360d2c1a68433073a0e7c0fc5117884a183a88ac0610759444e1a5834d068e2a9417889d8a223187c32e510f81ee18ac156510d80820e323bec77d0dc1442e144829312d13fbe1a4834d20a93d3630a80df1fde0a6c3c587850ea620547a681049fdf0bb417781051fde18da884c3b50b523e8a883c041072144161a5834d00be07c2840c4572101440e1a0869d0ff9) (q (ReplayFast.packedGroup 6 0x129c5c04611948e13f459344a7894e31643088c41140a2ef437486f70d16100429f8c4f09ae2c8a502c4a718ba1f563ea8c629057110c0618f508c23309437b84a70dd21a2c62c8c5d18c618443eac685180d1f16625853d0a86116a31dc5410a862eac7f38c348c23318c01a85870a7a14fc24a8a050f6a204430884b116662cdc27d863a8c2312542c385410a7e03b424286110c6d1d960228fec894f129c5c08f5518b21d9437887c50faa206a2e4c53d0a7e140c2e4481b9706313a3eac48910351f162008b830de214f429f8c2109ae206c590850f14851d965c18c3d1886307c20884890a7a14fc58c8b1b09fa28fa2e4c50f1641129e5c08c5918ba121c25784a70b921d9462085cd0faa308426b87c48fab17342008587006a0e043d78f6306d20b045ca824517b11d965dd8bc117862f1c2c3803509ae2efc3d787d30eca0ae45d845c9894e12bc2438b8f17aa20ac6108c1f184e135c2e487c586d21f143ea876505722fa2415c82b04ce0b045cf482b86ca20ac3d78f63188217241b4826705822e525eacc5d188e31946298c2d07fe135c2c3803507021ebc3e9876505722fd25c7c4a7095e121c62e8bd505822e3c5cf8b951726161c01a8a0509ae1ebc3e9876505722e225eacc5d090e12bc25380330b12098c5ea8c0d182e304c60884d7140a1ebc3e9876505722f925eac5950d9e2d623a6cfa106f5041e3a68106955b01642d683968fcf11fc7db80170ade2c02005c6150eaa163c1b283fd01be18e431b81a302ba2ab414e829b0a121374195811b0fce1fac3c8879f0ec64364005905897a714f429f8528979b128c5c140e381c62faa1cfc563073d2f2e366853d0a7e12b42934bc98b2e401a5dfc3ff07012ef62528b7e977315d424249db93b61ee21f9c53f0a8602ac2ee83f2975b1b442954ba98a7e150c1f683eb001e15941c84ba18a8214fc40749f789fa27da502c4110701280617082e3054627fe0f6857e89ab135450289ff0a2a2802502c4fd0a1228125c6c3c3077a309461a83a9074e00342b1838c901320444044b7f8a8214fc5bf4b838c3e3eda5bfc0ed08fd203e1b9880e96fb14fc2a18b7b8ba60faa5bcc06107512dde38286be96eb293c27d8a4a96df1ac40b5831c96db1c1c34d9050955b185c34e829c9397071c0e28226938b01ac812481588aa10ca3b8c5350a1a18cc2a48ef70d11157e19c8fb089ab27144e589c6897f1c5c34943878e2212fa1c2caad049e0e14131855f0082003c6488241061e32a21c2c771070e164426a855f0c260e14020800f04ce093c40a4b6b85fe090240ac487193e324412082ff053a1e1440a86390d6617a46674771808a01040708c728abf2ab41338041049e096464e80410baa322a1b4c09d08020da2234c55f08d1135626a877096c71c5c3458b5f8dea181240dc45d09ea206a3b8c041008a31ca26ac771070e13545564b5b8d4a13aa40dc4eb09ae100458c475389ae2c6226ac4930c2603841c28041004e164426a8b5b1f061d343a987d3103611a431c824f0d6617a42ea85d31926135c6474b5b89aa01040b98cca96b317542f444d58b22124c070802709aa3e0c05d8b51816a267226ac6130e9a1d4c3e9881b08d218e426a8b5096ab174c1f7477180821dc4556c041008e320225ec5dd07e10e1e0208cd0870b010402380450b36165c1c28387097a2ab42498d85155a099c2498f3a922b086448a44bd93ca12f4556cd2904ce334a25ec027001a2ab425e877119012d46359852e8ee3099c66744bd8ac616043b8861301c22d5440a881b0fa61d4c2338f83020a12f45a8813b075a0ef46ac4b558b02184c31b868500f12d4605d8afe8ee3184c0708219023e1dac3b887d30ea6099c2338f83097a02ec1d68aff077a3c1a5a7c5ab216d2d2e2d483bd0b812ab679d82671b0927967998f3693b71d5408247d78cae1b5a3dfc0a901560c723dec67921a51e361d383af00c20f623b4d05f0e661e8a3a0c6cf0e811d96072861908d11d062ca809f8ba617a2029c29d0f1a1d92005c1bf013e014c00546eb8f0a0a6a2e5d10b15751566279852c87c71b4c2f443998d0a18da1b4c4d707c509363de83688487047c821837c81372b1c1788ae4806f00bc1bf880700f5001604d8ba9000a00da024c221005e1ee43d887431eb601f41788fa2800b316c0248243224a09343df81fb073230745af8559100a202c3c28741077a2ee45e98bf90dd600ac5bd82c1185e0ad415d8be7000a302a2acd125183a090c5af83bd0b5207ec02485be87331efc0fd8243224a15641cc85cb005e276c89282430ab20e643df85cb005e07ec12687690dd62ef43eb80d500fd1f5e09d8b7d05761f5a375c6eb0df201445f5807b0276279434682c116ea0af41238b7893cb04dc1a6834705260a2c8898aba8ed300bc1b283490dd61be41a68bd5175a16a45f581c102762ddc160868d17c21a1415a82bb1f462f2c5e78f5b0c2a0c043b482331559276e5fe8bcd00a22dfa3dfc34b069a07c400687be8b9709341218b4f0b962d4415e89e48b97090c1a5834d16de2efc2e5800d03a207c22e5c9db049a090c5a785cb224a15643df81fb1f462d4440587b706fe126c5a582bb13cb091c5ad49db849a090c5a785cb224a1564013803916961efc0fd8fa3100a1e1415a82bb16aa00145ad47bf8696) (ReplayFast.packedGroup 6 0x3c0614f8f8a9def256c143894685cb04cc1724a658bea299414882871dc7257405d892894cb2994769c9490176249a532c28b01722992767c43b219935f62a28449151d2dde8468b769a8f09246a34d3f84b2092469f4d3784b2092469b47cb8f9610825e6cbcd1af93a8e06981409bc714541988c389bc32f341228de3076a37826b3c1e5044d2f365e68d66898704742614e87853e157a6c3c11b0f9935ce27884eb02ca3eba261c3950cc6130a6b7c1ad21c50b6616c875699033e646404d6d887e30ea6b2c2c9054a0cf26acc0e702691afe28b86be8cb7196c2d04cdf82d6058c2414cd182660b8a665c03b023d330e0d48c0885b31e3c16c4cbf9e6e104c77747d78dde1b9c3eb4cbd82f605da65dcfe70f8209f265bc3ab019a09f2657c9ef15c60bdc5834cad861e0b22653c70b0eb5327e0e9822c993b3a8c65383c31d0d2fae6bd8beb1b013256020809098cb09846324c9384c235ca648c16b063d201e03581f480ff201c03f4c8f9b06092c6a04c8b8b5607847b085be986f1bbc3738c36990b19943b84c81999a32f46594c47831e311c13e4c738dce1bd43494c6d8cca046c7ca4c6b9b02081c6984c698e1206b42a64c67887630fa632cd871ae60ed46b64c61884e316e03583aa98ab06dc7b84c539b0e310c6424c29801e30a2628c6e70dea1944346475b83561d6a623c311014e4112621c3bd1ae530fe0d587ec987b0e542614c3b83661fb261ccfdf0e4a1eb23f6c70d20ce1eb203dc7ed00f530de29286d498631a1479d4c2f8dce1bd43454c2d83ca0b8a615c02f00f6201c3fb4c29802a0242613cefd07fe3c725dfc02f0786013c0f08bbf00f5308e03083aa983f0e0c1be4c1d84ba09846b24c19950e0ccc5064c1781be1dca609c0a7047d30460e187ae88631f042184c0f835a41d2606c6ef2185302e0d68faa97cb19c45f243998b0a0e62136c20704d918d62c586348ee31c0c3b84c0989f643425b3c58716cd2ffe38290ac965b06a45964bfd8896412241ad10510691d9e2c38766870f0d241c34bf989fa437220fc0c7083d2f4e0af90408a9314d42a4412f825e2f4a2e4c5190b912d3e1068b4e902b17cc40a430b86560c2a5fac1a720b9209e0db876e86cb0d9441347ad8e1a1eb25f9c0fb094d2fb622a908686bb1c541ae4beb877235c25cfc587173d2fa6108820f043a320a547ca8f08862a525f3c4e307e12f962be857b025a00941d184d097c719e485547cd8cca0b5a1f0c3e10f9a10825f0c6f50dde18b47e74bd980d20ea25eac5af0755111e2238bd5134211045884bd5889610fc4cd4bd383d60b8a5e8c21b178f088464a4423818e17b421148819102035c06c8c989103392406a8cc087772f444408bc7077a0eea440cbd1110232bc1dc8cb697a32f4c5e38bd107752f4e4408cac97a32f1c1e28ece87770eec7714bc787822f1a5e6c3b5077e35ba5e3c3c3076e3c021ddc3c507763b4a440c88119860ed465d4881877e0ecc65f487f90fe22042bf4bbb834a06bc0d5890e975317c40fc4b838bee15fa393c70d0e4d2dd6310865c96d71b9c37786d496171c3c3454a538e363e72528c6a7053e0ce418d818d05b9206e329840a8ee7185414d4767876a3fe20e7c53f039e2f3462784a7140a31640b985bb171631022ddc4d70802290a23fc53d0a8214fc5208a5109f2294a0e7c4a7184a161c31d8bbb01fa00e41bf87b90ee611fc2dd8ba1056e1d9c0708b95039e085c5ff476781fa161c53945bb8c7611fc61280fd1776161c53980dd0b76038406f8bec8b77150429f861f090911fe61280fd0c762eec2c3803906fe1ec47ad86b70b7616fc17c8c0688d32dd452643698446024a0dec4d708d20da207ec0fd037a309424d8c62837b06f4243881a837b03f42488c2481fb03f424385671f6e166c5e98b6a83370b841af882281fb1bec07e84871fa20f3437480411fda181207ec4870c76150429f8767161603f40cd847e81fb03f45b28493140a2dc207ec0fb18da121c5d48b9d00a20ef41b38589043203f45f580990eda2f1a07ec2190b1206f407e811f0ed61c8c04e8c4096d72dac633849318a12dae24c848d18a92c2e2438b0b1706316424c8c62961731642468c4e8fcf00ac5854767890e3f122e3c5410a7e1f9a0e1c78503861d9c14e85c716d52f2e14081f8978f086408f4bc380720dfc3d7878501be0a6c86c8a72978302643a74bbf9ea61cea5dec5750ace17a25a6c03b16991d4e2a0854316f10fee24483fb0ea518de2c482130b7d16f631b88090b792eee1da8c2484db16ac13682d103bd2ede3088b22968313e45a04bb18df61ba43064baf893e2e0a35bc5ab0b5218ea31ac6b70c692eb6848837c894f129c5c5cb7d1065129e253825917bd20ce37d86e90c0d12b62cf8fc4894f2eb462f84ad0c5e129c5c08b330a7a14fc4198b8704ba2e2c369852c90671bc40c986f700860aec2cc81d5056a0c6c3168833176209741298bae97632f441248bb690671bec0ce85d5047a20cc0f48282955b106455644ad9702129c37d86e90c0e2f2c5f1825d176212b41608b8a97632e8c15d8c1a975b1bec37485df0c0d2eae359852a973f0f0c3fb41e18b56013c10681e096ff161c5bf44ad8a7a14fc2568bac80930f0c0244b8f8baa09025bfc37d077e312a599c4a116fd28162548bd2894f)))) (q (q (ReplayFast.packedGroup 6 0x25b44bd86651b0e031c3fe86890c2e18c4029488789fa05744e642298dce2abc2fa81530dce1bd411482f10e6206145048a171112221c6f04a098dce1cc40c28153141202d44aa4a098dea2e0c3338fcf016a2112114c5f51f8a08a450f85f31252285c5048fd1143908a67e281530bd6068c2f98d6f1f7e259c5628ac1154e2aac381869d0a76030c1a182289f7f068c29a8709016a25ac4aa89570a2a1a741a186651f7e40127e8c44315713f160a986e70dea35bc2ec873106b6061417082af1a6d3e3e0d88c84941324a41488a0882f71c240bd45d98bb208f20bdc25d02f5357e19680ff0a0604fa61fcfd512411cae27a872a927f3e3c6af48c3855e08b20bdc93f02f603fc7eb487390e60bc4461478d8f1a0f3a40ec5f10be61bd440e8129187e13447e7801907553ede0468c529f43031c21f81dc9f071b342f44f5182120522783c4770c593bfe0d884430a99357622c8608993f18042a747e58672055a3e6c53b17a61a7c3f2413f834604fc1a941578bde1bbc1538c9e827f1e9c3d487590ebe04fa029c66502360d1438181a30f1e1ccc3fe90d90f9a055c02944e187ba057c34f869109c2117414b8be081a7034c6ae4ee38a461caa609c31918260c6a64fcc9f063237a60b3823e95731c2455c4de18cce3f3a6b7c6e7066a327c65ec18306bd327e2f786ef06360c740e582a7047e007c7e74c938a3e15425c1c1c703960b7a09fccbd027d1f963f288028bf717ec5c14c8f854e0c6a636c7030c661a22635ceb707fe3aaa632c16b0679209e83c8c23104d31860908c3c98b73a742098e8289832084260862f165d31460f28c5098a7044c0a74c5185460b7a265c6e70dea1904346446f88de04c626784cb02620eaa61fc37306de132a5f4c1cb06e618ac2bf4abb830a40723fcd09f03ca1fe255ccd6f211e03d2557c33b06b5199e15182e08983199c09086ef0dea1f743c884c094cf0a8c8194a6185520c6a49fc1ad01fe3ffc4ee44dd8d3e057c26e49358882030c0ee41fd98d6084c0fe44c18982428c22e82970c5907f60fe8db0903b11bc7c443e187260f823f8cbe904360842184c30905260a247d58a650cff06dc2aa43098d7206dc2aa824b955e0a2c4c0415386120a4c49a85f51e3a074c2fa893504963eac3738153036e3dc43008f42861317d449a824b0d72054c184881d0cfd1ae67d5828b157119fe5308f0712890c260db86e70c023dc2125c30905120a4c12585f50dce1bd434989688613092c49a85f50dce1bd4184828b0d26263a184c6e70dea1a4c55d424b8a8a17cc2fa824b06120a4c1448fc4861317cc49a824b0bea0c241458fb686132acc22189588497092c2fa893505223c1a125cc3f03660a2414987090a8a14d449a81530be617d42b185eb0dea24fc0e98c9f044e023404081f92066153414b829f0fde1fc44ab8819064630ec1258a6712d5092e3cd869d22060c2433f824b0d7130fe384893502a617cc2fa85630bd61bd449f8c3f051626140e98c9f018e089c04081d703f240cc14f8977046209dc3bd86b50a9a069c4974c3f8b4225625e6c6b513ba24ba533c5e71f052996557829312b524d60a986e71f390a1e49a8291050e25a249aca670516254240ec1d31e851fb6051823e8f933c8476f83b51dfd107e5e987c9083d077609081dc8f970cbc17b881c8ee31654345469985ee30fa0eec3950cce1f2a029c69903ba014a1ddc6851e41096e28881ad16ed08a60ad8c6c82a708a42fa893502a60a24628896882a708a449a815318a2263a114c93514ca1dc42fa83bb04b60a244b585e70c121fb422c822912b5096e1dd893514ca1dc40a989910bce18243f68459130208a60e9877114ca182422c85f30ac62f3412d8229012e308c8638c64845318242b1806f045231844f283bd19250eee2fa893507760a2477143bb94ca054c3b889350bea25e46478983130217841dd81d3179b29942fa856518a6025c614823f17fd0eee5328153126a260c2f98985130210e42fa85650ac616642cb86010776308c6148bcd047e09146f08de887770eec62d822898a701bc30485630452318412c8c52991f1c0c2fa86e708b218242ef8c3703560a2417b832f12ba0d4c3d288190d7e2584494854f0a3a147c85989648d7f1c0c31986be986f260c05d892e97ff096464747ed8caa30da3b8c1530bea24d47d585f502a624d44bc85f3035a1dc4144895d1f4231444b482f70fda0c84197896b0bce1f5a3b8c153126a29942f98fb703a63d0c0a985f3130a17d44ac80c70bd625e40d68a6518a2263c7a887ef0f8e10841c981d30b2e18041e7898104b22f3236ec1ad0ee218cc36e8bfe9f8b3e844ae4fb7930a10ec4c14fab931a3e66144896692f3244c1448918926b054c2fa82930516168605c8ab082a73e642d084370c12179c63981530be617d43738fab12f202ec49a49799342246c4ae89a5035a1c24499835b0a2a0cd480289790fde1e6c8744fab9352268a7d0c95f0876259a49ac939087624d22d0cfd514ca17d42b285630dce1bd40e98227045a0d6c398805f066a06140fc823d05c20acc2d08d3e9f3317d47cac28b1ec116862f9860108b60f342d04f8388b618227b0c0b9016a286a7a8c7090a993cce0dc85549e3b298449f8f07851e0a1c4ac493f94c224fc144894494c30a44149828b14c1) (q (ReplayFast.packedGroup 6 0xfee7288e291c820fec727498992f628aa4bfc3b9077e388a4bed0670d2925ee7048e530d0a395a4bcc0eb022d25d60d9870d0a9a1c944ca4971970628024b6cb830266334433389fe92d73f4c6f48fb092d33b243428ec492cf0dbc1b683d492cb172c4b1c1ab034a271a4b0c0f7096d257e51282e9139125665fa8c0120ad221685c852c88eb059423a47e58fca22124abc3ff1d192556046822a90e321c41154935831a06540568122925b18cc28690a89257110c4f9491780b2078a46ac865117e0a3446a491388b2153a487c6ef0dce149438148d78a3a2682466ce9507770eec79148b383661532438c08d08b5218e1168227010207e2428c39b17c5213607b848290930fdc223899280cf049c0334631853e18c418d439d90920e7417b82f112dd21264c7892305d225ca413c0ed096118b6151862c903f26fc17589bc903b21cc175887090073a2c74d83b51d051f9646b82e911991e7632282a305891e563ca879c8fc31c2c1a947cb89fa2baa3ced0b116851e568588b2b21622d02395c0ed022d1c0e32c86d88dfb3acc1ff8ea88d7f16bc1d7447589e613c423a853080cf019c5d445cb8366069c0d689be898304bc87044779d8a3aa41e18ca888e7330476f83c31e4101b62d783a68033006400a800d03d60494036443f93d6068c51943e18a3a142459043658caa2daa16bc5d707dd04866be82d71295014e2fa812100a61b9c7ce8f1c861309246f842d788762522032c065075508a6114828b1ded09de248836483bb048c7a8802482af0abc18f41218dce014c7ce81530dea17d42f885ef02ae0c2c0908b8304ee0a240ee427782a617bc2f886f5170617d413b81dd8f3a077213bc6f5170617bc2f881530516214c0eeca670afd04861f085f50dce3e742a283090bde17c42f985eb03ba0cfc14982890d7e1c2c4aa879d12be210c4b186650afe14ec0908c6109821f843ec87ff0f2a207c16b8b2f052e18bc5f0827712d61a6c636896508e6258213bc5f50be6257c1f08963072a06dc2aa85f1074e1b9c418896112ba0e241bb8e7c83bb17d42a283090be617ac0ee8959154a2acc49a8ab683bb17d42a283090be617ac145898512de2624063827703b90f860db85550be217cc37a882684ef10e44c141578bea1b9c0298f9d02a61bf437786fb0dea055c1858277205e10fc3ce83e0887f1bd437e86ef0df60a2c144885307c3299c2a342778bde17c42fa85f30dce3e740a982770e061e741f082930d7e25544af88430afe1f944ab83230f5a1e9c3c88d6d14ca0234116822b03a2075c0fc90eb002a005c5f2896287c31b9c7ce85f504ee25642fa8f6084ef17bc2f885f50be61b9c7ce81530bd60a2c1448fab10a22614429896f0e1215fc06386450fca25dc11883e1011a08ac0eb81f904ee01ac3bd86b507ae10dc3008b6b09ea406449743e18cca17cc4c280c70be217bc42988510afe1c2429a83450bd61bd44c0843f1f422624094881d130e2f34400869f131611dc49784d3034e143c1f042a78be6116a0abc5ef0be217d437380531f3a054c37a85cb0f3a055c5338b830afd055e37380531f3a17d40a985cb0f3a17bc2f885f30dde1cac3e589cb0afe055c153845b011a08ac11681f9057600547be902a8e571b9c0298f9d0bea0c2c2e587030be617ac39587cb1f6e116a3e5c1530bde17a4304472b8e1214d439586bf12b22af45528aa9156a06c433291030a1a1fbc2a4472b8f960a4c0d9872a8f97256455e8aa51f1e2ad23cec8b305262112395c96b12aa32144b0470392ce0a4c35c46bf85260bac4aa46bd853e157c318c18d05c1185e2f785e88b431a1466644e183f2089a261c01d022d11be6748ceb0d0a338a029c5f50dce014c0bd8aaf08de014c14585f502f624944878c3f00a611bc145892302a617d40bd891b0a2a1c0c2f085a11ade245a237c5f500a6244c05a89ba82f725e4145829313b1014e0bd85f508de014c261828b09c1168619990e91e961af2270c93b0176268a261c5f502f611bc02989690bea02e455f446f8b9617bc2f885f30616054c37a85a1108a2564421896b1f9e13844b38959035625ac3e587a510321e9c3ee832f12be17a44ae8d5d0bc2299435f84c312c211bc4b144e185ee378c494417b8bea05ec30b84e10b430a4c2d044e18c2e17d40bd830b0be6054c4af884512b2210c7e782f709c23eac3f289570646319c4ae44e185ee1c2c0d58843108a3f3c2f9895f0dde1b9c32287e512ae257419183530f521e8c3d0879b09c225942908c9f0da9185e0bd85cb85120a2c61b430b8b960a2c144898e80a73f54029422992b60a44531405380a605ee19d86e706b5014e11485f500a617cc145834502a61b9c2f586f5136e219443189a70e063f3c29d8d6f12721cc44be818521d21a74333879d12e21994401405384520a2c2fa815300a635bc2ec86e70dea20f441f892d1f9e08c439881850cce24ac1788dce82b710ec8144053845217d438481ad0516054c3738d6f00a60bc4398818502b625d44b6851521ca43a20adc6f50cce0b845c18fcf052e21ac427830b0a2a4392029c1531ade17cc384828b068a1b9c2f5817b1f8a014c4d7886910d626ac4bf89751f9e031c0ad811b0e62221c4e681830e5626ca029c709035a14d41a28515200a1fcc3f7879110421e6c8748849109a) (ReplayFast.packedGroup 6 0x40341f6507789560e2a5edc1e505052f161749076882f2f6c5e28fef082d2f6e1248bdaa0df15048375087a0d60ab2841c59904592f9e25d8be7096d41f6254859b0721132626483ae9e5f00f479750758686046c3b15069831a0c6a79ecc2f21f5270e38d835a923b247405a89c29e2b1c7c1ad4c8f8d56323a740c64d081521e6337869290ef21e443b80249cff039478a43f18ba60fc26accd59033d15ae2bc856b0bd1255e4ab8e8107f239fa4abc40912ad16362c685870b1e3cf2833c4091e41417e2c3858f1e7141767418e970922340282cc9fd153a0bcc57a4f0388be0e54781505797c6201c63650518cde0b82824c2a105b94116046814ea0873f3c30350418b5616fa81ec1d91b1d2c7e51f8b1f0a2a2c6a7f8c3791fe20e6281dc5ab05a2082c2e088051ea61e140f1800905353d060238f40a04b1bec3748def0c0d2dde3828b76a03b1c7c3035019900e03441d550178a06426a327c1850e6118fe327863f0afd402e7e7860c9fff0acc7c54ff98c3e128c32e4f7d8e2614842a7416982d23df27ecc66d097d3f5e36785e89fa30adc18d4fc58e2e1c4432e4fbf830e436a7d8c5950bd13eae1e7910707ad3e862cd83889ea30dc42ca8f509abf1b9c3728d5e9e7f10dc79f4f8f8be610b27bec165004935be3898d6e9eef063c2794f738d4a13ca7b0c16b20751aa635486ad0afd0e3e2f98f64808b01141c74f5f81520fc2261c00f09853d462e9857e9e970f2488647c38fa21f0a7a3c7170c0935b638b8d6c9e83167c1c64f2f81da0092791c71d0a9d3c5630c829a960b1c541ad4afd900a315a024c5ab009e1ebc0248f53216d212638c8acc86d300fc02f836887ef21241fb8b0508862bf277bc34b0cde1bfa6e2c2931b893a362fa8c86897b02ac25e43ab80d60eaa73ec1530c19351e12c8d4696073d040fc45bb82e616ea1d5c5b7075507f60fe8b0289a319d42684dc78bea3dd46e3827e9c9709fc14080cd03ed38ee3078de307dd38ce72d84031c85389e31386230dfd388e33886ff0c4e134a6f7c597071937a65aa860f1bc703241404de1893a409a6e3c0c9048127be4f7899300e22a2230ec61d0c361bfa6e2c1af1b770cbc7a44da3835e0a4c1918f48980f031c8054c03980e300c0cf4d878cd619a42bf4d2f86ae05fc3d387591a5d2cb60d782e921122cb26bec7171fd619a431e868c9a7706bc69d4d6f8a4a153a6b6c66d0d15357e1cd8f5f032a10ca69dd01701b534ce22b85f30e3a1832697c1a9216934861cd90c09a230f2c6514cef85ee1a52585c63d161533ae33684d088f711ec2794ce99932394c1e18e2880db0e9c0368ce38b661bfa668c59f071d33264e282830bfe01b2660c7190aa132e688080251fca017c141477d835e3d2229dc53b068a17b43be8274994b15bc0324ca380c2024a1c5c0450715327e37786e30c0d326e385897d836625f23bdc7cf0ef5325e0e78c5c990f1c5c3064c85a1b6320e0c38f74958b05cc0ba8cee86572834543832b14e909ee13d8ac498ff093c6e24c7d840a08746d1417989ee05e2557c715155d199e339866698a319cc6284c7985e2361a418c1b7106131de2f6903c94cf19cc5334c6d8cf23342403c5b7100d31867068dff076a3802559cab318da31845774c6d85ce0bd456b4c6185de2b22535ca6b158f318417782f5158d318656882e715c930fe2d885f52059300686a8d4e884f109c5ea4bf585861b3c1644be18da61b3416641ff83fe085c1058d3083ff36040ff8db096d7383c2098dfe8e6f1cdc2078b6a943f287c5fa8be115dd2fd617a82f913d12f9677683ff1e292f8617989fa979b00fc7d64bbf8406090a2ebc5d707d52dae1fc84091db52d062088ede965f01845ea4b199e120ffc76f4b039a9e394c1018d9495b7165c8864ac580be298a560c5070a262cc2121c5930076090a554c26315512aae79784911a5d050e4e7814314fd09461288aaa94df0bac53741f38b6207ca55bc49d095929ae53c8a8d05d629aa55aca79151a0bdc4e8413f81fe04fa559ca9714f60bac536425184a209546a04aab9bde093c6c146f381421bca554c2531a752a9e6b0824f1bb129967b98b54943f274c54b82f714f52786070849114e525e616689790589085610a89e1190631e41058c7e93c3278410b81ff1911278650f8ca4842b27841108209042a34ca531c5b103e9287e1018c86943b08345df4201840231bc638848f18ed0806100849b09223322100ccb9092632c2016c2010059285e7148e57093633ca504cc9b042e31f2500c6130c7127fe71b8e29076e32624fcce3719320ef472949f39932394c1068d9484cb099464b8e4b0786389a4f0cd5b0402367a3ebc6ef0dce1b5c3eb86451f9d276657f8b03160e28e457189ef0e16357a4e3cd9f1d360834651402d809e00b2128c2511e8d1fde13d907c84cb32641e08e28805b00b4132811e80ff1fdc017807e937b00e424d8f76909b18ac42649bb9c6e38a41da8e5292ff26ec4bf8e2d076638ea4ddce271c660ed472549b39b76095470f496584a609a46e3443f92ca10fa4d7c2f713f1257e27e8b18903b07140e880248b9720744af443f8b9610fa40fc32715b5207617b881e8fcb20743f249ab9a42123c68849a79c6e394c7148b671a9d262e6a7824f1b8121ce17582f713c1207640e82f710e5))) (q (q (ReplayFast.packedGroup 6 0x25420a1c775028642a482c80ff1425050e148829302862a0a3bfc29f0679187e2ca861f1f891dd606c8d1a8ea3434c87047418d821b0c25d46818e1e1a4a0a1c1431419198612c8d608c930f2c30442e585ca03dc7c043e981960fa230dc63d0c9215fa2d2cd810d0a36122cecc311e6d15760c3814c8ab710243a84527857a102a26fc0d91e4111ae7f9863888cf119c6d8821d1b3d119e10282071d3510c6271852c880f1c5c80543f58a6214b427184b6877711d429643798baa4342182c43d15e1084e2c78bee800743140018213041d0a861508f8a853b10f454d42138112023403c81d507960ec474a8e9b1ab6084c855420f879618241078bcd07961824107867d000643141e483b103f6014c111860d0e021c442cc829d0bd2174c4ab429d8b320eec15b82c1057a101c74d858707ea0de42ae86610b5616943d78ba5174e335c6cd8d9d0f0a037c5e1829d0f220c143ff44078cfa121c32e861f20b90eee1dd8e9b0eea202c3db875087eb0de43d88f5b0b7e097473c43bb8b1e161c752420f841e018404783cb000643140fd83ba841f0f2c3048003007e083c03c867d05350eee1d883bb0486356a1ddc4091d290a6e30480530bd20a66388860c841f175469b40038532000c10790c50076164c08f876d1eb60ec485b90c1039a0f2c33e806106de182414d808b1396089c2db80530c1a1b8c38e87112182121c85b83f50a4e0eec202c3ff1bcd0fd620884091e3d0eee2438169077614c427743bb89c6419c342837f1e6a10141dd437f8c3e3d4214dc67d07960dfc3048593041e07341e483b100c20a6c1fa88070bea1834372871108623c0419e8406886301842db8b01100e071c1e5836f1fce10c480680ab21c200f45ac904f0b2a0a7c164440788123aea1facc6d0d7e183437282df07ea3b148208da087eb121c24082b30562369c66c904115550a6e1e5873d05350dfe38f837d80a6183214dc3b10cfa208c33f829b06021124181c94505d62502180cf21208236b214dca8305d629c214cc257000509b62ca8b748007000c14c837f04da16ac69881c70d0a101c669803d0796156c1a8821d0cfa01841b7859d04d6014c891829b21c21b94306429b85320dfc3428d85080e334c15c8d5704da16ac69883cb043a156c1a880030b3a09ac89182cf0aba3e2c5b98d7f01ca0a6c3c587b7218a161c1d88d270ea1000e14c837f04da16ac69885a50aba1a146c2840719a60ae46ab855b0d0e1a0486285870efe1e043c287b700060c0414d400385320dfc13685ab1a62071c2038cd3007a1a142ad90c50b0e0ec4030836f000603741be8d2700490c063bf87d30f0a071c5cb8b9b079635ec1e483b100c20e4c1b7829d060a0c0c18087ff100235043ee87a1206a0fd46ba80ab1e5e35fc233846b1f76137a1fac7810f6e0fd43a8426d86fe1a1414c8d85080e334c15c855b06a20874862858707960ec42df8805101a1e143c1826d0c360b3c891826b0b39186e6ab83510796167413591231f162dcc73f8d7e8b3b35ec06c829484db0dfc10e90c50b0e0ec42df880b0f6e20147a982990d0a36142038cd30572355c01e855b06a20dbc698822705a209b453481e31a820b7400081c9024a349c1be429986fe1a14203855b06a20c8410e90c50b0e0f2c1d8867d00c2071401f82990582167415b90c30c3633ec66e85ab05a216fc5348f15100a02341ce8f530516077a14cc37f0d0a101c10e90c50b0e0f2c1d88d2b056a39bc3a08f3b0b32430c6da85ab05a216fc4028f5303c6002414c47418bbe18222adc55b0bc634ac15d8ec88bc70b0415e8d088ab736146b082bf19a5101e1bf86870d0a1a0410e90c50b0e0f2c1d8803904ba37c46bd8b9b1b0a35841598d5701be1d046c1840716121ebc3d887b30f0a3d6c7cf85bf0ab615742d285e305360a7434e910305e220a453984970d751d0606f86851b0a35ec01c821d0b0e19f4367874106fa1ebc3d887851eb616fc2ae829d05fe014c829833c8e830fd43a08d749be31a146f882b7055e3b226f8d0c500721a1410e858707960ec47568e6f0776037c6f88b0905323cea6f8c3b10f5e1ec43c28f5b0b7e15742d5829b1b6a0b3c85a42999cde08741d88599218636d42d582d10b7e20147a9878504da077c14c8df104d60bfc82a4ead807208742c383cb07620af42ce8e651d76430c06f8da10b560b442df880510163d4c3c287b704da077c14c8b091bb209ac17f90551d8d349e86283cb07fe379c05584090796349a6f3c4091e11349e1238de686ff0dfc6c082af04ba3b121bfce6b218a0ec412e90d51e72163c30a8d270072126c06f8bef06fe0bc47564f399b023ce415e8ec4a1ab360415d8ec4a1a71b9437a860c94d30c8478a8a68a18b0f2477783c9218a3a0a868cb8f047a028c14150c587921a1477982591ad20af412e8ea88c370dbc16e82df032a049437a85b30c3613242bf83e987d23d92861c03f04460752860c20f169b164c5a650b7841e090a85ac2230e7942b6403873d201a3e2c7f350ab8812090a854c21d041e3602851c1b5218a43d284fc71f20053a8e08e8ea321ed1afe2f986bea137024401f8226a1231c447fb503b8c2a40ea4b2c25d12c9354e1908d5304ae30726a9c26904c6354a172c67905c9423e73082551b9142362ce81d4a11310941d543ed897a) (ReplayFast.packedGroup 6 0xad446e41c3844a038e70480e31cc60abc12e8e7481c7016401b8fe306e63a5c30c8e9f091e088c6cf8e9b0b5638241b7836d1006102c82f806f03be0b540e18e750576038c56e88dd011a21f442e86830eb60a2c53488bc838700dc7f183731d2e039430c8e9f0c26088c6cf8e9b0b5638241b78e8b06da200c02c905f03f6007c1b182471b9e070c57e461980b200dc7f18223003e0d8c1b6836f06e60adc16082bd0eee3a6c74b8e8b1cea41746808e091cc6367c2c385ab048e1d9c07086191822373a3bbc2bd1fc607ec1b784630eee08cc16887891cfe3c143c38f57122d08ce01b8fe30446007c6ca8da104be091c1a88db30466362a3c4c0590b0e16ac2b04777857a0adc00f8df71cca097c12383511cda08cc6e5456185a2077a231c01f06e6393c75f825f048e0d447948deb046729a480a41df837e3f8c0fd801f0aee0d8c1b786191cfe1e1c3c48f570ac2245c0ef823304d608fc6f24059806e3f8c11181fb06da0dbc1b98ed11dce3bbc7418da90b52016423182b71cce0b4473f877703c5118e1b68e831dde38a4779840b0d0a237415d846291bb2e9c56e890291a71f241d983bf1e090d0e75783b51d890bee1a1833f05f513b61b8837311fe2d6c27684eb120a060c371855111a523161b68371175a3bca455c40516320fe476b46fd86da0dc437e48959e2e104c2018ed68ed72f9420884011dad1bae382888688c70db41128ea887c715a42bb83e31e8500de4708967006e2154145829314d222d2230c32106a2270c42942259e2a0d44429411f853e0b7c16e86ed20d1038e1b68373057a0aec25b8ba711b900de4b38c9906da0dbc4ff80e31a9e00dc72b82c119e638240a7813b10e900de45581fb06de38dc02883731c9e0db4714858f091e00dc05a889481c7259c64c836d06de27fc45581fb1c5200bc71b805106e6393c0e685931c1208945c88cf301c60b3c3de88df023e395c2478b4c823f0db4714859306e6393c5a6811f05721184231876b0dd637da071c01b0ae223140fc8a6905d2038a455c8ab1c1208847294bad87fe3c6245cc8b916e6239248bc5ad122d2e9e1b6837309a7336c7798d2b09223caa09cc57b0ad215dc2b8836f06e6046409c84d310fd2e961b883731ee5115e1b783710be6115c21645218a422d6a470c36d06de3202467c37106e6233c7b088e0973723a483a87bd118d2e5e19a8f1494d329a44294b7791161ef44514b75866e3c525adc37106e62d6a534c9010ad215dc55785e892031c7c7fb48d391a6146c28a890091a7228428688a4912729a444a485391a6214c05b889296e717fc1b7837101a210d25a0c66f097d2c261b783710be610d2580cf251dda123c79a4af186de0dcc555c12909992a6e1b683731e4a3bb42488d2494d321b41d8801b06da004c41f809100e629a454d8cb5092231d254dc48d091231ba534c36d06e631c466384971961244e38e891294970a4c144884493af13e4473494b81a23da23a9c29f20a10c562b1856f2085036612c80d912962a6c1958a4b14d20d343a98061012a024c007803f13ae061c0da8f750e7a0c547c586ff0e222aac5c7833d18392aae187825d1ac12a6e2d9870118461cf485249d780c20364049803d129629a44eb8094950b32b416642998532253a541c291051e260a18ac73d0e020cac52585db06292a063048ff714e71c7422d43158656292c18a8a6894973bd480c8280862b1cf40998a4b04820c541704a718a362912534c9c5214a2de2525c00f1945275e094814c939742945ea8282930f1b2436186fe910b221429849578b2a1e2a4a6c42516a9252e06c8941812a43fc78e48299c4e120a3a8d08118451c062d9867922291b76362839e8c930aec0a6456b89f2144c2858a4a89bf40e4296440d8a2a069c7fd432b8be62cba06cc0d90e2e0f2c639860c8603173c2e886fe84f710345a0414382360bc486740d98286119c1e583c907620cac04480530c1a414c38e8f1d04f6429406c894f122225144a5825d05ee319c4a440d981b202e426f8edf0b0e00d45d683008657018404781430c920f2c1b780530c1a414c37286e90e223c741cf856b1eea429c0c3819513ae053214cc293150509ee4a88287213e1c02107c5f50531050e3a888070796427c7e38143100e19241e585f50c1a1c4413d820f0dba0a44149832a8dbb0a44403873d1f02131c1cd85f50c1a1c7437287110bbe1b7485c829314fa2a044e78a871506110c6614805852629ea3d9c32d1279083e40385f50796183438b820f0ee91b7640385f50c1a1c7438b86dc84f7201c1e58143209e3f9a0a1c73d053e1d447728fc70f66201c2db81c70c920f2c1e48f01215a3f9c13d872f0f02183438b871d02851d463d9873d038e0f2c030836f01121d423d9c0610b6e2c0439e8807224a19241e5836f001e03240478bcd0fba1ecc11a900e8fbb428c0da86e50e611ece0e380c914ce1e2c2ca85f50c1a1c44807833d014e3e1c166478b8bfa15fc2ea82808f03174c5f385951ea2190c2f446dd900e427c029860d0e22177c36e87750e030a441498a848dbb1b74148825d05262a0c5438a7f0a1a06c43198b768dbb0974380898d123226444a2898721521b72380c28f129a253c488895305ee1b720a1c80700de0f2c77285f50c1a1c0484f80031f2e050c3bac98f051e)) (q (ReplayFast.packedGroup 6 0xdc436686d102ee3b6c753836d06e2097c71241778d9a04fc1b8837302ee104c789417781fe1b3409f8371092205dc2098d1882ef1b44366813f06e20b042098eb704c635e2009c13f06e23c241b6837102ee3b5c22c80ff06ee008c467801b0026117c46f8af10f0d04fe0bc81a70a4215a42bb85e9027d069e0bc81a707ba077a0d3c4570176227a09fc36d06e2225208bc4f5027e2d6c08b4179834e008c1b983711ec205e20d3c13d06da0dc4294876a82f302e4427417786e60dc47874117822e145c454413f8a1613fc48540ff827a228409e813e804704f407f802311410556613841308063b72011c17702aa091c319857b0ad204f4011865d118905de07f889c82ab03fc01188a8822f045c28e85191209045e479851b11cd03fe2bd8569027a008c32e824702be02dc42e886b0c662312011c0ff16b613d45d281550a420d041238023114a227441f87090362401422487fb11f6045c29a836f06e6302c83a8b76822f008c07f883f0a4222940d882470e122d6c27a90050ff61eac436870904dd008e00f80ff00262e940c781550a420d0412380230036045c05d88ed10b21c240d389dd06c61fec3d5817702f221dc137c35d1b46214a0bcc53506de0dcc6058b9a82ef0dbc1b88437088610bc4724117827a04fc47340ff82f21a0c07f811702ee04f422c88e706de0dcc46c877715e23c0c4744177822e05e422b88e4822f02ec341813d022e13fc450411781fe10dc341817902ee045c5348889083e115c44f4177827a228208bc2470e1603fc3418179027a045c57888a3105e1fac3d58da3107d045e17f8023003e15dc009811702ee01645d383230da20904553417782720f7444f8453112504e61b6837106e63b6478884911a2d03fe34181790e2604f41b7837102721c842a98853030e06dc217817701fe228444f883f09fe0f7421e8f0a81ff1c8409e80ff027f02dc42e40ff90a60c9428382470af615a42bb857101fe04fc43f834510f504fe385813e82ef091c385813d0046006c00f801311ce227443b8503064a04fe17b813e827304e444e815f816a216209cc139069a1d5c27a81790d0614f409e857b06da0dc42fa87370da631144c3815f017220fa0afc2ff003e15dc120824714d21c2c1a78b730af615c40d2832501fe1d6c33d87a90fc20bd484a8da3108104e609c80bb111104e627a81790d060d04123836d06e204e430c8457113e17b43e6870b0fc6214a09cc75709ea05e4341815f0a6e0d04123883110a61c2c0d2832508ae03fc13788f717a617b420f80c70fd61f3421c87630ec21eac32f88df02ee1f8433f813884df1c2c0af869f0a6e0d04331882f0fd61e843d5879f10023d24137830c81ff214c19281a5048e1c2c0af836f06e61ef457887e506a61ea43af87a102ee2f4c07f887a90630db41b887e28eaf04f43ab47e38e6e1b4c602475b864a1a7c1b683730ebe1e84774901701f6124c685417982f21a0e47581df817221820bcc683027a05e44298757027a008c00990ff0a52045c0ef475791ce02ec4504179827a20c47ef87ef0fc605e45e9875b16e6292c1918fca82f304f4418824706de0dcc473817911d21ef43ab88c6906313dc4eb475b848e04f447a81790eb61d5e175832318711a0e47680b910c9118e382832f1fbe3fd4859434586e20dcc87e413d827a091e43380b911dd04f609e8af1048d04f62a4824706de0dcc266811908c60d1445e86590279091e123885f017223a21a2c247117a2424578888306de0dcc3de88cb05e2046c470890b10ca06a41a287570d0605021a2c53706891ffe2f986068f1f215422488d8883b1c4c4184247883a091c45e441d883a1526436883b0046006c00f8013016e21da231c4631179107645e88e1083a196408e8463027a242a231c65906da0dcc29284b0883b22f432c811d0cc614e41b783710a921a0c46e8463067e1c2c17b8ca702823a8c19087570eb21e3c1a287130a4a243c36c86970d4e1ffc4458733017e107421a88d1064a227a445c15d1115118e5578852868b22941a2886502ba118c3994549917a196408e813d835a0db41b9803715ba12c403780fb09ea04f47fe854891f7030c060889f16e62222445c15502be223c2af8e87052e31e444548e18a462d6a46ec1a3035220fa464cd371b72093c6a448bd8ad215dc02c85e91e8522e63828dc50e4a3bfa43ed0ff10a5200e0eb8c068f1314e429b89068f0f024401b4463818603042314777806e006c00980908b5b08fc2b485770b591d6e1b7837311921ef447b468380de00da30cc36f06e6198c3328b768b5b17a402c82508ac31c34383890c848f044c12344ed831a053226bc08d12cd0d1619f834514d222fa231c8fb16e622fa1b1c0c3018222e216acf610a59091e32c8adc84671a6c38386ba844b093c12c8dc083bf0db41b981df1536123424b8ee683bf0db41b883731a1e12cc68a8d1f1a4a135c24484ec8387164c66540e38cde0b7a02cc6190816038c0e1805903be1a1446e82bb08c61e2411941df80b2070c0718619006e3f8c11183731e561e246da40598386038c02c80370c32417c7f1822306de0dcc7938f051b6216b42b041c381c6186420581c305760abc46e8e6f0d0a39aa0e1c1df038608920efc619081625ec0ef8df6844b038c30c840b1d8a3b24732868503bf) (ReplayFast.packedGroup 6 0x14fc2e487538ea6143c4af4753948613dc51f47378af214f429f8543161e2c4427e8a3c8e43013c028863a8af310042a1853f0af20fac620471b986a0f1c61245798af2174c2008c408af31ba42b285790aea15c22e4c53d0a7e17245268a4509fe29522e4c53d0a7e17241b18b1a851b030c2f6828d04e50d066b381e518a207440e9812b099216b20bcc1790c620b8437183408e2b0af47e846518ca2190421c4705990e132c23046fda1360252235c0cb019e135a01dc5930076123c23546df894a1d9235ec2ad05662dba354c4151c5d1a8e2f9869f88aa1832341c1b72101193e23684cc8c7f18fc42b80b5113118fe05c80bb107918ce38a865906761b622eec0ab0bba08fa30dc6e30dde181230cc0cf0049182e0d8892c8bfb0c7c0cf82792001171614989468003000400481048b8728844df8a33157228d22d7c4a11f65155e2e285570b85101e2d78ce28027004c20345fb80261e2a2ebc01312ad172e009861a862b004c18a45ad8026429a2bfc0131e5d15ee009863e8aef004c35445718026410a0b4c01302d115a6009900a8ac3004c65c4553802635f22a4c0131b0d151e009903e8a73004c3eb4537802624d229ac01312e11486009896c8a37004c40e401980260062260c0130981077600981dc8a17004c2fd44e18026438226bc0132175132600985fc88f7004c7f5446180263f3a22fc0130a8d115e0098838888f004c351412580260492091c013024504b6009812c804b004c0124439802615fa1f6c60f07da175c6f142098e2e182a024c20900910fde22383f688431c34459441f8b6613221f4c5f517b506ce0d98962825704ac824416582ca11ea1f1c66916150f762fb83e886ef011c6684373802609ac1238fe4801714dc0054371995e276212dc70504b50dbe1a785ca86db0bdc65343638a322b02192d00d197509d64ca87bb04e907160e281cb03920d8c7e98324838b071441e80b91131071619381c486c707141b18f15065e0ccc448436390d202d445343538e3a31521a2c5390cc61ff21a0c18506bd0c9644680b510950c36382854c85ff04a467542858e0e3712137c0c31a75097e28a9012848f091c12bc1c703923bd2123c8b70172210a120c44b193507160e281c9048209641248d38848307140e490be83ff0b7c16e86e50c9d077e2fc8284834f1c2c69d41798dda1b9419a8cbd0635057e1ca87c70fb2108436f8c3c82ab00e42c78f4c827b12a47f641398c02180c30e41198082024a08bc5030a36143c59f40ff958a33d202ccebd02e6341a011c013032a032c06781511e5e053200fce250826391200dc13b1931004e00d805903f6007c009867d06da0dbc6ad8e831d162d9c74d401b81fe006c011857103ee01640fe40ff908202e445640378e1a25f2011cb410025007e00f802306da0dbc4dd401f803e004c01b8a6910a6294c41d828b10dd00de0098461003e00dc149883b10b206dc66086fd00b20f8a01bca4b16e6008c1d880370025008e08b801f0232008c43a403788b63a32011c85510fa0a4c01b806f0026008c47181b71982004c2b4857706da0dc446c88951f06102a011c855035e03fc386854d00461fd446d874916e6152c45a411989ae007c2a441178026006c2b4857706da15c41b88059097e102c33781f703fe22b444a8f830ed5038e38b868c8047030c2218fdd1dfd007e0118137003e15dc12080e3006e3f0408c8a69212a0ba44238293022d046609b80371f82046442980130e36006c2b8805910f2138208cc0e31496045e02c80130cfa0db41b789a681c704dc0fd82f31f823f8c5348fe1042902fe37786d8804702fc01182e9108e02e446340bf822e02fc0098753032a2c2442d40bf822e004c337802305e602fc420813906e60dc47b08861002619bc35e829f01c607943a9811906e60dc47b0836f0f7a1e240d58155117e2434452828902790556009866f0d7a15843a9811903560cfc44381551166401421d84fb11e50556009829f01c607943a9818d0ff61eac00f8577047e0c5c19089950512222208bc013026e045c14f80e303ca3f0401b4117822e008c009829f01c6075c33786bd02aa15840af8eff0fde1de40bb88b9118105de1468c0682bf004c33786bd0ac20a7c07181d7069e22fc46a890d180e1de43d18dc482ab004c09fc66f02731c643494117817e008c17981170026007c1b783710ea60a7c0c6819501c604fc09c8434827f004c3a981190cde1af41b983711ec20dbc3de8789035622ec47c88fd051a227c09ec33f02ba1da208bc01316e622bc0f2829f01c502fe01182e9017e004c2b485770bea43ec74085e8817f045c09f80bf0026007c2bb836f06e2030406188bb0ea60a7c09e413f817e2c2442280c710b504f60c684350dde40aa09cc6ef0fee0c7a08bc8b10182211a07fc44b0f1d008e5348023003e15dc2d6402396ea214a009c013113a057c009c01308120dc41b6813f1dad004e07f813d0026045c009813f01fe04f42bd85690046197429881768047008c07f813f027205dc1b6837102aa02ec0bc8ea70672223a0bcc36d06e20974712415586e20dcc0aa84131e261b4c71f825d1d6105561b68371091e05543698e4704ba3ae20bbc36d06e20dcc76c8f11091e3c6a09cc13f01fe0dc40bb813905820afc6bb8eb504ae390a0bbc13f06da))))) (q (q (q (ReplayFast.packedGroup 6 0xb6865875e80170c3c14f8bca8003129c5c5883301a607ec01680df179a000462e80d309fa2d140058437009200e462e80d716fe1ec43e887b510221ebc7b18f590b0e1adc062863b192e03f420c8ba3072e15e4003800900ae015431c83df0b921bac2264001801610dc024803918ba035c5bf87b11eb61ee43aa87af1ec63d6435b80d3018a085c31b82030c7603f420c8397000e002402b805500020f7c2e481a302ba00b40378533168e1d7206fc0d303f6040406f8b9282032f3401640df98ba002c21b80490072035c5bf87b11eb61adc062863717ad034e06980c5009200e406b837b1f0a124420d8c5918c62ebc62740d78092102400540d38f623d6c062804918ba1adc2c385be818b0124005802d0a82150c1d883b316f230d2005c00b07621f12005c049005a06740cc818b03261f1462583cb186a317435b85870016313c25389e109221d9c3d787b11ea63d6c0628c971806082c7d182f1122d03166318049091e161c3b387b51022035a005c7c5005a312c62e83cb186a2d24024806f0836316429e85410a7e11745d78b331742318c5c08bf10072126c3b380c50c2a1ebc3dc87b5137a1e143aa88110d0a002c60b83fd01ea046c0d18b3b01a6050206bc049093603ec1ba841b18b214f429f845d140212dc5d540c58092106c62c8baf1742318c1098bf0813326a458989a308862c9a024cc25176200b402083cd204900ee309803a805b1e2c06280df184a312c04c8b6900922e740168c4107e62df4128402d81ae040420d8c590a8628144cd8c6308321644016863a820314fc2a1840f07f2317c5bd8c4081bf312c04c8b6900922e741ba859307a20e4c31d80d7005903163c5809916d201245ce80c518ba164c35b8996818b1c6c62e8219122a16243f4409996d215042a183b1171a3172024c0c50132056402486e90dee1a3c08080df09b1040637b86e900921a3c5b4809902b20664374818b0dee1cc45ef882304360b844e782af0c21037e0cc86e903161bdc15a82bb033502660248c5d0faa129c02486f70dd21a3462e876303f6056408084870332073c09d802b13da07841068c1b055e0b845fb89e301be0b44082863b0e9e0ef404c87e6841b0cb44e441e1894e073c09d802b18ba07ec2c2883720f618ea0e7cc5d0d6e01240fd8101090e2dc42c281cf16ae18542de41cf839e2d4c62e863b00922dc42c286b70dee1ba4346876303f6040424385410a860a5c157868b16ba184c1a8839915e62be440b83951eb9073e62e804916e2161435b84a703f6040424381bf0d16184c2de41bf8c2a0b4460b8f6d073105660cc818b02a104060248199031603140808bf302922e0426c8c6316d200ac62e85850faa088441b89fd186a124c2e38c4e8203012421040c5833a06640c581931805012662e84a7009218cc2538049083631640628a0517f503160c5819917e605242538049020209dc20d8c59175e03142568c20818b129c20d8c590a7a14fc06285830a561b3462f410187620ddc61240c581c20dac09d81cf041a1c8401581bf0d6e106c62c86e90a7a062c29f807d0e761cfc3a18f530e463dec3cb880d169e0784062810105f6170416982eb02b21a1c29589cd0da20d7c4f54277894e012420d858f18b101260e7841b18b22ebc5b4819d0332062c0c98c03189e012413b4695991e10e2345c5410a7e2d5c4078b648c67106c62c84a91849163e5028b60837b3d8c3e981bc8a133e143d7878501be185460b858f1f0a14243da82f1186518461a88c1489b306740cc818b03261362081cbc10205172601c874c8af3184c30a8b9517422e22284cf850072276a27ec20704062e1a26ccc0316d204ec5c0447f85ea312220dc41b0a7a15e4522853d016a268220dc53f0af2106c26c85090b921cdc27a86f10dd218cc32c86d90642184423f8c3b0886267c39b86f10a121ba427a85c90cb21b64190853f0af218cc308841b09b211fc61d844309fa24ca308c7cb145d13664fb89c088ff142437486f109ea172432c86d50bce17942bc853f05d20bdc179847f152613f4507447f83321bdc071853515ad108637486f70d15106e20d85c909b21d5c2bc84f50de21ba429e853f0e6e14245218a0f0eee17b43088a1b08fe1d8414786950f521ad42108437200511fe2bc876905ea28ba20dc5c909b21d5c87f85790df6067429e853f0e6e142423f8a43145e1ddc2f6861114360fa41418a2303ae0bac87587930d6a1f7c210841b206d1e2e37d86e90a7a150c22d860c8f130e7c0fb4787953213ec5494703802a024a26cc7570af213d437881990dd21bdc2e4850911321ddc52384d90ed228bc17a82eb141e288c32c8a6705c61b540f6847a89b31d5c2bc84f50b92142437887610a12172427a86f10dd21364190870289b30cfc23f85790b9214243bb8a470cc61c2429f8a430df61ba4299854318761eb421b87a30c0a1ff45bd84d918811dde37b864a8eaf15e427a86f70a7e1d6c27e87370b921d5c57587770c962c8a3bbc53f065a1bc40cc86e90dee196436a85e50bce1ddc17a82eb152614d456a47778a7e30ec221899e8eaf14fc2bc85c90eae1d6a3b4c5090eae17223b1c6e903161cc23b0c633145d14262bc853d0a7e1d7c5948b210a1229123afc75b149213ec521475b89fa145459247578de213d431945c98af2) (q (ReplayFast.packedGroup 6 0x17ec2ea80071e2a088c265834d0536180c2f4844720de2714025cc8108a200be05d80b91261001e03d844d00963a3c78e8007046e00fc0ea81532039001e03d844d00963a3c00383b11f5a2f34007802e80f7001c03d844d000e012c77a8f750bea063c05182a3007e2f342b081d51fee159437190df1b8d0a8e003804b089a3bd47ba80a3031e0d341358e8f038a08dc2cc8fad171e17540218c8f08720a8c14f90310bd2129c411825d0a5239e46ce8ca1143a39c222fcc7321f5106e4b48e7486a31a141a8402fa02a00ba1b5c6d90dda16e422341a383c2068c2f4402f84ba14e410f82491bba00bc6e94237800e0ec412e80bd046e0984765802f1d55012e78a804a817b0984655404b800e012c115836b0c120a241e680bd0b8a14ca1b5c0070456023402581c5068217243048d5d0bea10dc87d839d016a0daa11bc2611b49012e0258588834b05ec38280530616183417b82f10dca0b7c0d2404b800e08ac0468085089a074c0e28fef0baa08dc80a823d0fda029c08f8c8f0ab6118422f83df038a323c2308039020a0a6c33a84590836012a11bc1d1038a17d42d68dc7054a08da2c9c0a916a9162612e85c68a7309246c4445f8baa40541bc80a705b7157c2f4423783a2071477a8f750b5a0de40c782370547157c1cf421f849232320d2c61d073903562fe83d4800f035422f8f1501aa11340e280071bbe17247fb8609091e1c5c22a81a50c1e0984294821f1d961dd41808638800f0354135844d1d1e0ec40e285991f5a2f340068011008614e40d2878903de09242948007058e17a42ba85d50bae17042de8ddd20620874488400783ae00140e282a305b6001c21c45398bea075c00281c50bca083c3888543058e040421c85b503de04140ce421f889a3a3c13085291d5632ac7658eb7043e0ffc4a440078baa07846e98c8d176637745da8603000e375a294c293052202d4506448f8e220e66303815300a6118431e8c2e8513071438885390c0d035678a80d50a6602e405d892f051224a210cd0150baa08f400a80a70bd2123c2f29015047a005405381051d0e16d40fc40d581aa077612e85928303206c2564165843208dc28d40d59e2a07a422681d103a6088c0eb800504ba07742fa845908aa180c0c08de90502063c0ca837302ca0f7c2e88475077609246468dd51bb60354200802d134105960e2847b088e0d640cc810102ca1b6407c810d0a510a2e30a839883bb079c0f281e9089a07440e98223038a16242ba85d50bf617040c380c903ba0a2c1ce824901aa3232145c81b095a0f620c0c60308aa17d40f481d30446075c00281c504f217542fd85e90a86040422386d9058e41bc5e485a6817b02f4149828b157a0ccc50c40bd830202f231cc6851d99172612e85c88b8309742e0423782c608da31bc13b1a51080617d813b0401178e09d85e28c670e7417b82f10c3b0a2c552461183ae001408082db03c210e22fec1d7000a448c2db8fe71f023e2c33c81e117d114ce299829305162ac22e4c2611cf5171e1248dd88b8b377c2ee85c384c231aa2e0c2491b9916f6646813b19c9169e7f383d48b270984763459183ae001402a81250315163e0a984cb80a6132c2644237846e156e0e281d30d2911464c9829315c50a5600b8560834b01fc1478291017905be0b7832f065a293a0c0c32f0f6505be57b8333146102f64978333132101fe60c832d065e2852026c03d0599012e0dd8054800f161c01480d5043e10242ad807f18561ee43d88007009a012c3a287831eb61f4405e82950aae11440d282f70fc230e43d4816f0301162610785e88a7f14fc1478291130115e62ca8f828a87165409c85e8892720144a441398bce1c4409c86c1092515062cb85e88a7f171453c453d8b52013a1acc6c7032501ee6418358809f161c60f402f809e16ac10f802f0b0e01ea299c983051225721c1c5ab0b0e0e0c2ad407b991616fc145807a8497092c149828912b513f63288c2e89b31c5c7c68b4101be07e2253c7170d4e179c2a480570be2154a249c0df0871124625f840b0b2a1522247c1c50dde054c2308a611751117e78a8f1c889b0974330442182d213ba20dc0ef02690dae1b785c286cf0d9c1b58e34880f02a4052815887fb34fc6a6824f1b7d06f62bb84f0820f03840b98031037a041a1f9c16702c600921ccc6850732087440b8f5b0aad0ede65483b71d5d0f9617482f715ad09964bf8b2f04c90f7e0e985e887a327143e0808d100d0ece2258036872f0d2c0938054872b1c5c7fb438798d21c94677437b96de21321bac109021e0dca1afc3e50d5a3ddc21a4179853e0cd40bc4219846a059c82d828080fb0f0c10c8b4c8057014411083bd027600ac03e43518b0a40ea180c03f21190bee17d83011a46125468643018912122c68942fb935634b2169c6c50bd109de0538054800300042fe420d80023ea2101c001080d04e6000813883c3000418041cf800220a20d1c001130d067e0008d58833b0004843419b8002388a0ccc0011c4d064e000861c80db0004036418b80022c0a0aec0011ded05660008f86820b00041c34101800241aa078c00101e103f6000906c81cf000422f40df80023ed206bc0011069034e00085a6818b0004073405780021bfa02ac001033d01265e887f1141100e6388864d0d021bb433585530dad) (ReplayFast.packedGroup 6 0xa3c14889908b1f019439e85671d1e0f522b3c41f1e85158605e82828a731824411893f1d1e187429f84550c1e3a4c249ca830925025e12c826119023a3c4f28c43012d14a62fa826b048e0d3438b854900ad107e00385d500ca107c19c86cb0d8a2e3c00a826b048e0d342fa85e70192371a20fc5d5045e019400385e90bea166420f83351faa1c7c8298b8f1f3a10dc0078015011e1fc42948539129e284405b8a948a7314e405c8a0f12b229da29cc92712b2250a294ca1512a602dc54c441f80ca107c1478291186d06ce1db800706420a6429482930366252486689428a5329ec4a28a750a2206c487344c38bea019400383210c1a413c38b871d098613ee147829102b5130e0038321076e0a6409084c30526244434c8774898729ec4a28a750d2a29f220fc41f05263b4a20fc52912890ede543829312a5032602b80df0b7a07da032c065201e061c86d80c8833b092469e40c9800e06740648ff70e220cf2064c0650192163c16d421f892e0bea07cc2fb093636ba064c0651dea07a48078063019206540c785f504d6091c1a680071186087c388847b03320a5407c851b05b50a5615d822c843f001c0ce833c82b726444c689770d3a056a0cec065033a087c2c78bfe843f0194807818f033a3fdc371831f1186001a0cec0651dea07a480780630192063c1358247000e067403282da833b1664157863d0a3504d62e880c58d5610e2032c0c5155e09ac12380c50e223fdc2f385d50bea0d3400386c500ae16f4032821f1b8e088c0f38135033a2e3c0078090826b17d41a680c50e223fdc2f3826b048e175410f8dc703d23d142fd80070d8a41bc0f3806500ae16f4046841f0269087e0038339018b01942fa80c521fe407410f829518522e3a14ac0c5066a001a13cc00d0529097683786750871087e2fa80c5203a1c7c33b8599044e03143fc8065000e1c7c33b856304d6091c2fa901d0baa414c24882790d46183c2ca8599011602141d88541086e177c7ea90ff066a14e45c782b10986121c188800706420edc3b584a10a5a435c34b80b904b9031603280c5044642940e9821f011a2d64540446389f6118a2adc9b5137230244d843519de63a0c7338eef06a236a210fc00700ca031401f822304d6091c2fa85ad002e02441d882bd055e087c1308f3b1d3a3cdc6d983511cd9087e34380c59e86001c10f8d6700ca17d41a680c50102089c0f4827902b22d6429cc5670b2a156a062c007018a01942ea85e90b2a089c0f38560818b3d0c3478065011617d4326808d010a001c6b3822703d22d642b385950592031429c46ad874216e2347c065044e07a4003808b0bea19340468085057e031419e437188862b9a032c22d00ca2abc2fa868f20390196003822d00ca0dc435680068d5f24dc05d899c883f19340dd43718e223fdc2cc85d504d6091c2fa834d0d8a015c2a486cf0da6087c15d833904563e947a281e903ce13c42fd819920de12d4256841f138a32041b84065800e08b403286ad8576053a34ac1b11d9d1a3e2cc8b5880cb001c11682bd05761a2c2eb826100c91a2e116868783a62d6233bcb591fed19861ea83d908aa3f9a0d6c59716b1056e0ad81ad1231056e4c2898d1306056c4c8441f8bea107c326c71d08b2183220fc21f0bea0d340dd805507aa0f6422a8603083e015a1b8c76b06e1163e13582470446163c13f45cb8b9630ba31ec2ab063e18ee35784388c730d3410187c080cb102c2ce80651f2d18de2bb8f068c3b098464e40f181e23eba30ac2bb0975175e1308e9c87cb0f941788ac8840308042eb8615092e126474446159d0a126c75045d79a0a33fc24a8d028b931a14798446f849211ba2e3c2491ba1171624d84991dd9170e1248ce68b8309246e745bd8cee19cc21c45898aee16060b484f08ac330a40488b8f007a32b20cec3390d960d3410f8279171e056400e819d17e9156e164800b0a730ab400e8b8e899709645f5447784b236046b483b51ae111461bc827e889b175421c440d80160b2209ac34d04f2087c5c78055003a04d2062c27904d6091c1a68235001600940dd80c505910f0e1248d44876f160403c82591b0a35a46c08d570c2a3fc2188c07904b2169216dc2250492350212ec9b9136a103449d421f8622029c5c742198d8a1b2c02b41dd876e3aa2003c00703b905967478c808097005c0494007800e11340258bcd1d1e097423b41498b3217a2003c04b000e3c5429f40bd830e06541ba8148809707742c4844d017a012c0e98007038a40542ea80a7047a30a487a825d09220c2c20d82b705b5013e01a804e817b012c003844d02ca3c54125825d017905960b2825d0432001c226821f08a20f0c7a084ca8433012c10c844c817b14e405e44cb8492374a228c2491bb908660e982190455059602580071e2a092a03dc5e90d4210e2025c44d03a6001c0e284cb009601ec852860914e6181a03dc04b038a11340e984cb000e088c0f481e71bbe09e40b28fa504ba40747a080bd000e170c03d84508a733d0403dc2611d960f0c75540658c6e333a025c04b038a11340e984cb050609fc0c7837903a216b415285d505b5012e22681d1000e088c0f4807b201e40340328def1e2a001c025407b889a001c0f481c503a617541518f4100f50a8e38b8651046f1524346407b838a11340e981e904f2))) (q (q (ReplayFast.packedGroup 6 0x1b1436786d30d9618fc00b806f00020c84185817b0bce1794326860d04d610dc1e6870918d203d434c8c0f082e1fcc07d8057104212ec32f85bd0d121714565400380061c5c00b8001000e06741cf860100ca3c745e6902d027501960428b410359000e00b8001000e056c19a905501ce0004003815b066a415400186030e6206140c181a1069e0d1c1cf8017086e014c32685df07620c8404281a500ca088c15783df05ba15d42e885d303c219ec81c8f950ab501960fd8001044e019446481f90aae0b3c406873505f9069600b808501160004003815b066a415400186030e62061c0c281831f3a0d1c1cf83cb079a014c326863f05b6088c15d82bd055e0f7c23782dd0aea17442e981e10cf602b481c84cd004a14b423881a509aa171c2e48308834b0ec42e0830906a21dac178849b15a5056e0018455002e10dc029864d0002001c1908f1d061609ac299808d010a05ec34c81a50b320f7c5ac85d104c202e40ad41a58006000478e830b082e18fc11382db0baa2d642a1831082770cd40f740038002014c829830b0c9a09ac00b8f1d011a05ec2ef863f000e14cc001813b0446166415781a50b8104ee0038321040223241fe862f05ee112412d89908007005c001813a84ff05ec319830a84c30abc18f816702c6146a0d6c40b03f20af4113413b835a0f3a00bc0170c7e04ec0a9c717062a181c0a985ef054504ee000801700a6407409d830b000e0af42eb823d84c21672114c0b9073904ee00b863f02761c5c18a86070bde194438b801702db30bc303413b8002005c029901d045a3c7200bc13b0002001c00b833b1e3904ee003813b057a04ec2ca8b5905b504ee205800704fe005c000813b04523c740299053086e1c7c1a385df000e0c847ea87310342060c0da839f047a0aec2cc8f411f5a17a40068c810ba2174c0f083ad098a40e425b852d1f2a05b209dc007027609fe2ca8b59057a0b6a09dc017047a3a3c029864d0002005c78e871f0e6208f42cc85e90ba617440c1839f0aea0d1c0f08185000e0abc7d6800d03ea0b7433d903905762d641ea80530c9a1c7c398852d036a0ec426284d3027508f600080171e3a0a1c003833520aa08066a380650d0a23220f7c37905b5062e10183ad0ce211ea06acfe903f1005e00b90ff0e3e000400388c3052a08ac1168fd506760f7c15e85990e6207bc5ac85cf0ba2174c0c1818704020ec406a84ad090e206c0c58ab70ab1062e278813b8b820c242e1818b0f2a04ec26a420188b610d48918f8b1389035600b871f045a166411580010d4603520b6c6af040224944908c09123d0596189823c817b06647d7406584b20f0a00bc63f0002001c11581d7000a08b42cc81650e221b142f280df0546014c02b85bd002e092c7a080bc802f0004003822b03ae00140b287110d8a037c31f85e5045a1664151805300ae16f40fc8017002a11ec0cc86d306720a54351864d16aa13ac0b68065029e06ea0b2c22d03a208ac000827f049637bc6408165224509fe1168599000e0af41158295000209fc301845516b217f41ea84ad10363edc185817b08de1704184813b8276168213fc22d03a21664003822b118618fc000870500a6183437283df07ae01ac89184e11f160f747f3426b8d720a4c7cc419d833a18320f7c71f20a6067673e8616831739a479a8f3105163a620b2c007118608ac7c581eb03da0eb464040bd80023204891822a812f3d04640406581be062a000c0650002025c05e80e7979a0b6a05ec097201e06540c38ef50002001c5ff86491f8d00060008097201a01942fa80bd0a7e3f5422d9052817b025c80680011dea0eac0328165012e3bd480680010756096412483c3033a0ef463d4001812e00047df900e8003025c80780bd048e01942fa864d012e00047fb8711076e182424985e1201e063c05e900d01cd000604b900f017a001c0f78001048f061c1ba8f6683df17d41358247069a179438885e70d8a06ce2de80568003177c04b900f032a061c0c780bd1dea07bc2fa864d201a01941a680e70c1a1b8c261829f0001039e1db81b3000e0c8421b849301ce0a7c21f831f0d2e40a20d9c299051e0a444c640e7800e0c8427d81b2817b039c04b80bd201d039e04b80e704fe09ac1238739030e09f414085b10bf213f213fc00700ca025c073805304fe0a04031833b0f124072073c09700ca001c77a900f00c607dc2b1856d01ce1c5c29482d31fed039e04b80651dea403c03181f70b6a15bc2b18007061e0cf404b8ef504d6091c1a68007091e1b14073430f80ca208c04b8ef5201e018c0fb85b5031e17d4003810511921e241578ff70dc60c7a13cc01504f1025e04b841f061e159c2938006861f014c80e4097883e001c7fb86e50e2214e42b0830f012d15862fa80070506061c0ca86491e85025e04b841f1fb63d0a29cc097083e3fdc38b86e50bea019429c9097083e025c7e38f428a7317d41a68007104624fc7ed803f188e0a0c0c3820c861f0cf41879032812f14e420f8ff70dca17d484b8065092614e420f8ff70e221c7437286090ace3a3c2c7853f012e445c4e285611059163e03285671d1e107c7fb8711092614e438e86e50c1211541ea860f105a3f9c2b0c1331109025e03280968a73107c7fb87170bea019429c856100ca159c747873d0b1e320429f43b7876e) (ReplayFast.packedGroup 6 0x285c11e80788323208c0c8435184a2156c04a83b100260f3422a85af16aa00041a842678b5e02540098455079a0ec42ad8267007e2f3487c853a84cf00041a88d4f16aa099c72a435186a20ffe72083ff1c5116be7e381ee8047061c01145ad8cfe1d422d0c2570bf516760008f0c8b1f16cc7b740d78dca035a1e8c5b707a115ee289875a8ad7188435e4155893605522b3d1010b59148633c852088af095c22b435f8bee0d7a2aec3cd15b514fe04580850c7e00921aac00106a913862f385e50c7e10e206fc1d701bd0e0e5c184e086e3319418943519ca6353c7148bbf1b290d1e4c1837115d9004e3048bcd0ab6004c020808f00b6017c7ba83508027434c3048bcd0ab601bc31f8383068e1c7c7ea873120a607840c285f30be230fc16b82e303fa14fc2e580128a7f22ac2ae44cb82422a521c1c609179a02541d8855b0c7e14fc2f985f5187e0b5c78e8383048a132c50f453f8c122f342ad80950c7e18343888717079e0364030808f007a14fc4558a1f1c1114fe1cf8bbd0ba63d443c085e9142e01e4600853e814338dc6e08e491c8202846ca45619c920fe4720455d92922a3c07a44098a1e1024526455b801e3de22acceed1de61264687447f88fe2b2c1778af4814f028c05381588aa73dd41bac37501cd151e0078702891b3e4478583ff1dc1087e246821f1dd514fe54e8a7f05ee27520dec4f30b5e06f229dcb830a8d14e672884011c8114ce279849d037914a67a0822c8a2f102452e8517149903ce54e8a6f14fd015607980548a3b28d41778a2089ef31f46c8820b1c39066e094819b20f1081e6ce8dfd040e39e20cdc6f90335102628c851d167109ee13d8f1f08123bb226fc12d099d107e20f84df09750c5638883150c0e17bc2e540c7818e13da07ccdaf01f21f6c17d450f8a8a411c58f850d0a1e292223dc5e70e2211ec223906e85b70b6c6364527977a15a2147c71103ae00140e3828e84bb097402b45038e22140a28dc7110c02179c2f28503882e08da27ec5490c9507ce2fa81f281af071c37685bd01ad08de2a482370d82015a27dc27b1ca113de34e853a89e30cc461d44e58bd61832087c10f0212009226cc5bd0b7113462a9866b0d01132e2f785f109f9037e00280de898715ec7d0427584ea279c17a89f089730e841d185888927094c6a1448f9a123b0c75f8eb3020f12340834125831a02b4092432386460cb451444778902134a237c5950cb9093e6ed824f1ac504f609e83ce889f05a47af4445969a2aa221fc01d16a9004e5de87170025107e25d84b709ca14b2009d0d30ee2004a20cc33d080b0a7c81943e584222c8458d8503148908462b587528093012410843c3802a0eba1dec1930cb90ee60008e08876f1f244698ed107723bba0cdc19b09a210e21cec6750b710e6633a86ac86db04741b6438b9aaa093c6e443839c0a38346ff81fd0706363a1a8d01503dd03d654b89d314da03d454a43379426282c1758a0c865313dc52c406980d204a41d743278dca2d7a189c33d053e0c7a188c3f306790bce20c844f0f861bca14ac3a3004909d617c82f315c909362f68274814317340508419049a2ab2148c291052a289c1948a36861f1c5c18a90f90c0e1a342f7865082db0c040b6430b8b360e32184ca9512ea29ea17ec6531f410b86157813a85b70eac5f142d382260e2a151c2af05c10a664b2800113650a56191832f14590a4e15b897a85230cb4199832715bd0a3e0f681b2851700044dd4287800209a472e427f8002386204dc09b13e2277c17589e684d70004553826304a634d212dce53077e38a212cc629058906ce2f285e7088e06ca125c0011aa6352c1338e1e84931b142e885e8848b1014714423d99e6394c6ca8e57037e37da100c7110bce15a204dc09b05d20bdc56841ef8002262a0d6cdbd04aa38ba0d2c001211d064600081659b720954707415b888a055c43989e882af0f940c840e7832a1572069c1570679031615d8f4280cb105c02b4017863e1aac31d400781a60312001c10d0049000600b8007000600044a040078c7e056c388839902b61c4431f8003002e000400386cf0bce1b142f2910d01ce059411b8053034a11dc125833700c9039e0ad80070d9e0004293833b06720c2c82a80e6834b01840cec7110316015a0bdc22700be05ea0adc001000e056c7a182bd0a4e175c029901d047a0c2a0adc4170c7e000c00b8001000e067416d85dd02b640542ea8c29014643fc125849100a606942658f650756089a0d2c001000643fc12580170c062b6c02b84770e02080c431419d8002001c15e85270b32014c0ce90530349067600380170a4e014c2cc8223000606b487f90db1faa06720d6c0070a4e166415e8001034b0c2c5ac80e78612039c2e0419d8dfa061c03085e908b6174c21a41659fde05920bdc227097e1be426c416582ca09145cc416584b22e120adc5db02c9054e88784b882771ac464840e78d0a09246f64065a0aa0b6a001c065000618fc0a940e38e22181a032c01700a6000c00080070c1240741e6830b0a66225462d8cbf1e86177434282bd0611000e00080070006019478e833720aa039c00b406580ca001c00186cf0c7e179c2f2854901c5019600b808d000e000c19d8053000e000c36286cb0c7e000403285e70bca09fc07dc4170365019602980070006)) (q (ReplayFast.packedGroup 6 0x105c101448584064452068c0d12245115e25885c70909034680685be819b332406680d107510aae22b82ab04f916fe2df83ab0ac632da2e5c49f222117265948507167d078620b81e08b8f209c25d40f1882e03c213ec37304f912f655d8f7088bf403425e894a8597120422f82ca89ff033c0fc4363938a3e048914211842213fc1b1442f885e10b40678a628b7f40341d58457194a09f207cc51901f116be1b982808b4702945aa4587819618621cec50b073902fe37380be88fb29945bd439d874a0e7221fc47d1f5e10fc6b9412d815a04b2245c5871d85117e0cc8fb287cb2c041f2849509150f9622f8ef286c708441b183e48b0f3b2424a8ea88aaf04a426785518dca154228ccb6f109a0c6418b862719bd13fe1f284ff0a322952280ca5d0a022952204c409163d154637686f504b9147637686f50df20972245c48b1dcd0dee1bd910e89e70a7c20286ed0631132e28e8608894f1794253447f8aee13ca19bc4cb066d03ce23f80f28a3b1ffc22d43238646207c517450da1f240ba265c51d05ea0b9c51244778a1e29c45944473836e03d2224c1b71ecd0f765678ae305d62c1a1e2c5bd205d09de051827681fb03f42e3402f805e3e6a1e1c3dd07850f0656c82e915e90e9e17882f715950dbe335847280fb01f450780b512910966000836e846f096411b436f99f2095467043599b72094c6fe434784560032187c36f144226fc1788a34824b0b7c16e85bd032a174c0924305832a04920c9c10103260b1a181c3590d82080c27042e384c20cf215fc70910550ae657689af164d048609084ca855b1b4c811429d8c86195421c426d833211f211bc2c5189a0b3210ac305068d070e2fa85668243048414e894e832f3d544bd41899f9203f47d2415182a202ec05c893682a32d4451f40f58e3a1542062c2bd12f501fe1d581c2801b03d4205800d029e0afc00080c501ea102c2ca800d029e0b04639826d02a2085403f863f050e08da07ac0c5031203d436786d3055a00040068215029e1d944bd835b153903d60c480c5001a053c2f3811501e906260c48001042a00340a7819704e90626136821503110ab6629800c850f17541354275942602d44a84197857e25ea062c00d029e031400084771ca90626000807f80fe38620a8c189032e0542136d0ff001909260c39008844b0c0c4a84215801a053c156800d029e012415a80431f5a085487c9032842b0034024814f057643d47478215000233a45638e08842b00340a7821500923a3c15a83c0842b00340a7821500860aec7d689c709ee000464c8221050d077e7f3863903bd006e704801b19e5070e63683a717b216cc171407d817602e4493400d80fa00047478d4f1c12112464c863f082e394c48a876d1eb63d0c2cb822501ea17540e1826d13f20f147248def0c0215040068249033909b67298e090aae27444bd801b057e33ca0e1c5971ca60ec42ab8fd712f501f60008c991c1218fc714807d0cfa12fc2058e5319d20c3c334866b1ea208842ab880b0f6e0ffc5cf407d800232647048e5319d2088403e81c3151a09d44bd82bd1e29070e03e800119323824729822107b20f540e18fad001e010c4a68cf307fe006c4e941c38002382472982211caa16bc1348a9713a6178c4bd407d800232647048e53044238a42c38ce91a9e070c3b68f5b0aae16fc62b897b0b5638dc6ca873d00fa09d44e28fff1e2901f60008e53193238241108e290b0e33a46a781c30eda3d6c2df85ab1b2a315c71b88070bea1cf42d1855712f601f4243863f082e19841e08f811ffe0ae4125861f036609b2239c66d07590f062868660877f11cc1e08ccd077e32ca1e0c3c507823bba2e3d0630871131e2de82de855b131c205405580aa0ab2286c3d51f161cf225cc4b91f85131e1608048893300044bd448d800236ea08ac04303a9000e08a800288932f1c64c443b8b3612a41c44329822e14341944305860a112421d8984860b0c144c644019f221234208840086c70d8c52642fb82d213ca077c02500ab03bc02a421f898e0f3a07cc0f905f6126410f45c3896e12ec5f384e3177116d62da86a91c5516d620884131cb51586307801f8b6a007a018c035006110062008ed48143158405040eb81d62582207c34b0cde07821fcc5c3081e0fe22e1ce3d080639321fcc3f91c89170675e81711a3916d620190708b5f38a42098e5482ab16bc7168e5f19ee05546fc4509893614222d8d00d1f4a252a2d7c20b1b1a364c66a81551b31096e12d8e488af30c042054543859a1dfc16444898e7a0f3a23bc2691c31117e2448f2a86db3844676849b1bfd0d6e72b8e29092a394211bc70f046d09b6166826d058500c60188cf086a3352c1218e1284eb09d455a432581be10e2133cae9163a27d41b68b16820f381c7018e0b020e33b211ecb2b15de0cc4523419180223ef20b6c8070b6e0c9207ac0011a9e098c70c408f890e11da009c095002611540b6860f079a023c22f8895011e05b407a871f06b640747fb83350bb103d650f83b8811f05b42ea863f0922004c300855b02da405413c808f007a2e3c5e6809508aa183c1e6845900de3fbc2ea84370c7e2a142ca85430af217a40fe8a510ed603d20b6c1910e2e07bc5e6816c832316bc04a8013079a099c1a8803f179a0c040ea81910e3e0d6c00082af0576) (ReplayFast.packedGroup 6 0x27a0a9c6fd045504061648a85221d015e02581c280730e7c5de85e9089a174c068900d09fd001608080051e82179c886822c800b000408080050da6149401c87110bca179c0a9863f0d86180422d8057005e062482a819901f638742698bcf1c260ed412e84851c29066655786cd13110626388863f01f600e41a4810512d609742e689ba82a70a6c192802e800b098c30080050d8a1b043538153044e0a3c11b4153800a1a8435386c10d8a179c31f84470dda098c30081010bca062411185b900c21bf41e2811302a5062600286c50c7e179c2f282630c021a9c3608447155e0c3c0808347051e16dc0a98113000219a40c440058cb2001438886150db1001613186010202179c2f287110c7e089c0eb80df000a138414e81990d19098e2f285e7061e1c4414d8263064b18342f98264861f18fc27e4263805e04060c98263011a196418786c30da6064c13180850e220c9411382c503ae037c00284e102021e742fa8ba8864b064c19284b7061e1b4c78a82630e22179431f85e70a920ad41118163098e25ac82a800101de0d62192c30f0a461b4c0c982630bca179c2508be1058e088c5f48399101d098e38886a30c7e0f641ea834704c618042db912508f50c3e3888325155e0c3a192c6a706721b62187c193096212ec388830f0d8a0aec11381d701be18dc00284e10c020662187c9130e22179431f85e70a921b64352830e8327179c2f287110c7e064c2578bc909fa244c19282bb0db23c5435286a7061f0c3c24c8506864b064c5e485e50c7e179c27e832507c2244c31f84fd095e1542192c5e70bca0f8414d41938cb2179c2f287110c7e1a4c300855d0456075c00285a7096a1b4c36181930649169e0eb8005033210e406f86c50d4e169c16346938cb218de6b785e50bce18fc27e829b0aa31c44351897b01323922282c6710c6d0b7e78089c505bd13e67f382de89a708ac0688c80878b10e40f683c488bf017c32a4119879a0462208c4111546141454a441189f21e1a1a6c32f1f950c3e24c8a2b0002386a0c4cdfd1c1637fc208832281df0c3c05d815a8163072c05880ab01dd05ae1f98fa6819b134c25b8b0c80af0d342f285e70c7e180402b8551019a180c80690a508be18e42d881e902d60ce40c4468f876e308c1df468d896213a425a46898132085417a812080f7174403d46879f6e12b2340c0610792024233bc25d040504d609a844d09260c7a337c77b18ed013602680908c0b1c44302458d8b1a038a14ac471052919ae03989488cd3320404d4655844e004a329c1fb00260122328c4871f5e0f92283c507176d157e2ca8499081614d625e89a3016a291a25ec0b9017624ea228c22d001910ce7d5838886e712f421942ab879627120b1c1630bea1142152ce0b19da37fc6f988131c21058e0b1803f068d058e2fa8599055617547d6856702c60a942af83de823f13cc08f822f03ae09c2123c1e507d204ac123808706e5114e2f285e70a69015e1a6871100ae041422381e91b8d10ce229839b1abe41fc219464b835201cc38582f71a5e34ea0afc0c31e9e057c3a344bd88a60e6c37384bc882b432420884151de1192604a800c8c7b004c00645fd9f02133c2fe91228c77266405a8a3a8c731cbc4a584550199096e000825a8097004402546338c0211ea314c0010c4f26ec01745ab873e11340f7433388da00b2196c32d15f60ccc51a4545893a0e42152c01d054a2e3a283c5450a0d078e2d581e28c4713142d986230cf5176e39e89ca8b1b1b9c37786d6811f023c164420384060eb2022c377058a166c022458b838a176a054c0a907dd005e159801688bf033422f4123824605322c2c58d0b0a3bec2c58ef88b0b160c2c28efc8c4b096c06c83b682a7054c163461d8a5a115a196c32f065a297a2f0c0011ca515162a285e1176d1586000856104a10e662f8839889bf31fc6a84471803a11c426f42439a9e090c71444d98e2e18420d9c5e70bca13640d9461983ca429230bd0211f85184635f860c89ff13fc21a45fd8dea0a022c8d0b10b222caa2ddc4170331144e28a8513134916b649c89330a2224f20fcc0df03f10f862ae822c877b105c1de402d87c200b45228a5d0a0a29522d3d10f03da2fa22c8d0b114be144c5a1457b813239ca053c0a709ad15262a4869287a70f4c40383468aef04b426645339d863afc75985bb1a110d2e2548c4483670d2c0d941398bca04e21f0c57b07c10d0612b83408a0306dc2d6448d8e0e1232226c1c90899062e372818a837b15dc0de44f78aee14ca0d9c711036504e60e38138894f071c2c8426587620992249c1cb0c21081e27b8206840308043044039838a00e2234c349094d0ca623483290a01098e2d3822a849f098c249824e825b06340ca812c82eb05d42fc437b86f617545f445fb861e170600080fe80b301642e045f999fa05cc73b40198cf6063c00c426384c6093a2fbc37309931324140451d8dca14722f1c3cf07b20184760450794b6141c59e45e18a2613e452b45db826a0c7229ac5bd0a690c1618282dc85df0bd4177896e8b930f34803814e87c30f842e44385870a3312285c62b01ee142a217c72f100e10ba285c5870a163d9202cc17500b117661d5872f06c50d0e1a18ea88baf161c219419f882e067a2e7c16908fd109e03083cb084d17362d986248b7f)))) (q (q (ReplayFast.packedGroup 6 0xd3c01b8a391fb2291c07a82eb148a288c2258679080a0c8c4ba4037945e02941378a2f1266000409480f5148a00dc17a82eb141e288c6368679185a214420281d7143628f419180c1049900de00080f5148a19f401b843702960f5a052c08d141e029417a826f9fb2291a052c933011201bc31f826f147a0dcc84e839b148a1bd4555836d086e0b6c2eb842d014a11e41f8832685b724cc09484370886407c51e414b8002291c3858933035e0d5c3d486b501ea29141cd8eff147903d64998129000206dc341867f147a28e407a82db04de01bc0a5907719d10b6e17582db144509be0d7800101860fac1378f4f034e1b6c3a38a470f8e41cc17f43eb88861104522867f14710f4e0c184ec86970d2c3668bbc836b06d4808439780de0f5a0f8c1f100ad0e2e31f81290ede3e240a680610a8e15fa192c511153d0c3e25885bb08ad090e000824285731c5c265427b8dda19b41014267800a2ef202dc05b0869023e047815284cb0af42fd41318262133c0ca838e840f12ac25786d483f316b428988d7136d07d6817865483ab037c0fa41ab8c7e11820c8c227045a017c0fc4175880e1cca0acc4070dc103c620387fc819b02941cb40a9879a08b2047c061045501e60d58bcc802b156419281d51a49003e2e98417177a17a404f8599019a099420583cf002a003c215839b011e156c0c885e30b86194413d807915222c7417c89f4811f0f3c030863f0112113c0ac84bb011e0542007c0cd013e174c1e7801500c2099479185e90b320e7c31f83eb0c1e0fbc05485a3075e003c2ad8129040e099c0da84e70626122402b8174802b033404f85d304ca3c8c20b840b0bd2166400a9053011a03c430782b905af00047244267a0c21082078c08d013e174c1e78417081601bc1cf8bbd064210ac1cd826707e210f42e3833d037603c48774267803a0f9c328845704cd0ae600088c909f6085615c821501320bdc495891a84cb099400a864d0a61099600a864d0ba6105c04f83cf04ca033400a852d07ea10c416b8de907890b5e030863f07ce000a132c09f0ba6105c132835302260fd2132c5d3019a17a42cc8654819b027c1ec40158ba617cc2fa83eb0716138c00a809f0bd21664066908307a503362f885f50be61bd41e7878d078a3e2432a40158ba617cc1f5838b09c60b5c00a800f0c1e1bd420b85e9013e00042cc8265061e024425f827d01990c3e2f9800104ca17c42fa83fd045a07d402b830f15110e2e223863f0be21bbc2e985f307d602a4277837f0c1e1b9c2f480010b3223241fe84df0a9e0264342838a888f17cc2e980a90c7e17c437783eb09de0dfc617425d8ba618fc2f386d30d9e183400085f30be211841f582d7015211f45f4825d1dc6003c00a8611072213ec13283911f560d6c57f443d8a7e4452133c27b04cd105e2ca8fd68827102c2ca87170c7e19042b4440780022f721f0c4131b2d070e38e860682ff1154829414180e606a43f987f50eb21d240a0817f03850f062f385e50a050db60008036865309f42bf42cb935a2cda15fc45f215d015620b805484fb105c2034277882e09da136c4170ced08fe20b86328407105c10140a7882e029a11ec417059508de20b8556843b105c136421b882e08fa05ec4170179086620b847a8427105c10c419d882e067209cc4170271068e20b81a2841b105c10641cf882e073a036c41700d9081e20b879882b3105c0ac4205882e3e4a0fec933148e28f415f8a448193105c064411786522fe408b8b350a2a2cc20eac4970781070e0d4904c8357088c0b1415583562f120a2ce1f0826384a09bca1f205e2aca003c6ed000d048e3228657087104562af85e881e71c7411b40eb8762422464040938082024a02bc1fd01d6081401f81fb00ae03ac6418205007e07ec00980eb010603cc31f8123003a070a079c4170c7e05140a38109021e09dc13e40eb83f63a3c0fd8205007e119c075811501e6423423381fb040a004c09b81551c2237fc6768df304260ec465189ba81e7004c79690ff058225ec205811301e504560fd8205002643fc23381d5058225ec20581150aca166464f82bb182628ac103411583f604520eac1d503f60c0410241d588ce05541b640eb88ce0adc15a8a17040a07ec15b803f08ce03ac651897b081626ec31d40eb83f6081401f81d5040a07ec15b840b08ce25ec009808321fe00fc31f8599193e43e4304902f1a2203cc83c84bb096e03ac887880f004a0abc3df8523040e007c11e420593e6081410e89c6840b086c4f98c89040a271a10dc9f30436271a1e2d1231f023f9a00bc01706790f0624a8d2a842f105c10b43b58da62c12079c0f3153a2b6481e8ac2874f16946ad43998102021c1f940cd92f603321acc359074e24721acc3c113f90d260fd8c3f03f90ce604080870049088624d81be80ef1a141108b4a80eb07ec4f7807500ee246a192c5590b8a125c79a430f928e10f4545409380c20f24049416b838a05aa008c01108e10c0e339862c84bb15f412e420988aa082214ec0410d0107de2fa864c83e307dc2b781c70ac613240f8418b8df2062a07ec1c501f9098e12b85f68397072c285425d8ade141211fc711060508de0db8c92842f09dc11f4199993e18fc38886d50c8615c20bac12107f905c60ba85f902e2340a0c4cdfd1c3a085c6a5409f8b2e) (q (ReplayFast.packedGroup 6 0x3ae22f809081bb1b1c03240398abe00e2066c3c10629031e116818107a903060b88006817b0a440b38c8f087208e48314097812e08b2059cf4101d502be73086851cb902967c583af0b6613e2043c71d0c7e11642938d5c80e71dac12140718aea1242036c00501c60d940cc4037805a0e7c2c44007877200dc0038a22806f00dc517806d05e206e2003c007006e28bc03680011e2a07fc159897a800f24cc01b8a2f00da01c400389c121ea19fc1908a4506ba05e45248a290d3a182c51f81130369001e03881d7006e28bc38f806d000e2904331800105f2283c7ea87f91e2a2e5c19d8a450d46286c5148a490e12031c51e4071926600dc517871f000e29040008a39138a01c44e0811d035201cc0af8a3d1faa17cc265860d13f215744dd4071825200de036889900021c2c17582f705ea288c4e08a0f024e24cc01b8a45036e091c50d8071080a0a7c3768f2d03ae07ac04387790f461df419084f3063609dc1cc810f0891021e49981770d0628f2038c933048e286c0608037148a06bc036870b069e000451483231e921e8c3bc879b00e2075c118827080e31c740db8127000e226481782dd02561bb437a82970d22290c07980bd068e021c04082fb02d20334012403780da24cc0d781270e1622641238a1b018201c451c8fb7006e10dc2218a3d0be602942298604814b0004524850f069900de1a78001006e1532038c0c1069e000422590ed006f25d43f7832106461de408f400780da00dc517800705ee02944e04007800e28e40388a45006e28bc00083b3126501c638e8933000e28e40368037145e03d44e080010c96110479f8a3c806f24cc01b8fd5148900de003806d00e200dc5118a3900021c2487f81b1089643b486d89c10fea061c03982f90e92036c50780c107d2286a038c0371446001c51c806d000201c45228709089643b40a087dd138101c601b8361144500de0038037138204a40038037138224cc51c806d000203d41758241148900de51c806d05e2046c01b8a4500e21c2c0d0407180da24cc178811b006e29140008b2d034100de036870917fa24ca003c06d000224cc0038a4500e228bc01b89c1070e110c51e8851144624cc0038a4500e228bc0368001006e27041c38443147a0e6c67787a70eb210dc1cb814280e301b40038a450e1224cc38f807121fe27043518a3d08863bfc3f78779015e2ae451140af80021fe46368803143501c60038a45126601b433e8001141e43fc4e0807103fa11541cd8d21102a286c0ca80af1ed6288a057c2f90cca050c08d81d905b1001e799806d000228bc01b8bbb0e16270417b83570f4e1d64078800717c60554511400792660dcc51e80c3145e01b401b89c105ee00043858555030e060c5dd83570f461de43d487cf0f560cfc44b889b0726001c09f81f7143617b4412828d084602bc05981d7045e08c41ed80ad0a7e03741728a230cca046c0ed815902ea1ca426d8160827f001c01b8012800f15540c28dab0306244c22c871d000228bc01b8bbb00da1c2c4e082f706ae1e8c3bc87a70f220dcc51e89331132001a078c555030a36ac0c1891308b21c740008a2f006e2eec036870b13820bdc1ab87a30ef21e9c3c88373147a24cc44c806f000f07dc1ec8a1b0bda209414681d7045e08c451480f10c36165c00340f180da0c7c18e829718f2288c7c082e506260aa424e8f7d090501b607881b901e204fc51e85f302fe291c078814b141e04fc51e85f300da24cc0d88a39089605741868aaf1491057610489330e2e00043f787f502821e6c3a482ed01b6288c060815d02f2286c34b8a2920360c8478a414b827e28f42f980f100da24cc0d88a470e2e000474090ff20a6292435189c1086e0c3451c87f500e61d2406d80c1143632140f384bf04f62e5c2d8413f81e224cc0368a470002110c0a5806f0412283c74090db027e08ac0c387ef03ae1de46038a1b072a1a2c8074209926601c40dcd0ff1381052e499806d088606c40008f4f0e921fd409fc06d126606c45238e81061a2922078c0f1027e28f42f990fb148d03c60368a2f0e1a24cc0a58a3921da1fec3d58001089625d41918a47113211a4078414b827e28f42f98a2f00da291c44c8001041211542ef84d114922ef41cf832f08c612fc7e58a430dda13d48508f51081504fe499806d088628bc38681b1148e15343fd87ab1d0203c61aa8a4880db291c522893301e228e46998a3d088201b44e080730186052c524813f03433f54517413f80da27040008707027e34ea0afc44102bd052e44c814b0a360c520a5c0f1147222640a585f30bde17c461784c30d1d052e1e0860481e3226422c814b126611647468a1b018215540dc8a2f122601b44e081a90e320004524848d01e21e8c29787790342139413941a1845e08c45148b6f02760acc205414b87c6080209fc2e9027e288a094d0ff145d01b6424871900023f6433f8683097e28e4376840b00da10ec4dd40f181e22904000855508b2244c38e8933034206e427a851f145e290c19f8707065e0a1434d8b6d0f461e942ef8819046618bc3068b630bd60d1452340f19e66155422c89130e3a24cc517818509ea147c142833f0e0e0cbc52187a90f461e9434d87a110321aec317812909ca03c2094cd6d148e13d432f8665099e288c22e84dd1e0228a2052c9330002) (ReplayFast.packedGroup 6 0x63c18940db898a0eac2f9821301b6187c08040db898a036c19e41719c02383429e8dfe826b089c09a416b89320b2a02dcadb00b6409a0aec15d0c7e165c228855d00820f240b580851f56099c00281ab16b20e7c82982c30622005a0b5c15d08a2157486980410b2e004c0ba8083206605ac1a4817101ba2d620b5c4510aba000472483c9008205d440a80870241057656d8450823b117c64a411786ee422c116409d86660272076c0ed09723eba050c117095a167c0008f4b21863a3c88683b100160fe40028b590141045e2568e8f02ce1822087c35f08b504265ac805b800a0032022c40b21ea011402d82b502be2dbc2958117049d016e87a815f0c7e0e6418b4045835e18fc040810f02ba042404690f5007a06a4162804503a605ac2c685e5031617cc2c380ad00b605a436182110ed604720d7c7110dc643d40d4831902bd06a615a826a8343043c07340f9852203e40b74199810e14b20cbc59716b240320c9c5d50bba1fb41c7418b88b60fdc1be8e48814f15bc0f680a6830b175410b41838c0239220bfc1e1022903f61cf8b5905220fcc07e417d8c0639220bdc061040500ee7108d4b1c2600ec70b40ab814602ac21a417985c20cf20bbc0011b86094c70d4135800204d20bac18f030e039c1064101820203420b9c1bd059902762878517013905c60fd81f082c315b41e1413580ae25ec13a4129804a079c2b341079c5a33c47188d93037e37d2070c0e10459029e2b980a680430f24094401180420042081c1c7026902fe05f836a81ff000418440eb8bfa1332072c6ed03150386039817a81b70a7c16f40c78c4a0efa053c563073901e60e480a680b718fc1c7805b086a180c1364077a22a27141a34071832a061c03c80e680bb246c024c0b5000d00ae0438d5c80531c7422c90c70232025402e8fcd09562b32005c0510c12002c0148f4100920b4c15f400b80523d04038800100924434020908b0ac6166c4bd82c9059a03ac4d18321052e01bc21b800101ce43fc57781af00561ea43d1874b0f363d3c06d854b162605f455f85ff04f20a0c806800b045e0c1c570402b80021df44ca8707164e1074595402980020f341e38049095a011c24380771eaa41f4251801b0772393c7288e53193233cc0148e3701c200ac0b9810280ef0f34038800112f601dc0a7817080ef00044bd83cd009212b424383c700a2129425583b91c9e39447298c991cae395471b858300ee184c4048634809301c400080ff032e08b40248a9680e301c406383cd08163d540a780010302039207fc14f00020396116804901fd031e0288c731e8d027623b840880e30bf4205405180e2157400680c7020e01c431f86030c020f1c2ae8597045a0d1c256804704ce064c0b383df02c20e7c0f0817500020d9c2bb867b059e124c7208c991c6e37046fb8e4f013a00a402881c11cfe03943964175820e01c42ae822d095a3edc063800109461b7c4bd8171803627ea063c10700e20f1c2ae80c70019041e0388f410aba08b403885971e8213a42ae80010092053c07fc01b13a501d62e0800680e3165c038808700ea4434294407181fe00044bd807102e239245938099089605d458340ff80e23d541a5810700021b3c07f8006820f05dc0ba807106963c8c7aa863f000239242cb809f177a118423790530946041c3449045042905de0b88597221a22020bac1710be61834388809f1f1e0f2444040718c7e165c38b80710ad101d62cb838d0712443479183530952378403a838482e305fc0bc859702e20e2400282670b5505c60bf81790b2e05c4002817682e3165c0bc83b10002392404f8b5902e2370472082f302e905fe0bc8597039a12b40028b5902e105e674781790b2e17a42ea81ee82f33a3c4a4859702f2443422841798e22303402b820f01be201c81683d682ef0e44020822c82eb00040e690bd1c6d05c60008dc11a9e094c70c82bd081625ec4d14167800a027a0b0c39f0899057e148827e82bb09f40874033806a00cc6b541118b3618840d5410b8ba617a4365825c80b30164003407984ae044426b810b00f100263c28f5305a2082c3b9800903c5056637a86230869016e030805a82ab00fc021814e829711ac073412b87da446206ec6c101b9049e0958e5081f70ee41da80cd1d0203ba066c1270da6071436486c30d9a179c2f2800501f61184290879d060607440664127824e1b4c0e2845281ef03dc164407593de01d433589d2828700b4127414183aa015a09fc609181a13ac277818f1efe164a095c41115260c945504129a21a158c88a40c19d220302043c1290abe021a094c9130aaa04a4000897b030a060c22c835308163f5431f86d30402323c5158dfd0cce03ba094c595010e116438986cd0a9d047e7f384c5078903ce11282ef01e5047600083231c3503363958481058d01e613b85ae80e71c5c2fa863f1fee033440d811d0ada15942ba81e10ba2174c2ea85a10cda18e40ef818f030e1ce42058017063a0a4403984ad00f20f540ee802e80e71c5c7fb85f5103604742b6840f0baa392c2b285750b42061c39c863f019a063c2e8840b002e0c7414881fb03c219b42e9863903be321c11690c70686047c0de852f00e5047e31f82c306f611fc2978532823b18fc248411b8662097a07ac023071d03ce4a8898f05ce25ca078c40d0679))) (q (q (ReplayFast.packedGroup 6 0x5a421583e7033e0fa42534043807a004c0b6842f1f72051c81983d1016100b60088003003a008c010845521a62fb426c800f1e2a0e7c1d88b590bd2174c0b0838f031e162c148802d00022f34122818906a100b6046808b0706026a011c01108aa434c001863f001a157c11683d9045617a4023819722460584260401d80220074388869f003a1c4400180111fce18341e58346803b000c2f986bf1fce005e030834680070044043863f1fb20e841cd80030bce179410c823f0536060c04c812312f5000e008839b1fb2021c0078bbd000611bc2988017059a2ef43b28f15004605bc148801d07ca183c28c40238916054200ec16f0522185c1f240178022021c2988bbd0c7e166425685e90ba6054400a83e5008603b2001c017090e00445de839b07463f6404383b1001e18fc089801d004616642cb85950bc607ec78a81bb005a183c00182c504ee028c10f813300aa0b54258402d805a3aec466832c805b026420d8445074d008e008839b002e003c04383a1022600741d18fd916b209ac31f82c1056a3c5400180a5017a106c077857a803b00445de86030abe04541e5863d068e07845ac822d023e010c0868262802f00441cd8fd9010e003c00b8b7b003a43d40a7904507960f24296840101821a2402c401d80220e6c00b8b7b010e003c00e83cb053a14b42008074803b003c008855f0212005c043852d005a05da00bc01107460e84007863f212611b400b801d0abe04242f485d308fe06340c780eb068d00765de80870c7e0a7425b84b30b2a3d445ac807b0776173c2b5803f0585005e0a7904b0796434a008c00f0022003400b8ca3007a2f3416682871f61005e00b8011001a328c01e804b0656024c03086490c7e179c38885e5033a1a943a081cf046d005e0078011001a328c01e832b179a44541cf821b0599004600b807f0be600446368679003a0a3c0ba4011938a004200ec01700fe18640c9800f0c7e029c7c08f8b0c56007421c85d303960744135401d85423e04869812f0c7e16642ca9083009a008c19c82cd04fa0e3a00bc63f002e16dc4e283ab01a217cc2ea82190229005e31f8227045616641958011002e17541bc851d020a0f7a00bc0110456023c31f80170ada174c611801d21a603d4098401d844e005c7a0822b011e15b42808c230ba617442f280111fb2003c1958061007e166478a863f0c0610a403281590b9e14b400e83bd058212ca00ec8f1003a03e42474017802208ac19582270b32023c31f851d046e005c30185bb08720e9422d81a308e500760898044802f089c31f822b06560184606819d07bd00461158061044e0eb42b6856f002208ac03083ad0b660ea419582270b32180c7a084250b7e0e7c0d186a5000a000410e83fa802318fc10083de801f00440068093179a000400e801721a6392431e80c7097e43fc03b8057026a07d42a9800f0a8e29ac80a88c8801f16541a9863f001e2ef4090865d02960e3a03bc00d0b6e10647dc401d8022005c31f871109a21b3c0068bcd00c21844306820f026a415c0f94011802e18fc0628077010e0f24008871109a21b3c369800506fa1a8c724835b02d5004600b8077177a0044069801d18da3f64062808d0135034e31f871f0ad21664113401d802201dc1cf8017001e031403083af0d7e18e482981930039026e07783b8803b30341718226802301dc1cf8017001e031404583c900c2434c00883af0c720e3c06a80cb07050046062801721a6303403b800f011618fc00e8011052a026c2fa909f0b5e08d419e409b87360e7c1e4808700c2035405282b30562107a00ec077018a088c0708017177a003c04583c9010e01842378c0d0c7e026c00e80250afe03da00ec01d090614c42c0409b8a620f940a84077818a018400b832b20a601dc06980d9138a036c7ec8f810bb2434c04f8f890772096c04d40d980ee089a069c63f01ca084a03bc017018a0cac030863f0b32430c60690d3033a03c41cf8076818b034c00b90d3045a12fc15d814f1e820efc000801b018a27c2069c0170c7e0f642af810b01a60e841d1834721a608b4256804704ce042400882af025a098c10240d38abe005c1a3810b1fce0e3c39781952246434c151822c802f005c06980d9045627141e3866081b3180c1e591150dba05ea069c017086e0c84006806107960aac08c809501b2151c5bc805721fe253469983ff01fd005e069801707960032069c6030c02034c109817e81e304047c4808e81a73f64301863f0dda19d433c8671098a163c11f81150baa03c4116822b01d6063c0c3873101a503c633a863f047e04542ea86790dda01841e580d1044e023c13090ff0679005e0068061002e0dbc25f40178c0218fc03080951a2203642a390ff02aa00f41e980e701e2086c1598f8b0bb640542ca839f002d03c6300863f12f609d402b85b7047e03c2080c101098a180c0f081630292089a080c4c502c60e7c080416384260cac1a34101898a12fc31f81010c9200345e6838b1846061c1c7837f0269040611382bb181a023c1a390ff07a6058c611819301a5036e262863f0b6e01ac1d585f3042605d482980db00460e3c1bf822d065203c206dc4c5075617cc109810101b605d6301817e820301ac857822c81b70eac11685f30c1a30346149053098a084c06d846d07e21cbc1c791230326) (ReplayFast.packedGroup 6 0xa41e680088053005c2f081fb000601441d880390796000471b85a91c52013c00f85610bba088c14c82bb005101460288010806707ec0018b6b001d00ae000802b005e00cc2f88d3300a600ac7a0805480af0f54640802e80ab006411640539376308c67440438e3a010a024c049130501460468008809b166c7fc404b80064242022c00308c9010e0018ff6807f000c64f403d801208aa01dc003120100e622a8016806f43fc00940358c7e04a2019c003038500a614c82bd02ca00a42ce4031897a01f405c80bb05ea24ba016c003193e0502012c0090459008e00190f8803b000c0714015836242147a740098bc200741dc8011005a009400a8023000204d415782bb026a039c7ba85dd00063d042c28a170062007c08383810f5e395c6fb80091b2900b6012801500460ee4001825105763d04014c00104a2069412c82af005200b411083e10a1100b60008dfb04aa36da014c0010359009600e8015057a000c12880150052151c0128023077200442a9823b066a03cc05a83368053005415e8023044d009601180110006143200ac003002a00fc12540158006092c00890f504fe005400890f50772000c79e858d0049005631f80030602020464f8289002a0a42012c001065a09a4057402386d20092007cc61001d004600e80030052004401184148053000c87c8c29004a00fc00c83690a76132c02e871f02ae0ee2012c0031e850046001801909961c4401280110a61009e19080ef0c620a42012c0030046316a008c019012a000c265871f0e22005c1538023003a43e431f852d045242640978091002242bc01f81ed0cb6150c2e5864706c6043c21c40239e820472010c45b002d007600c80030571006600b80030e3a00640148ff708b23d04303811d044e06dc239806720ee053200cc4590e3a000c87c8607097e109c0298626802f000c304401587e61c52002c885013a3942001c017002a001421b8003079e021c1eb90d30032165c219804101420264000897b027a12bc251815d027e044415980dd16b2050a00cc005086e104a00bc015000a10dc00185f31f1e1834388809f079d00560028437000600542f98f8f0c1a1c4404f8628802b005400284371e46434c38e81e118aa192407d85410002000c313401587ee0012007cdff006a05c2002c00f05ae000c002845500b618a2008c6fd068d003e00285f30006003c21a80cf019618fc0d0863d001e0b5c00285f3000610d4067845502a6003c16b8603000a17cc0018435030e1cc40ca818f1296115431f8bbd073e06142af8039020601ec189815e801f174c08a400585ae005c2ae800f0022001478a82bb057a12ec00a8150800b004400b800f179a088c2af86030c02001400e863f179a088c01f82b7004a0b0415e80230042124400c40218baa0082012c1250baa131a011c223000618fc2f285030366006613283b8800b004400b800f179a088c2af855d0c06180400c80030c7e102c0118025000a06cc05f800105760abc1ad835905490096013855f0c06180408a85d10049009e205800112f618ea011c011002e003c5e682230c06007656688708023005c0078bcd0446157c30080190c7e00442f28503076a0ee406680ef12aa00ba008c6010abe180c0d186ed002e003c5e68223007e157400c863f022a2ef41cf8b590022174c00e8fd51e2a14c415d82bd055e107c20583050cf500762af86010c06068c376855d0772008c205802500020074657402596b200fc5e6863f010a0b8c07e827e8047157c5ac8115057a0adc010c0e902bd003e007855f002e157400c8003004618f4329865501c2008402f80fb004a000422d8091003a3f540138caf02e100962af863d0caa038407d8b59177a180430181a30dda037c02f80030c7e022c043853107720eec296853f02d2173c056849f1f7e18fc0778be306e205ca011c00f0c02157c30181a3002e157400c863f21fe00442f2850307721b342de813501ae0084046800107fe0f72008c0170c02157c30181a30dda006408a8bbd073e2d642e9802f000618fc0448083010e14dc29883bb0a5a193c0128169037a039c056400f8032005c008860300262b342af855d0c02000c31f845b0112020c00785d30c1e164c5bd8b5504fa04540cd86a509de09ac2dd82ad087d003e00990ff0002157c2ae86030c02000c31f800f0d6617940cd90650046035c064813904260414352830f047a0c8c01d402380ae01f2007c60300262b34000855f0c0218fc1cf8589001e015c093400f873e2d64009800f2059004601080010021008611386030c02174c71d8b7b022a1a9414781908023005c1138021010e022c02f81fb0abe157400c80030c7e41940088037000a04e41ad81508043006401740118066004200cc0190762005c0018adb076d006600b855d00060a2a00bc003002e0ec404b800c802f003400b8597045a12b400285e9000205f40f0863f0b2e08b42568005073e01ec7a08b5902ce099c0c0804700a2000c29c8545033215dc27b801905f5005e00b802e803b17a42e983fe802f000c1ea40119cb238e429e8e2a801f0dd41404003800600741cf800f1fce005c1d7400f802200745de839f0006021c007863f08aa2fb478a84d9181a434c0118021005a16642ca8135059a00f4021808d037625e430e8045071e11d42c340458c7e)) (q (ReplayFast.packedGroup 4 0x1c401381790289007e124815a800b009401c80110016006c039804b0076010c0118003003e015c01481e503d219841dc815b1f1201a40024029802208aa012c011001633a40174021845a0046005801b00e600ec00b8009079602341a0800101de00ca005c01b068201cc025803b0086005c001800b002200e41e680a904560084000802504520162012c4ad009a04aa010c0170036004434380a88023009402585f50076010c01e80211e82045c0f3900d015608b4020801100f200d41858d650599009600b83c71e82009200dc01700a2013c014822d000200ac011803f000612fc02980570b3e002c256804712f601543888045040e006a02cce0f0806380a02ac5911c66401c00dc5c90036248c05b89c8808f00a4116805300ae12b40058047009e0004015803f00063d54251907d029e006c71984eb00da1352029c023097e005c21b80510072013c014822b03ae08b4000800307260f1c891806b014a007c1498b13157e19bc6034051805208b4000802f1e8233a2027c029045a08ac00b804f016600ba027c0390c1e00040018e5504aa3702026c4370b3e013480384a90036014a026c60f009e006c028804d00a725ec4f689c9140e046c5014051896a43bc1328291057a37f2027c2b51eaa04ec4bd82910b220aec70d4029802e) (ReplayFast.packedGroup 3 0x580170022000c00483cd112a00140098009002e008c25f8083003600e41e583cd003201bc21b8001009200340038711003a012c61f802d026e003a006cb1113422c9c54a80c305ea0032003c0070002046c00a8a9905ea2caa00ac0070e4e13c40fc80151629006e00280368023000c00d82510022002c0028578802300141dc8011000a43fc31e401b8c1e00e4004800a802301f4018853505ea0122006c001164e069c4d0400b801a00160008003004a00e4002860f02ca006c0128039000a183c77a81e50042403c03183ed0022002c039804b0bea00ec0218023007e000c00f85b50a62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25518 : (runProg 6 (evenMask 217) (s25518,get4 s25518 0) p25518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h44 h72 h78 h86 h88 h90 h92 h102 h108 h116 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,Z5050,Z973,Z973⟩,⟨(R u6 Z1933 6),(R (R (R Z6473 u44 44) u92 92) u108 108),(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u120 Z2888 120),(R (R Z7503 u88 88) u92 92),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z175,Z4100,Z175,Z175⟩,⟨(R Z1179 u88 88),Z5263,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2133,(R (R Z6759 u44 44) u108 108),Z2133,Z2133⟩,⟨Z3080,(R Z7645 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R Z480 u26 26),Z4660,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1452,(R Z5755 u102 102),Z1452,Z1452⟩,⟨Z2354,(R (R (R Z7113 u44 44) u92 92) u108 108),Z2354,Z2354⟩,⟨Z3264,(R Z7779 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),(R Z4849 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,(R (R Z6152 u44 44) u108 108),Z1737,Z1737⟩,⟨Z2541,(R (R (R Z7284 u44 44) u108 108) u116 116),Z2541,Z2541⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R Z5116 u78 78),Z990,Z990⟩,⟨Z2002,Z6548,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z7521 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4164 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1264 90),Z5306,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2169,(R Z6818 u92 92),Z2169,Z2169⟩,⟨(R u127 Z3151 127),(R Z7684 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4747 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5807 u102 102),Z1500,Z1500⟩,⟨Z2377,Z7159,Z2377,Z2377⟩,⟨(R u127 Z3300 127),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z758,(R (R Z4872 u72 72) u102 102),Z758,Z758⟩,⟨Z1799,(R Z6222 u116 116),Z1799,Z1799⟩,⟨(R Z2593 u116 116),(R (R Z7348 u44 44) u108 108),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3984 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u86 86),(R (R Z5159 u78 78) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2037,(R (R Z6612 u44 44) u108 108),Z2037,Z2037⟩,⟨(R u90 Z2995 90),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4368,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1334 90),Z5484,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2212 u44 44),(R (R Z6864 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3208,Z7722,Z3208,Z3208⟩⟩,⟨⟨(R Z590 u44 44),(R Z4771 u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5868,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7197 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4912 u78 78) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1831,Z6320,Z1831,Z1831⟩,⟨Z2671,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2671,Z2671⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 (R u6 Z1092 6) 22),Z5211,(R u22 (R u6 Z1092 6) 22),(R u22 (R u6 Z1092 6) 22)⟩,⟨Z2086,(R (R Z6686 u44 44) u108 108),Z2086,Z2086⟩,⟨(R u63 Z3023 63),(R Z7566 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4572,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),(R Z5678 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2321,(R Z7068 u88 88),Z2321,Z2321⟩,⟨(R u63 Z3247 63),Z7750,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z643,(R Z4806 u72 72),Z643,Z643⟩,⟨(R (R Z1657 u88 88) u92 92),Z5992,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R (R Z7243 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨Z940,(R Z4982 u102 102),Z940,Z940⟩,⟨Z1894,(R Z6398 u88 88),Z1894,Z1894⟩,⟨(R u22 Z2773 22),Z7446,(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,(R Z5058 u78 78),Z978,Z978⟩,⟨(R u6 Z1937 6),(R (R Z6482 u92 92) u116 116),(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R (R (R (R Z7507 u44 44) u88 88) u92 92) u108 108),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨Z182,(R Z4132 u78 78),Z182,Z182⟩,⟨(R u22 Z1184 22),(R Z5268 u102 102),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2141,(R Z6776 u116 116),Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R Z7651 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z488 90),Z4680,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1469,(R Z5760 u102 102),Z1469,Z1469⟩,⟨Z2358,(R (R Z7123 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u63 Z3270 63),(R (R Z7798 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4853 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1759 u102 102),Z6184,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2545 49),Z7296,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3873,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5129 u78 78) u102 102),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2010,(R Z6558 u116 116),Z2010,Z2010⟩,⟨(R u113 Z2956 113),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4188 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,Z5443,Z1274,Z1274⟩,⟨Z2179,(R (R Z6834 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u127 Z3162 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4753 u72 72) u78 78),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1509 22),(R Z5813 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z7165 u44 44) u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3321,(R (R Z7835 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z763 15),(R Z4881 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,(R (R Z6274 u44 44) u108 108),Z1813,Z1813⟩,⟨(R u49 Z2597 49),(R (R Z7357 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3618⟩⟩,⟨⟨⟨Z88,(R Z4001 u72 72),Z88,Z88⟩,⟨(R u22 (R u6 Z1079 6) 22),(R (R Z5164 u78 78) u102 102),(R u22 (R u6 Z1079 6) 22),(R u22 (R u6 Z1079 6) 22)⟩,⟨Z2045,(R (R Z6634 u44 44) u108 108),Z2045,Z2045⟩,⟨Z3002,(R (R (R Z7547 u44 44) u88 88) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),Z4440,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5599 u102 102),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2235,Z6873,Z2235,Z2235⟩,⟨Z3217,(R (R Z7726 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4775 u72 72) u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5934 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2477 u44 44),(R (R Z7203 u88 88) u92 92),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4919 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,(R Z6338 u116 116),Z1848,Z1848⟩,⟨(R u49 Z2706 49),(R Z7410 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4046 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 (R u6 Z1096 6) 22),Z5236,(R u22 (R u6 Z1096 6) 22),(R u22 (R u6 Z1096 6) 22)⟩,⟨Z2108,(R Z6702 u116 116),Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4600 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,(R Z5718 u102 102),Z1400,Z1400⟩,⟨Z2339,(R Z7079 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3251 127),Z7755,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4811 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6012 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),(R (R Z7252 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3467⟩,⟨⟨Z950,(R Z5003 u102 102),Z950,Z950⟩,⟨Z1913,Z6412,Z1913,Z1913⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7471 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R Z5069 u78 78),Z982,Z982⟩,⟨(R u6 Z1942 6),Z6504,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2912,(R (R Z7511 u88 88) u92 92),Z2912,Z2912⟩⟩,⟨⟨(R Z189 u72 72),(R Z4146 u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 Z1194 22),(R Z5278 u102 102),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2145,(R (R Z6788 u44 44) u108 108),Z2145,Z2145⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z7663 u92 92),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z500,(R Z4734 u72 72),Z500,Z500⟩,⟨Z1481,(R Z5792 u102 102),Z1481,Z1481⟩,⟨Z2362,Z7133,Z2362,Z2362⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7804,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4858 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u102 102),Z6202,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2550 49),(R Z7309 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3881,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u22 Z1025 22),(R Z5141 u78 78),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2027,Z6578,Z2027,Z2027⟩,⟨Z2976,(R Z7530 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u6 Z256 6),Z4320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u90 Z1320 90),(R Z5455 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2183 u108 108),Z6842,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3166 127),Z7706,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4758 u72 72) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z5843,Z1516,Z1516⟩,⟨(R (R Z2400 u78 78) u102 102),(R (R Z7183 u44 44) u108 108),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3326,(R (R (R Z7843 u44 44) u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),(R Z4896 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1818,Z6300,Z1818,Z1818⟩,⟨(R u113 Z2633 113),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4006 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1083 22),(R Z5178 u78 78),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2056 u56 56),Z6660,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u90 Z3006 90),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4484,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z5615,Z1343,Z1343⟩,⟨(R Z2240 u108 108),(R (R Z6877 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3222,(R (R Z7736 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4782 u72 72),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1617,(R Z5974 u88 88),Z1617,Z1617⟩,⟨(R Z2503 u108 108),(R (R Z7212 u88 88) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3417⟩,⟨⟨(R u90 Z904 90),Z4927,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1866 u108 108),(R Z6360 u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2731 113),(R Z7430 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3690⟩⟩,⟨⟨⟨Z158,Z4072,Z158,Z158⟩,⟨Z1150,Z5243,Z1150,Z1150⟩,⟨Z2113,Z6742,Z2113,Z2113⟩,⟨(R u127 Z3056 127),(R Z7633 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4619 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,Z5728,Z1404,Z1404⟩,⟨Z2345,(R Z7085 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u6 Z688 6),(R Z4834 u72 72),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6028,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),(R (R Z7260 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3495⟩,⟨⟨Z964,Z5019,Z964,Z964⟩,⟨(R Z1922 u102 102),(R (R Z6432 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z7482 u44 44) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R Z5091 u78 78),Z986,Z986⟩,⟨Z1978,(R Z6522 u116 116),Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,(R (R Z4154 u78 78) u102 102),Z194,Z194⟩,⟨(R Z1256 u26 26),(R Z5284 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2155,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2155,Z2155⟩,⟨(R u63 Z3126 63),(R (R (R Z7678 u44 44) u92 92) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z512,(R Z4740 u72 72),Z512,Z512⟩,⟨Z1495,(R Z5797 u102 102),Z1495,Z1495⟩,⟨Z2366,Z7150,Z2366,Z2366⟩,⟨(R u127 Z3296 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4866 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,(R (R Z6214 u44 44) u108 108),Z1789,Z1789⟩,⟨(R u113 Z2574 113),(R Z7319 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1069,(R (R Z5148 u78 78) u102 102),Z1069,Z1069⟩,⟨Z2031,(R Z6590 u116 116),Z2031,Z2031⟩,⟨(R Z2990 u26 26),(R Z7535 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u22 (R u6 Z263 6) 22),(R Z4336 u102 102),(R u22 (R u6 Z263 6) 22),(R u22 (R u6 Z263 6) 22)⟩,⟨(R u90 Z1324 90),Z5460,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2187,Z6847,Z2187,Z2187⟩,⟨Z3199,Z7711,Z3199,Z3199⟩⟩,⟨⟨Z568,(R (R Z4764 u72 72) u78 78),Z568,Z568⟩,⟨(R u90 Z1533 90),Z5849,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7191,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3341,(R (R (R Z7847 u44 44) u108 108) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z794 79),(R Z4903 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1824,Z6310,Z1824,Z1824⟩,⟨(R Z2645 u116 116),(R (R Z7399 u88 88) u92 92),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4016 u72 72) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 (R u6 Z1088 6) 22),(R Z5186 u78 78),(R u22 (R u6 Z1088 6) 22),(R u22 (R u6 Z1088 6) 22)⟩,⟨(R u120 Z2073 120),(R (R Z6676 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u90 Z3010 90),(R (R Z7561 u88 88) u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u6 Z369 6),(R Z4556 u102 102),(R u6 Z369 6),(R u6 Z369 6)⟩,⟨Z1366,Z5636,Z1366,Z1366⟩,⟨Z2303,Z7058,Z2303,Z2303⟩,⟨Z3226,Z7744,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z620 15),(R Z4802 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5982 u92 92),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2511 49),(R Z7229 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3434⟩,⟨⟨Z922,Z4955,Z922,Z922⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6380 u88 88),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2739 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3716⟩⟩,⟨⟨⟨Z163,(R Z4088 u102 102),Z163,Z163⟩,⟨Z1167,Z5258,Z1167,Z1167⟩,⟨Z2122,Z6748,Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R (R Z7640 u92 92) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,Z4632,Z455,Z455⟩,⟨Z1414,Z5741,Z1414,Z1414⟩,⟨Z2350,(R Z7093 u88 88),Z2350,Z2350⟩,⟨(R u127 Z3259 127),(R Z7766 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4840 u72 72) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1733,Z6126,Z1733,Z1733⟩,⟨(R u113 Z2536 113),Z7270,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3536⟩,⟨⟨Z969,(R Z5025 u102 102),Z969,Z969⟩,⟨(R u6 Z1928 6),(R Z6454 u92 92),(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨(R u127 Z2847 127),(R (R Z7498 u88 88) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,Z5052,Z974,Z974⟩,⟨(R u6 Z1934 6),(R (R (R Z6474 u44 44) u92 92) u108 108),(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u120 Z2899 120),(R (R Z7504 u88 88) u92 92),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z176,Z4108,Z176,Z176⟩,⟨(R Z1180 u88 88),Z5264,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2134,(R Z6761 u116 116),Z2134,Z2134⟩,⟨Z3082,(R (R (R Z7647 u44 44) u92 92) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z481,Z4668,Z481,Z481⟩,⟨Z1453,(R Z5756 u102 102),Z1453,Z1453⟩,⟨Z2355,(R Z7114 u92 92),Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R (R Z7782 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4850 u72 72) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1753,(R Z6158 u116 116),Z1753,Z1753⟩,⟨(R u49 Z2542 49),(R (R Z7285 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,(R (R Z5118 u78 78) u102 102),Z999,Z999⟩,⟨Z2003,(R (R Z6550 u44 44) u108 108),Z2003,Z2003⟩,⟨(R u113 Z2952 113),(R Z7522 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4168 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1265 90),Z5309,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2170,(R (R (R Z6824 u44 44) u92 92) u108 108),Z2170,Z2170⟩,⟨(R u127 Z3152 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4749 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1502 22),(R Z5809 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2380,Z7162,Z2380,Z2380⟩,⟨Z3317,(R (R Z7826 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4874 u72 72) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,Z6232,Z1800,Z1800⟩,⟨Z2594,(R Z7350 u116 116),Z2594,Z2594⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3990 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R (R Z5160 u78 78) u102 102),Z1075,Z1075⟩,⟨Z2039,Z6616,Z2039,Z2039⟩,⟨Z2997,(R Z7542 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z309 15),Z4428,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5492,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R Z2214 u44 44),(R Z6866 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3211,(R (R Z7723 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z591 u44 44),(R Z4772 u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5871,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7198,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,Z6328,Z1834,Z1834⟩,⟨(R Z2672 u56 56),(R Z7407 u88 88),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 (R u6 Z1093 6) 22),Z5212,(R u22 (R u6 Z1093 6) 22),(R u22 (R u6 Z1093 6) 22)⟩,⟨Z2087,(R (R Z6688 u44 44) u108 108),Z2087,Z2087⟩,⟨(R u63 Z3024 63),(R (R (R Z7573 u44 44) u92 92) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4576,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1392 u92 92),(R Z5708 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2326,(R Z7070 u92 92),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7751 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4807 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨(R u113 Z2525 113),Z7244,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3460⟩,⟨⟨Z941,Z4989,Z941,Z941⟩,⟨Z1896,(R Z6400 u88 88),Z1896,Z1896⟩,⟨(R Z2774 u56 56),Z7454,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R Z5060 u78 78),Z979,Z979⟩,⟨Z1938,Z6494,Z1938,Z1938⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R Z7508 u88 88) u92 92),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z183,(R Z4140 u78 78),Z183,Z183⟩,⟨(R u22 Z1185 22),Z5269,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2142,(R Z6779 u88 88),Z2142,Z2142⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7655 u44 44) u92 92) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z489,Z4696,Z489,Z489⟩,⟨Z1470,Z5764,Z1470,Z1470⟩,⟨Z2359,Z7127,Z2359,Z2359⟩,⟨(R u63 Z3271 63),Z7799,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4854 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1760 u102 102),Z6192,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2546 49),(R (R Z7302 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z5136 u78 78),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2016,Z6562,Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R Z7527 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4216,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,Z5450,Z1280,Z1280⟩,⟨Z2180,Z6837,Z2180,Z2180⟩,⟨(R u127 Z3163 127),Z7695,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4755 u72 72) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R Z5816 u102 102),Z1510,Z1510⟩,⟨(R Z2397 u78 78),(R (R Z7166 u44 44) u108 108),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3322,(R (R Z7836 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z764 15),(R Z4882 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1814,(R (R Z6276 u44 44) u108 108),Z1814,Z1814⟩,⟨(R u49 Z2598 49),Z7361,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4002 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1080 22),(R Z5173 u78 78),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2048,(R (R Z6636 u44 44) u108 108),Z2048,Z2048⟩,⟨Z3003,(R (R Z7549 u88 88) u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),Z4456,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1339 90),Z5601,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2236 u108 108),(R (R Z6874 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3218,(R Z7730 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R Z613 u108 108),(R Z4776 u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5958,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2478,(R Z7204 u88 88),Z2478,Z2478⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4920 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1851,(R Z6350 u88 88),Z1851,Z1851⟩,⟨(R u49 Z2707 49),(R (R Z7418 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4048 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z5237,Z1129,Z1129⟩,⟨Z2109,(R Z6706 u116 116),Z2109,Z2109⟩,⟨(R u127 Z3049 127),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4604 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5720 u102 102),Z1401,Z1401⟩,⟨Z2342,Z7081,Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z7758,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4812 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6018 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),Z7253,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3488⟩,⟨⟨Z951,Z5008,Z951,Z951⟩,⟨(R Z1918 u102 102),Z6426,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R (R Z7474 u44 44) u108 108),Z2806,Z2806⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R Z5071 u78 78),Z983,Z983⟩,⟨(R u6 Z1943 6),Z6512,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u49 Z2920 49),(R Z7512 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4148 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u22 Z1196 22),(R Z5280 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2146,Z6789,Z2146,Z2146⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z7665 u92 92),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4736 u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1482,(R Z5794 u102 102),Z1482,Z1482⟩,⟨Z2363,Z7136,Z2363,Z2363⟩,⟨(R u127 Z3293 127),Z7806,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4859 u72 72) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,⟨(R u49 Z2551 49),(R Z7310 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3882,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u22 Z1027 22),(R Z5144 u78 78),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2028,(R (R Z6582 u44 44) u108 108),Z2028,Z2028⟩,⟨Z2977,(R Z7532 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u22 (R u6 Z259 6) 22),Z4328,(R u22 (R u6 Z259 6) 22),(R u22 (R u6 Z259 6) 22)⟩,⟨(R u90 Z1321 90),Z5456,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2184 u108 108),(R (R Z6843 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3177,(R (R Z7707 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4759 u72 72) u78 78) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1520 22),Z5845,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2401,(R Z7185 u116 116),Z2401,Z2401⟩,⟨Z3327,(R (R Z7844 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z768 15),(R Z4897 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1819,Z6305,Z1819,Z1819⟩,⟨(R u113 Z2634 113),(R (R Z7390 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4008 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 (R u6 Z1084 6) 22),(R Z5179 u78 78),(R u22 (R u6 Z1084 6) 22),(R u22 (R u6 Z1084 6) 22)⟩,⟨Z2061,Z6668,Z2061,Z2061⟩,⟨(R u90 Z3007 90),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z360,(R Z4520 u102 102),Z360,Z360⟩,⟨Z1349,(R Z5618 u102 102),Z1349,Z1349⟩,⟨Z2241,(R (R Z7048 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3223,(R Z7738 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4783 u72 72),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1629,(R Z5976 u88 88),Z1629,Z1629⟩,⟨Z2504,(R Z7213 u88 88),Z2504,Z2504⟩,Z3418⟩,⟨⟨(R u90 Z905 90),(R Z4928 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1867 u116 116),(R Z6362 u88 88),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2732 113),Z7434,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3697⟩⟩,⟨⟨⟨Z159,Z4080,Z159,Z159⟩,⟨Z1153,Z5245,Z1153,Z1153⟩,⟨Z2115,(R (R Z6743 u44 44) u108 108),Z2115,Z2115⟩,⟨(R u127 Z3057 127),(R Z7636 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4620 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,Z5730,Z1411,Z1411⟩,⟨Z2347,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R Z7762 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u6 Z689 6),(R Z4836 u72 72),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),Z7263,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3496⟩,⟨⟨Z965,(R Z5021 u102 102),Z965,Z965⟩,⟨Z1923,(R Z6438 u116 116),Z1923,Z1923⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z7489 u88 88) u92 92),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z987,(R (R Z5093 u78 78) u102 102),Z987,Z987⟩,⟨Z1983,Z6532,Z1983,Z1983⟩,⟨(R u113 Z2940 113),(R Z7518 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u6 (R u1 Z200 1) 6),(R (R Z4155 u78 78) u102 102),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R Z1259 u26 26),Z5288,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2156,(R (R Z6803 u88 88) u116 116),Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R (R (R (R Z7679 u44 44) u92 92) u108 108) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4742 u72 72) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,(R Z5798 u102 102),Z1496,Z1496⟩,⟨Z2367,(R (R Z7153 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u127 Z3297 127),Z7814,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4868 u72 72) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,(R (R Z6215 u44 44) u108 108),Z1796,Z1796⟩,⟨(R u113 Z2575 113),(R Z7320 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u86 86),(R Z5155 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2032,Z6598,Z2032,Z2032⟩,⟨(R Z2991 u26 26),(R (R Z7536 u88 88) u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u22 (R u6 Z267 6) 22),Z4340,(R u22 (R u6 Z267 6) 22),(R u22 (R u6 Z267 6) 22)⟩,⟨(R u90 Z1331 90),Z5462,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2188 u108 108),Z6849,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3200,(R (R Z7713 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z579,(R (R Z4766 u72 72) u78 78),Z579,Z579⟩,⟨(R u90 Z1539 90),Z5853,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7192,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,(R (R Z7848 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z4906 u78 78),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1825,Z6312,Z1825,Z1825⟩,⟨(R Z2668 u56 56),(R Z7400 u88 88),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4020 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1089 22),(R Z5188 u78 78),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R (R Z6678 u44 44) u108 108) u116 116),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u90 Z3011 90),(R Z7562 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z378,Z4560,Z378,Z378⟩,⟨Z1382,(R Z5654 u102 102),Z1382,Z1382⟩,⟨Z2315,Z7062,Z2315,Z2315⟩,⟨(R u63 Z3234 63),Z7746,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4803 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5986,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2514 49),(R (R (R Z7233 u44 44) u92 92) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3437⟩,⟨⟨Z934,Z4979,Z934,Z934⟩,⟨Z1871,(R (R (R Z6382 u44 44) u88 88) u108 108),Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z7440,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3718⟩⟩,⟨⟨⟨Z164,Z4092,Z164,Z164⟩,⟨Z1168,(R Z5259 u102 102),Z1168,Z1168⟩,⟨Z2128,Z6749,Z2128,Z2128⟩,⟨Z3068,(R Z7641 u92 92),Z3068,Z3068⟩⟩,⟨⟨Z459,Z4636,Z459,Z459⟩,⟨(R Z1415 u26 26),Z5752,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2351,(R (R Z7102 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z7767 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4841 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1734,Z6130,Z1734,Z1734⟩,⟨(R u113 Z2537 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3542⟩,⟨⟨Z970,(R Z5027 u102 102),Z970,Z970⟩,⟨Z1929,(R Z6456 u92 92),Z1929,Z1929⟩,⟨(R u127 Z2849 127),(R Z7499 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z975,Z5053,Z975,Z975⟩,⟨Z1935,(R (R (R Z6475 u44 44) u92 92) u108 108),Z1935,Z1935⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z7505 u88 88) u92 92),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z177,Z4116,Z177,Z177⟩,⟨Z1181,Z5266,Z1181,Z1181⟩,⟨Z2135,Z6762,Z2135,Z2135⟩,⟨Z3086,(R Z7648 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R Z483 u26 26),Z4672,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1454,(R Z5757 u102 102),Z1454,Z1454⟩,⟨Z2356,(R Z7117 u92 92),Z2356,Z2356⟩,⟨(R u63 Z3267 63),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4851 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1754,Z6174,Z1754,Z1754⟩,⟨(R u49 Z2543 49),(R (R Z7286 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5125 u78 78),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2004,(R (R Z6552 u44 44) u108 108),Z2004,Z2004⟩,⟨(R u113 Z2953 113),(R Z7523 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4176 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1267 90),Z5432,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2171,(R (R Z6826 u92 92) u116 116),Z2171,Z2171⟩,⟨(R u127 Z3153 127),(R (R Z7686 u92 92) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4750 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1503,(R Z5810 u102 102),Z1503,Z1503⟩,⟨Z2386,(R (R Z7163 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3318,(R (R Z7833 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4875 u72 72) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,(R Z6245 u92 92),Z1808,Z1808⟩,⟨(R u49 Z2595 49),Z7351,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3992 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1077 22),(R (R Z5161 u78 78) u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2041,Z6622,Z2041,Z2041⟩,⟨(R u90 Z2998 90),(R Z7544 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z314 15),Z4432,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5505,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2229,(R (R Z6869 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3212,(R (R (R Z7724 u44 44) u108 108) u116 116),Z3212,Z3212⟩⟩,⟨⟨Z593,(R Z4773 u72 72),Z593,Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5886,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,(R Z7199 u116 116),Z2454,Z2454⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4916 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1837,(R (R Z6330 u44 44) u108 108),Z1837,Z1837⟩,⟨(R Z2673 u56 56),(R (R Z7408 u88 88) u116 116),(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1094 22),(R Z5213 u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2104,Z6696,Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R (R Z7583 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4592 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z5715,Z1393,Z1393⟩,⟨Z2328,Z7071,Z2328,Z2328⟩,⟨(R u127 Z3249 127),Z7752,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4808 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6008,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z7246,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3463⟩,⟨⟨Z948,Z4991,Z948,Z948⟩,⟨Z1911,Z6408,Z1911,Z1911⟩,⟨(R u120 Z2781 120),(R (R Z7456 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5062 u78 78),Z980,Z980⟩,⟨(R u6 Z1939 6),Z6496,(R u6 Z1939 6),(R u6 Z1939 6)⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R (R (R Z7509 u88 88) u92 92) u116 116),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨Z187,(R Z4142 u78 78),Z187,Z187⟩,⟨Z1190,Z5275,Z1190,Z1190⟩,⟨Z2143,Z6782,Z2143,Z2143⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7660 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u90 Z495 90),Z4720,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1471,Z5772,Z1471,Z1471⟩,⟨Z2360,Z7131,Z2360,Z2360⟩,⟨(R u63 Z3274 63),Z7801,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4855 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1761 u102 102),Z6194,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2547 49),(R Z7307 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z5137 u78 78),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2024,Z6564,Z2024,Z2024⟩,⟨Z2961,(R (R Z7528 u88 88) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R Z244 u70 70),(R Z4220 u102 102),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1287,Z5452,Z1287,Z1287⟩,⟨Z2181,Z6839,Z2181,Z2181⟩,⟨(R u127 Z3164 127),Z7696,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4756 u72 72) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1514 22),Z5821,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R Z2398 u78 78) u102 102),Z7169,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3323,Z7839,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z765 15),(R Z4887 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1815,(R Z6294 u88 88),Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R (R Z7378 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4003 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1081 22),(R Z5174 u78 78),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2051 u56 56),(R (R Z6654 u44 44) u108 108),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u90 Z3004 90),(R Z7550 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4464,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5606,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R Z2237 u108 108),(R (R (R Z6875 u44 44) u108 108) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3220,Z7732,Z3220,Z3220⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4777 u72 72),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5962,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2479 u44 44),(R Z7208 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3412⟩,⟨⟨Z864,Z4924,Z864,Z864⟩,⟨Z1857,(R (R Z6354 u88 88) u92 92),Z1857,Z1857⟩,⟨(R u49 Z2719 49),(R Z7423 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R Z4052 u78 78),Z139,Z139⟩,⟨Z1130,(R Z5238 u102 102),Z1130,Z1130⟩,⟨Z2110,Z6731,Z2110,Z2110⟩,⟨(R u127 Z3050 127),(R (R Z7625 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4608 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R Z5721 u102 102),Z1402,Z1402⟩,⟨Z2343,(R (R Z7083 u88 88) u92 92),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R (R Z7759 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4826 u72 72),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6022,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),Z7255,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3489⟩,⟨⟨Z952,Z5010,Z952,Z952⟩,⟨(R Z1919 u102 102),Z6428,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R Z5072 u78 78),Z984,Z984⟩,⟨(R u6 Z1944 6),(R (R Z6516 u44 44) u108 108),(R u6 Z1944 6),(R u6 Z1944 6)⟩,⟨(R u49 Z2921 49),(R Z7513 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4152 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1207 u56 56),(R Z5281 u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2153,(R (R Z6794 u88 88) u92 92),Z2153,Z2153⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z7668 u44 44) u92 92) u108 108),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4738 u72 72),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1491,(R Z5795 u102 102),Z1491,Z1491⟩,⟨Z2364,(R (R Z7147 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u127 Z3294 127),(R (R Z7808 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4860 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,Z6212,Z1770,Z1770⟩,⟨(R u113 Z2572 113),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3883,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1063,(R Z5146 u78 78),Z1063,Z1063⟩,⟨Z2029,(R (R Z6584 u44 44) u108 108),Z2029,Z2029⟩,⟨Z2986,(R Z7533 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u22 (R u6 Z261 6) 22),Z4332,(R u22 (R u6 Z261 6) 22),(R u22 (R u6 Z261 6) 22)⟩,⟨(R u90 Z1322 90),Z5457,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2185 u108 108),Z6844,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3182,Z7708,Z3182,Z3182⟩⟩,⟨⟨Z562,(R (R Z4760 u72 72) u78 78),Z562,Z562⟩,⟨(R u90 Z1527 90),Z5846,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7188 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3328,(R (R Z7845 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z790 79),(R Z4899 u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1821,Z6307,Z1821,Z1821⟩,⟨(R u113 Z2635 113),(R (R Z7391 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 (R u6 Z1086 6) 22),(R Z5183 u78 78),(R u22 (R u6 Z1086 6) 22),(R u22 (R u6 Z1086 6) 22)⟩,⟨(R u120 Z2062 120),Z6672,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3008,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u6 Z365 6),Z4540,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨Z1355,(R Z5620 u102 102),Z1355,Z1355⟩,⟨Z2295,(R Z7054 u88 88),Z2295,Z2295⟩,⟨Z3224,Z7741,Z3224,Z3224⟩⟩,⟨⟨Z618,(R Z4800 u72 72),Z618,Z618⟩,⟨Z1630,Z5978,Z1630,Z1630⟩,⟨(R Z2505 u108 108),(R Z7214 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3420⟩,⟨⟨(R Z913 u86 86),Z4930,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6366 u88 88),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2733 113),Z7436,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3703⟩⟩,⟨⟨⟨Z160,Z4084,Z160,Z160⟩,⟨Z1154,Z5247,Z1154,Z1154⟩,⟨Z2116,Z6744,Z2116,Z2116⟩,⟨(R u127 Z3061 127),(R (R (R Z7638 u44 44) u92 92) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4624,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,Z5736,Z1412,Z1412⟩,⟨Z2348,(R Z7091 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7764,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u6 Z691 6),(R Z4837 u72 72),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1712,Z6110,Z1712,Z1712⟩,⟨(R u113 Z2534 113),(R (R Z7267 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3498⟩,⟨⟨Z966,(R Z5022 u102 102),Z966,Z966⟩,⟨Z1925,Z6444,Z1925,Z1925⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z7491 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,(R Z5094 u78 78),Z988,Z988⟩,⟨Z1996,Z6534,Z1996,Z1996⟩,⟨(R u113 Z2943 113),(R (R Z7519 u88 88) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u6 (R u1 Z201 1) 6),(R (R Z4156 u78 78) u102 102),(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨(R Z1260 u26 26),Z5296,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2167,(R Z6804 u88 88),Z2167,Z2167⟩,⟨(R u63 Z3128 63),(R (R (R Z7680 u44 44) u92 92) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4744 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R Z5800 u102 102),Z1497,Z1497⟩,⟨Z2368,Z7154,Z2368,Z2368⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7817,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4869 u72 72) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1797,(R (R Z6216 u44 44) u108 108),Z1797,Z1797⟩,⟨(R u113 Z2576 113),(R Z7332 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3978 u72 72) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1071 u86 86),(R (R Z5157 u78 78) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2034,Z6608,Z2034,Z2034⟩,⟨Z2992,(R Z7539 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u6 Z269 6),Z4344,(R u6 Z269 6),(R u6 Z269 6)⟩,⟨(R u90 Z1332 90),Z5463,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2189,(R (R Z6851 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3201,Z7714,Z3201,Z3201⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4767 u72 72) u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1550 u78 78) u86 86),Z5864,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7193,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,(R Z7852 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,Z6314,Z1828,Z1828⟩,⟨(R Z2669 u56 56),(R Z7401 u88 88),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4024 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 (R u6 Z1090 6) 22),(R Z5189 u78 78),(R u22 (R u6 Z1090 6) 22),(R u22 (R u6 Z1090 6) 22)⟩,⟨Z2083,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2083,Z2083⟩,⟨Z3012,(R (R Z7564 u88 88) u116 116),Z3012,Z3012⟩⟩,⟨⟨Z406,Z4564,Z406,Z406⟩,⟨(R Z1388 u92 92),Z5661,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2318,(R (R Z7063 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u63 Z3237 63),Z7747,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4804 u72 72) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1655 u92 92),Z5988,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2515 49),(R (R Z7235 u92 92) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3445⟩,⟨⟨Z935,Z4980,Z935,Z935⟩,⟨Z1873,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1873,Z1873⟩,⟨(R u113 Z2745 113),(R Z7441 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩⟩,⟨⟨⟨Z165,Z4096,Z165,Z165⟩,⟨(R Z1176 u88 88),Z5260,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2130,(R Z6750 u88 88),Z2130,Z2130⟩,⟨Z3071,(R Z7643 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z463,Z4648,Z463,Z463⟩,⟨(R Z1416 u26 26),(R Z5753 u102 102),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2352,(R Z7107 u92 92),Z2352,Z2352⟩,⟨(R u127 Z3261 127),Z7768,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4845 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1735,Z6134,Z1735,Z1735⟩,⟨(R u113 Z2538 113),(R Z7275 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3543⟩,⟨⟨Z971,Z5040,Z971,Z971⟩,⟨Z1930,(R Z6458 u92 92),Z1930,Z1930⟩,⟨(R u127 Z2850 127),(R (R Z7501 u88 88) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z977,Z5056,Z977,Z977⟩,⟨Z1936,(R (R (R Z6476 u44 44) u92 92) u108 108),Z1936,Z1936⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R (R Z7506 u88 88) u92 92),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨Z181,(R Z4130 u78 78),Z181,Z181⟩,⟨(R u22 Z1183 22),Z5267,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2136,(R Z6767 u92 92),Z2136,Z2136⟩,⟨Z3089,(R Z7650 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R Z484 u26 26),Z4676,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1468,(R Z5759 u102 102),Z1468,Z1468⟩,⟨Z2357,Z7121,Z2357,Z2357⟩,⟨(R u63 Z3268 63),(R (R Z7789 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4852 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1758,(R Z6180 u88 88),Z1758,Z1758⟩,⟨(R u49 Z2544 49),(R Z7290 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3555⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z5127 u78 78),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2009,Z6556,Z2009,Z2009⟩,⟨(R u113 Z2955 113),(R Z7524 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4186 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1268 90),Z5439,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2172,(R Z6827 u92 92),Z2172,Z2172⟩,⟨(R u127 Z3154 127),Z7689,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4751 u72 72) u78 78),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1508 22),(R Z5812 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2395 u102 102),(R (R (R Z7164 u44 44) u108 108) u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3320,(R (R (R Z7834 u44 44) u108 108) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),(R Z4879 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1812,(R Z6247 u92 92),Z1812,Z1812⟩,⟨(R u49 Z2596 49),Z7356,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4000 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1078 22),(R (R Z5163 u78 78) u102 102),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2043,Z6624,Z2043,Z2043⟩,⟨(R u90 Z3001 90),(R Z7545 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4436 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5598,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2230,Z6870,Z2230,Z2230⟩,⟨Z3214,(R (R Z7725 u44 44) u108 108),Z3214,Z3214⟩⟩,⟨⟨Z602,(R Z4774 u72 72),Z602,Z602⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5898 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2475 u44 44),Z7201,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4917 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1845,Z6336,Z1845,Z1845⟩,⟨Z2700,(R Z7409 u88 88),Z2700,Z2700⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4044 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 (R u6 Z1095 6) 22),Z5220,(R u22 (R u6 Z1095 6) 22),(R u22 (R u6 Z1095 6) 22)⟩,⟨Z2107,Z6700,Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4596 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,(R Z5717 u102 102),Z1399,Z1399⟩,⟨Z2338,(R (R Z7077 u44 44) u108 108),Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R (R Z7754 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4809 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6010 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z7250,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨Z949,Z5002,Z949,Z949⟩,⟨Z1912,Z6410,Z1912,Z1912⟩,⟨(R u120 Z2790 120),(R (R Z7469 u44 44) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,(R (R Z5064 u78 78) u102 102),Z981,Z981⟩,⟨(R u6 Z1940 6),Z6498,(R u6 Z1940 6),(R u6 Z1940 6)⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R (R Z7510 u88 88) u92 92),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4144 u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u22 Z1193 22),(R Z5277 u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2144,Z6785,Z2144,Z2144⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R (R Z7662 u44 44) u92 92) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4733 u72 72) u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1478,(R Z5791 u102 102),Z1478,Z1478⟩,⟨Z2361,(R (R Z7132 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u127 Z3291 127),(R (R Z7803 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4857 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1762,Z6196,Z1762,Z1762⟩,⟨(R u49 Z2549 49),(R (R Z7308 u88 88) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5139 u78 78) u102 102),Z1023,Z1023⟩,⟨Z2025,Z6566,Z2025,Z2025⟩,⟨Z2965,(R Z7529 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u22 (R u6 Z250 6) 22),Z4224,(R u22 (R u6 Z250 6) 22),(R u22 (R u6 Z250 6) 22)⟩,⟨(R u90 Z1319 90),Z5454,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2182,Z6841,Z2182,Z2182⟩,⟨(R u127 Z3165 127),(R (R Z7700 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4757 u72 72) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1515 22),Z5833,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z7171 u116 116),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3324,(R Z7841 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),(R Z4888 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R Z6296 u88 88),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z7387,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4004 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 (R u6 Z1082 6) 22),(R Z5177 u78 78),(R u22 (R u6 Z1082 6) 22),(R u22 (R u6 Z1082 6) 22)⟩,⟨(R Z2053 u56 56),(R (R Z6656 u44 44) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3005,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z344 79),Z4476,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R Z5608 u102 102),Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R (R Z6876 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3221,Z7734,Z3221,Z3221⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4780 u72 72),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1606,Z5970,Z1606,Z1606⟩,⟨(R Z2501 u108 108),(R (R (R Z7210 u44 44) u88 88) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3413⟩,⟨⟨(R Z888 u26 26),Z4926,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6358 u88 88),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2727 113),(R (R (R Z7429 u44 44) u92 92) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,⟨Z1133,Z5240,Z1133,Z1133⟩,⟨Z2112,Z6738,Z2112,Z2112⟩,⟨(R u127 Z3051 127),(R (R Z7626 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4616 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5723 u102 102),Z1403,Z1403⟩,⟨Z2344,(R Z7084 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u6 Z680 6),(R Z4827 u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z7258,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩,⟨⟨Z961,(R Z5012 u102 102),Z961,Z961⟩,⟨(R Z1920 u102 102),(R (R Z6430 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z7481 u44 44) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R Z5089 u78 78),Z985,Z985⟩,⟨Z1977,Z6520,Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R Z7516 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4153 u78 78) u102 102),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1235,(R Z5283 u102 102),Z1235,Z1235⟩,⟨Z2154,(R Z6799 u88 88),Z2154,Z2154⟩,⟨Z3124,(R (R (R Z7673 u44 44) u92 92) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z507 u78 78),(R Z4739 u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1494,(R Z5796 u102 102),Z1494,Z1494⟩,⟨Z2365,Z7148,Z2365,Z2365⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z7810 u44 44) u108 108),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4864 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,(R (R Z6213 u44 44) u108 108),Z1788,Z1788⟩,⟨(R u113 Z2573 113),(R Z7318 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R Z5147 u78 78),Z1064,Z1064⟩,⟨Z2030,Z6586,Z2030,Z2030⟩,⟨(R Z2989 u26 26),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u6 Z262 6),(R Z4334 u102 102),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u90 Z1323 90),Z5458,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2186 u108 108),(R Z6845 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3194,Z7710,Z3194,Z3194⟩⟩,⟨⟨Z565,(R (R Z4761 u72 72) u78 78),Z565,Z565⟩,⟨Z1530,Z5848,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7190 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3333,(R (R (R Z7846 u44 44) u108 108) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z791 79),(R Z4900 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1822,Z6308,Z1822,Z1822⟩,⟨(R u113 Z2636 113),(R Z7398 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4014 u72 72) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1087 22),(R Z5185 u78 78),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u120 Z2064 120),(R (R Z6674 u44 44) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u90 Z3009 90),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u6 Z366 6),Z4548,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨Z1364,(R Z5623 u102 102),Z1364,Z1364⟩,⟨Z2300,(R Z7056 u92 92),Z2300,Z2300⟩,⟨Z3225,(R (R Z7743 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z619 15),(R Z4801 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1631,Z5980,Z1631,Z1631⟩,⟨(R u49 Z2509 49),(R (R Z7222 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3432⟩,⟨⟨Z917,Z4935,Z917,Z917⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6372 u88 88),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2738 113),Z7437,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3706⟩⟩,⟨⟨⟨Z161,(R Z4086 u102 102),Z161,Z161⟩,⟨Z1155,(R Z5249 u102 102),Z1155,Z1155⟩,⟨Z2121,Z6747,Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7639 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4628,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,Z5737,Z1413,Z1413⟩,⟨Z2349,(R (R Z7092 u88 88) u116 116),Z2349,Z2349⟩,⟨(R u127 Z3258 127),Z7765,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,(R Z4838 u72 72),Z694,Z694⟩,⟨Z1723,(R Z6114 u88 88),Z1723,Z1723⟩,⟨(R u113 Z2535 113),Z7268,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3500⟩,⟨⟨Z967,(R Z5024 u102 102),Z967,Z967⟩,⟨Z1926,Z6448,Z1926,Z1926⟩,⟨(R u127 Z2846 127),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R Z5098 u78 78),Z989,Z989⟩,⟨Z2001,Z6540,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z7520 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4160 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1262 90),Z5303,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2168,(R (R Z6813 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R (R (R Z7681 u44 44) u92 92) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4746 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,(R Z5801 u102 102),Z1499,Z1499⟩,⟨Z2375,(R (R Z7158 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R Z7823 u44 44) u108 108),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4871 u72 72) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,Z6220,Z1798,Z1798⟩,⟨(R u113 Z2577 113),(R (R (R Z7338 u44 44) u92 92) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3980 u72 72) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),(R (R Z5158 u78 78) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2035,(R (R Z6610 u44 44) u108 108),Z2035,Z2035⟩,⟨Z2994,(R Z7540 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z300,Z4356,Z300,Z300⟩,⟨(R u90 Z1333 90),(R Z5479 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2211 u44 44),(R Z6853 u116 116),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3203,(R (R Z7718 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z588 u44 44),(R Z4769 u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5865,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7195,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4910 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1830,Z6318,Z1830,Z1830⟩,⟨(R Z2670 u56 56),(R Z7404 u88 88),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4028 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1091 22),(R Z5192 u78 78),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2084,(R (R Z6684 u44 44) u108 108),Z2084,Z2084⟩,⟨Z3018,(R (R Z7565 u88 88) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z4568,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1389 u92 92),Z5662,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2319,Z7067,Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R (R Z7749 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4805 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),Z5990,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2518 49),(R Z7236 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3456⟩,⟨⟨Z939,Z4981,Z939,Z939⟩,⟨Z1893,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1893,Z1893⟩,⟨Z2753,Z7442,Z2753,Z2753⟩,Z3722⟩⟩,⟨⟨⟨Z167,Z4098,Z167,Z167⟩,⟨(R Z1177 u88 88),Z5261,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2131,(R Z6752 u92 92),Z2131,Z2131⟩,⟨Z3075,(R Z7644 u92 92),Z3075,Z3075⟩⟩,⟨⟨Z472,Z4656,Z472,Z472⟩,⟨Z1447,(R Z5754 u102 102),Z1447,Z1447⟩,⟨Z2353,(R Z7108 u92 92),Z2353,Z2353⟩,⟨(R u127 Z3263 127),(R (R Z7777 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4848 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1736,(R (R Z6150 u44 44) u108 108),Z1736,Z1736⟩,⟨(R u113 Z2540 113),(R (R Z7278 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3545⟩,⟨⟨Z972,Z5047,Z972,Z972⟩,⟨(R u6 Z1931 6),(R Z6472 u92 92),(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u127 Z2852 127),(R (R Z7502 u88 88) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25518 ok25518)
