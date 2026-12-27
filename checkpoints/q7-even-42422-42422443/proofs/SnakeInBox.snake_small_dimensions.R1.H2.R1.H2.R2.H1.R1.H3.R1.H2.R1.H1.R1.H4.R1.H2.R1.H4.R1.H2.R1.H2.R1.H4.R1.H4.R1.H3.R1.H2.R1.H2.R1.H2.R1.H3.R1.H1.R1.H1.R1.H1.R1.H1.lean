import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32153 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 129749620490288) (lf 57349)) (node (lf 100617059360903) (lf 92368640737296) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 8043708263219759530048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 90169885884436) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094170578948) (lf 3539321) (lf 9003002003250161090620) (lf 1206980094170578948)) (node (lf 62125695639569) (lf 12214255640) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288983) (lf 12819185706) (lf 6510288983) (lf 6510288983)) (node (lf 7986667575) (lf 108864268189756) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910023) (lf 89620667334684) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232307) (lf 8043645193033766928412) (lf 67624059232307) (lf 67624059232307)) (node (lf 778327) (lf 1098983322371915796) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 846758097833033748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 221199) (lf 1008913531129298998) (lf 221199) (lf 221199)) (node (lf 6912860231) (lf 117660629778496) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 127550328660024) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 1062939679261327396) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3391829) (lf 8707908135768241799218) (lf 1204363)) (node (lf 57728185999397) (lf 123154966773776) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020455122562727954) (lf 1080977167783460942) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695729) (lf 107763145932836) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301985295) (lf 107212047581200) (lf 9002956971651933814852) (lf 5301985295)) (node (lf 102816619585683) (lf 1008906378532012056) (lf 102816619585683) (lf 102816619585683)) (node (lf 15034163414) (lf 14496292952) (lf 15034163414) (lf 15034163414)) (node (lf 113643749955258445145505848) (lf 115462009143366) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269787) (lf 12215148598) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 119858042454056) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 860285396771553322) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105535) (lf 7969840197942238478356) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 113262784577614) (lf 1564815) (lf 1564815)) (node (lf 5973352517) (lf 16912449620) (lf 5973352517) (lf 5973352517)) (node (lf 66528037642281) (lf 945863680263340100) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 93462246850602) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 1044943972181000248) (lf 13221666949)) (node (lf 129205167055019) (lf 8855301925681393827856) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 981902372551442516) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663541480) (lf 11408900138) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662170764) (lf 107212852920344) (lf 9003056051943247773766) (lf 87970662170764)) (node (lf 134153036513444) (lf 117653516222488) (lf 134153036513444) (lf 134153036513444)) (node (lf 8191345281055680184474) (lf 882810539720867852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 127557845188696) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537051025429) (lf 14631067738) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135012671898730652) (lf 1134999473396285480) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 107764957872176) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 990873288056635412) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329809) (lf 1008923977362178134) (lf 12953329809) (lf 12953329809)) (node (lf 15772377291) (lf 7084369475098456277038) (lf 15772377291) (lf 15772377291)) (node (lf 16040960235) (lf 972892974609006674) (lf 16040960235) (lf 16040960235)) (node (lf 3244337) (lf 990889780730806320) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033517067) (lf 3408241) (lf 1099005860212703288) (lf 5033517067)) (node (lf 131403384971431) (lf 8265123208911926280208) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 1008926171352268890) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 15838576688) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 123156241842200) (lf 8560262143176444936274) (lf 14161207443)) (node (lf 1107989974220161174) (lf 756690507358601244) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839366271999406669852) (lf 860285395295158292) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245789) (lf 972854491232010252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914654638221) (lf 878301994572759086) (lf 103914654638221) (lf 103914654638221)) (node (lf 140750441922748) (lf 105565330604086) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 972875382422962226) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 846766893926121508) (lf 3318163) (lf 3318163))) (node (node (lf 1315106069256880132) (lf 1135039060579942512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129757137682572) (lf 9298023804341949300790) (lf 129757137682572) (lf 129757137682572)) (node (lf 1639378441600868458) (lf 1099008064269221996) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522875) (lf 1044938474622779440) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 1044953867785797680) (lf 548869)) (node (lf 8486285992611741450374) (lf 7600815242275805528080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 9298086860234290741312) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 107762072190996) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246859) (lf 3391869) (lf 7969885260326791331908) (lf 10537246859)) (node (lf 11216124826914795094032) (lf 688152) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401625) (lf 12819333180) (lf 5973401625) (lf 5973401625)) (node (lf 16577781943) (lf 118759872987196) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1008913529384468508) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 927827293198991388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 105014366765092) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 972858889278455828) (lf 1056887) (lf 1056887))) (node (node (lf 778263) (lf 864793393975787578) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 12885884992) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 134153237332024) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 9003074047650059616292) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 990895278289027128) (lf 7158066364012550996100)) (node (lf 11342758052) (lf 6715398548333900709904) (lf 11342758052) (lf 11342758052)) (node (lf 133605092909203) (lf 8265105228598277226574) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991999184976) (lf 115459727441956) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892722831) (lf 13087408144) (lf 9003002007648207601732) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 927847081589604376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15034163414) (lf 15570108511) (lf 15034163414) (lf 15034163414)) (node (lf 8389615723) (lf 134153707094086) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107144219) (lf 13087752250) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 138549740404776) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564909216) (lf 882798991828877354) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023663) (lf 7305793440084505690132) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 1008919579315667022) (lf 2214830097) (lf 2214830097)) (node (lf 1477237858288320580) (lf 14362280022) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 132506789388457) (lf 990899676537126980) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211559) (lf 972870983906426922) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 127550328799288) (lf 11208351879)) (node (lf 1053937981793255562) (lf 8265069165716397735952) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076869) (lf 1080983764853276756) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679219) (lf 129753781469226) (lf 7852679219) (lf 7852679219))) (node (node (lf 10738606222) (lf 1597464) (lf 9003002010946742485066) (lf 10738606222)) (node (lf 134153036398740) (lf 1008923970718318616) (lf 134153036398740) (lf 134153036398740)) (node (lf 1810525) (lf 909832137485139980) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 134155183489116) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569869) (lf 15033172035) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 100067235512366) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 115461539381296) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 8117513229723985657876) (lf 17249050865) (lf 17249050865))) (node (node (lf 303139) (lf 1135024766928781398) (lf 303139) (lf 303139)) (node (lf 15906463941) (lf 9297996778346138517550) (lf 15906463941) (lf 15906463941)) (node (lf 16040943819) (lf 1062964973599031378) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 111055640920112) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13624254603) (lf 3506545) (lf 8707746011679214305340) (lf 13624254603)) (node (lf 1071961176664260774) (lf 1008885489422041104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 1080987063925211232) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867093) (lf 12616958008) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 13087211544) (lf 9003056061838852423768) (lf 1220629)) (node (lf 35737953558553) (lf 102265050841116) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890977949) (lf 882786897200971796) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719085) (lf 8560136003903971360780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730837) (lf 981891932828155950) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 105015977410616) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 1044925280483213348) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 864770297587499024) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 981884780365381686) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177963) (lf 9395634188) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 945863679390810160) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1098999263142838320) (lf 1106053)) (node (lf 26940786663461) (lf 9297915697060171284496) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223377) (lf 9298140903429819285568) (lf 6510223377) (lf 6510223377)) (node (lf 16040911023) (lf 118757188632596) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 3539325) (lf 8117477227315245695044) (lf 10537246853)) (node (lf 11289920813158002606098) (lf 983064) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287332377) (lf 13288333382) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528306077785) (lf 134153036005436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905047) (lf 11275624488) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 9298140883638609985564) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095537232) (lf 909832139095752740) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007727) (lf 7748434233061047418900) (lf 1007727) (lf 1007727))) (node (node (lf 1319055) (lf 981891933633462330) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 123159127523406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 990896933999181884) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 6936777503711955402790) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 891820483057057848) (lf 4630618117)) (node (lf 15570641062) (lf 819734302656217104) (lf 15570641062) (lf 15570641062)) (node (lf 1089988771729391762) (lf 981897976518230094) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 111225898279995991730552880) (lf 129753378816036) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 7748542346939895201862) (lf 13892706439)) (node (lf 12013838485) (lf 105561169854488) (lf 12013838485) (lf 12013838485)) (node (lf 67626072694859) (lf 860268902083624972) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 134153975529546) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 13087801408) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472891) (lf 7084369471799921393704) (lf 139101174472891) (lf 139101174472891)) (node (lf 827459) (lf 1044940128319766570) (lf 827459) (lf 827459)) (node (lf 9445859000902036996286) (lf 7969876226739257507860) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346521) (lf 1135020368882270286) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 14630715482) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 128108541542568) (lf 1098986074036666436) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424553) (lf 9002893906963499352106) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 990910671452045368) (lf 13356032135)) (node (lf 26941189349415) (lf 963849490866536464) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972254741) (lf 8265123247394833252438) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846332147) (lf 13153894448) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 107215269134360) (lf 1044953867785797712) (lf 3422724115)) (node (lf 30239992635415) (lf 119854821228568) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 990896930777956364) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 7969660049559096819724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 16107044931) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 11677630510) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 129755190755376) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 8560280123490093989908) (lf 17248952513) (lf 17248952513))) (node (node (lf 1351843) (lf 1080983770423492698) (lf 1351843) (lf 1351843)) (node (lf 15906463885) (lf 8855274924974350483510) (lf 15906463885) (lf 15906463885)) (node (lf 15772246187) (lf 1098997064119550015) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 120952453529648) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624369291) (lf 3277173) (lf 1044938474622943292) (lf 13624369291)) (node (lf 35737416622121) (lf 10469212184) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191327264458147414166) (lf 12818571320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 655416) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 10469531676) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 117658213859356) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 945860935041040404) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 1098955282677628940) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615939732) (lf 1080971124630487086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 113262180548666) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 6375997496) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 8707709969688055742500) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120685952419553314) (lf 1008885487810838544) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929432590) (lf 8855446061760190873654) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 108861046964236) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 1098986069003108400) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 1044932977064607794) (lf 1597573)) (node (lf 57727649128487) (lf 105562780467216) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 1080969471739166784) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 11006246948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973575) (lf 3441023) (lf 1062957271447371844) (lf 1140973575)) (node (lf 16308953267) (lf 864791188308672536) (lf 16308953267) (lf 16308953267)) (node (lf 8120967257) (lf 1564752) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943320) (lf 127556503011396) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107210772) (lf 11678277678) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 105564391079976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471083827036192) (lf 1044940127917113380) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 115457138689183988937637950) (lf 972858889278521364) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 1135009371618508858) (lf 1564827) (lf 1564827)) (node (lf 7047012421) (lf 14362001492) (lf 7047012421) (lf 7047012421)) (node (lf 1908841) (lf 1098983325056270396) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1044926379994841126) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 990899676335603768) (lf 10000375941)) (node (lf 10994736881380318601250) (lf 7600923328666862616592) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327403610195) (lf 9298167932724164952142) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731837160) (lf 103365233573926) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44533509398541) (lf 981891930814890000) (lf 9002956972751445442630) (lf 44533509398541)) (node (lf 16443220133) (lf 1008919572671741976) (lf 16443220133) (lf 16443220133)) (node (lf 121510733439179) (lf 105012756086796) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 15570108496) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 688195) (lf 14698111115) (lf 14698111115)) (node (lf 12953559197) (lf 864783495485456424) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 105015306240048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 9002902902068126203924) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092321) (lf 131954482479188) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 138553498501216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449976939) (lf 1098987168514752575) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 97860293378096) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885787659) (lf 3309933) (lf 1044956066809086008) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 79172890951696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045589) (lf 8855446079352376918102) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 14093533232) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 117658683621400) (lf 1098999263142838352) (lf 10134659219)) (node (lf 100617327796375) (lf 131949449314328) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 860277698713649172) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 76971183046668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230805) (lf 983107) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 131953073193006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 860290894866645042) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 90163711967268) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 15906611341) (lf 8043645207327418089526) (lf 15906611341) (lf 15906611341)) (node (lf 68727060930661) (lf 1098999268176199772) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359035) (lf 882808885621522480) (lf 3359035) (lf 3359035)))) (node (node (node (lf 15944059559947) (lf 3375481) (lf 9002956967253887303740) (lf 15944059559947)) (node (lf 62126769446959) (lf 819747494782369816) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 9396019212) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 15570108472) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 837759151358033948) (lf 10537312389) (lf 10537312389)) (node (lf 66524279021593) (lf 10469965852) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520860) (lf 990896931314827284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104127525053) (lf 7748371182666264117268) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270363) (lf 927848737836482614) (lf 270363) (lf 270363)) (node (lf 11953940565910645915652) (lf 12483231802) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 118760074313784) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 8707745998485074772004) (lf 3277077) (lf 3277077))) (node (node (lf 96218610196615) (lf 7600761199080276983824) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998051014) (lf 8043744288718243676218) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 118756651761676) (lf 7584211047) (lf 7584211047)) (node (lf 3227973) (lf 115454224498736) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 134148203872304) (lf 90117)) (node (lf 127005875364007) (lf 6420223621556246741008) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223439) (lf 8265069192104676802624) (lf 6510223439) (lf 6510223439)) (node (lf 16175194347) (lf 9932505108) (lf 16175194347) (lf 16175194347))) (node (node (lf 1206980094371930116) (lf 3187075) (lf 8707908141265799938108) (lf 1206980094371930116)) (node (lf 62126769446929) (lf 12482723864) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769431) (lf 1564720) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 111063291478076) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 107212853379100) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232283) (lf 8265006121918684200988) (lf 67624059232283) (lf 67624059232283)) (node (lf 778319) (lf 860280998322323492) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 882786895388868628) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778267) (lf 1080963977066709046) (lf 778267) (lf 778267)) (node (lf 5302181895) (lf 119859653066816) (lf 5302181895) (lf 5302181895)) (node (lf 7047274535) (lf 127556167467064) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 1098968476817162276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3424597) (lf 882808885621522488) (lf 1597579)) (node (lf 57728186064937) (lf 131951059927056) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222074355730) (lf 113257751412814) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926084186161) (lf 108862657576996) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9731956875) (lf 9663963152) (lf 8117540277710028996676) (lf 9731956875)) (node (lf 133603213631667) (lf 1080963973643681816) (lf 133603213631667) (lf 133603213631667)) (node (lf 15034163414) (lf 14967046232) (lf 15034163414) (lf 15034163414)) (node (lf 113643749955257345633878072) (lf 118760544075846) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1946378259) (lf 12214362166) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 123156577386536) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714764448) (lf 105014769418282) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056439) (lf 8560136008302017871892) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 963883583041880142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047094341) (lf 119861129461846) (lf 7047094341) (lf 7047094341)) (node (lf 7584161833) (lf 972885284470063172) (lf 7584161833) (lf 7584161833)) (node (lf 3309861) (lf 846770192460939306) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 972888576092618808) (lf 13221798021)) (node (lf 129205167022219) (lf 864770301345923088) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158341) (lf 1008923970718318676) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753663525096) (lf 11408965674) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 87970662170764) (lf 286744) (lf 1062960569982255178) (lf 87970662170764)) (node (lf 134153036513428) (lf 119852807913496) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675162) (lf 882782499154460684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 129756868477016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 14631329882) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 981877085797302312) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 111063492804656) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 1062930883168305172) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813457) (lf 1080981569252753494) (lf 15100813457) (lf 15100813457)) (node (lf 14698504331) (lf 819750795330633774) (lf 14698504331) (lf 14698504331)) (node (lf 16846266603) (lf 990907379560972370) (lf 16846266603) (lf 16846266603)) (node (lf 3326257) (lf 103358120001584) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597722763) (lf 3441009) (lf 1099008059235991608) (lf 9597722763)) (node (lf 131403384971407) (lf 981863891657768976) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 1080983765390327898) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 16375513136) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 123158389325848) (lf 9002984000946279481426) (lf 14161240211)) (node (lf 1107989974220062870) (lf 9297915703657241051164) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12839492374438441811996) (lf 105013293023252) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245757) (lf 1044912086343680012) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719763613) (lf 927848737299611694) (lf 121508719763613) (lf 121508719763613)) (node (lf 1153027620231151776) (lf 113261912113206) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693637) (lf 990896933328093234) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 891802890870915108) (lf 3178765) (lf 3178765))) (node (node (lf 11342749829) (lf 756683904919994384) (lf 11342749829) (lf 11342749829)) (node (lf 1062970471896088716) (lf 8265069186607118663734) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1639378441399517284) (lf 81373255860236) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178813) (lf 1062952873400696880) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 1062968266563715120) (lf 155659)) (node (lf 8486322021408760414342) (lf 8264898028930557345808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412305) (lf 981890277923520576) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 108861583835156) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 3416479) (lf 8117459212916736180292) (lf 86321394720901)) (node (lf 1466419) (lf 14362001432) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 13154902084) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 120958896275516) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 981870486714220572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 860290893927120932) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 990873288056373268) (lf 1056879) (lf 1056879))) (node (node (lf 86441664369572614215221262) (lf 927848738104918074) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 138551351017536) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 882810542942093372) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 6936741474914936373286) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3473751) (lf 1044938474622779448) (lf 1089541)) (node (lf 127554691580068) (lf 7084333429808762830864) (lf 127554691580068) (lf 127554691580068)) (node (lf 133605361344659) (lf 963883578008715342) (lf 133605361344659) (lf 133605361344659)) (node (lf 111225898279995991999184944) (lf 118758262374436) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 8707908145663846449220) (lf 11745222795)) (node (lf 12685041829) (lf 981890277923356696) (lf 12685041829) (lf 12685041829)) (node (lf 1835225) (lf 15571083368) (lf 1835225) (lf 1835225)) (node (lf 8389615707) (lf 13556645962) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 12885426211) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656064114716) (lf 6715398561528040243240) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 843877) (lf 945860936517435434) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 7453367392674450538516) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 1080977171206242382) (lf 4362346525) (lf 4362346525)) (node (lf 1477237858288402502) (lf 138552827412566) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 131957033582820) (lf 1044942872669577284) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227943) (lf 1044928579018096682) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 134148203872312) (lf 13355835527)) (node (lf 1053944578863022218) (lf 8855364976076177129488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672078421) (lf 119854821228628) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255332403) (lf 11945787440) (lf 8255332403) (lf 8255332403))) (node (node (lf 10738606220) (lf 107214597963800) (lf 972892974139195472) (lf 10738606220)) (node (lf 1499191) (lf 117655797940248) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 945860934504169484) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019261) (lf 129757942218856) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85835946946058649289785356) (lf 15033983072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 102266258800686) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 120959097602096) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 9002956945263654748180) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 1008926176385433690) (lf 319523) (lf 319523)) (node (lf 13624713357) (lf 8855301942174068244526) (lf 13624713357) (lf 13624713357)) (node (lf 16040943787) (lf 1098993770618060882) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 5369167920) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11476787339) (lf 3539313) (lf 9002893916859104002108) (lf 11476787339)) (node (lf 1071961176664260750) (lf 9298167898639304491024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 9298240000213807661152) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724918087124272316500) (lf 13153894456) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944596496403) (lf 138551552344088) (lf 9003074076237361938520) (lf 15944596496403)) (node (lf 66524816023607) (lf 105563585773596) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 891817739512496148) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 882782498147827724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730829) (lf 1008913530592428078) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 12214796342) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 107764957872184) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 1062939679261130788) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 927820693310210064) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806795) (lf 1080963973643927606) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484331) (lf 9395699724) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 972885277557686320) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1099005860212703280) (lf 1138821)) (node (lf 31338833174565) (lf 95667175669776) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965201) (lf 8855446067257749012544) (lf 7583965201) (lf 7583965201)) (node (lf 16040714415) (lf 129752305074196) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 3359103) (lf 9002920942854914785348) (lf 702640716170477700)) (node (lf 11289920815357025861650) (lf 16912449560) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901717) (lf 14966898758) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 108864805060676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945346069) (lf 11274838056) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001394393259) (lf 95668786282536) (lf 138001394393259) (lf 138001394393259)) (node (lf 106389051217826615441096736) (lf 105014366961700) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007711) (lf 9002812830075578630164) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 1008913531397734458) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 131955220676686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 990895278490615868) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 882796790993584166) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 107757508788280) (lf 2483200005)) (node (lf 15570641060) (lf 8043600150440423374864) (lf 15570641060) (lf 15570641060)) (node (lf 1089990970752647314) (lf 9298140911126400680014) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 111225898279994892218925104) (lf 134151425392676) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 9002920943954426413126) (lf 13892968591)) (node (lf 16443138213) (lf 113255335444504) (lf 16443138213) (lf 16443138213)) (node (lf 50033349713947) (lf 666609717040283660) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599019) (lf 14093533264) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 13826023502) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 819747499211669544) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 1044928579018416170) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 8117450179329202356244) (lf 2105473) (lf 2105473))) (node (node (lf 6509830169) (lf 117660831105108) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 138553095848026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957033582760) (lf 972886377539240006) (lf 131957033582760) (lf 131957033582760)) (node (lf 3162411) (lf 972870983906623530) (lf 3162411) (lf 3162411)))) (node (node (node (lf 891803995751956615) (lf 3178861) (lf 1044953867785797688) (lf 891803995751956615)) (node (lf 26941189316623) (lf 981863889644453904) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610133) (lf 8855419057754612645974) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 13288128560) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 113260637044760) (lf 1062968266563715152) (lf 5570207763)) (node (lf 65424633258023) (lf 1135026961187029016) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 1044912086343999500) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 8559955859918876213260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 16107724912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 129749620613168) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 9003001981259928535060) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368227) (lf 119857707155546) (lf 1368227) (lf 1368227)) (node (lf 15906611397) (lf 9297996782744185028662) (lf 15906611397) (lf 15906611397)) (node (lf 9224444023324234301610) (lf 1044956072647655516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 127550328602672) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624500363) (lf 3309941) (lf 1062952873400860732) (lf 13624500363)) (node (lf 26941189333009) (lf 864776894657298456) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798002144061571222) (lf 115461539487826) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138554908754148) (lf 14093533240) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182981044251920580612) (lf 13087506460) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953443865) (lf 119857237147676) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 945837291984273428) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 8117540246923703418892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615939724) (lf 1135014320159031342) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 12482936890) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 115461539381304) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 9002857874867945439268) (lf 3490065) (lf 3490065))) (node (node (lf 88859811084653856798556166) (lf 79172890460176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 1008906380142968886) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 111060070252556) (lf 16980484325) (lf 16980484325)) (node (lf 3522881) (lf 111056043720752) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 9002893911361545863218) (lf 1138823)) (node (lf 57728185999399) (lf 113259361976336) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618231379) (lf 963883575726997582) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946225) (lf 97867541135396) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3154255887) (lf 3473791) (lf 1098986069003206724) (lf 3154255887)) (node (lf 12550824083) (lf 927841584031383576) (lf 12550824083) (lf 12550824083)) (node (lf 6510288921) (lf 778320) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445950943288) (lf 129755526299716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330573028832560988180) (lf 11677491246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150620029082) (lf 113260972589096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474265) (lf 1062954526426628132) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105595) (lf 1044916484390191124) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 1135014320964337722) (lf 1826971) (lf 1826971)) (node (lf 5973352519) (lf 15033172052) (lf 5973352519) (lf 5973352519)) (node (lf 8121032807) (lf 891820484734795844) (lf 8121032807) (lf 8121032807)) (node (lf 3178789) (lf 1062940778772758566) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3293533) (lf 1044942872669356088) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 864770298930003984) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972369429) (lf 1080977168320561230) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837160) (lf 118758396592166) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035389081661512728588) (lf 1008895936393117712) (lf 8560262136579375169606) (lf 10035389081661512728588)) (node (lf 16443220117) (lf 1080977167783411736) (lf 16443220117) (lf 16443220117)) (node (lf 138003407855819) (lf 860285394758287372) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 15838576720) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 1597524) (lf 14698373275) (lf 14698373275)) (node (lf 16980123837) (lf 8265069178910537269288) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 12818251824) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 7748542319452104507412) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813393) (lf 13087211604) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 16107110512) (lf 14698537163) (lf 14698537163)) (node (lf 7315742795) (lf 972888576562495562) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 846774590507466800) (lf 3506479) (lf 3506479)))) (node (node (node (lf 5033271307) (lf 3342701) (lf 1062970465587003448) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 1134986279256752144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 1008923972329013334) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 14496235568) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 117660831105048) (lf 1099005860212703312) (lf 10403094675)) (node (lf 135801968418983) (lf 92369446043676) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 860280997248581652) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 972854491231944716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186381) (lf 1597560) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288176160) (lf 11677925422) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315726437) (lf 882810542271004722) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 846766893926055972) (lf 3260675) (lf 3260675))) (node (node (lf 1315073083908046852) (lf 123156242038880) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 129757137682628) (lf 8265006136212335362102) (lf 129757137682628) (lf 129757137682628)) (node (lf 13429788193594314408036) (lf 1062977062656868447) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 103359462211632) (lf 3391803) (lf 3391803)))) (node (node (node (lf 15944059559941) (lf 3424633) (lf 8117540273311982485564) (lf 15944059559941)) (node (lf 62125695688721) (lf 864783491727163416) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973401685) (lf 9932890132) (lf 5973401685) (lf 5973401685)) (node (lf 8121147479) (lf 15838576696) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 878304192388087836) (lf 85771907383428) (lf 85771907383428)) (node (lf 11511308765289750265880) (lf 138548935098396) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826911) (lf 1044940126843371540) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 8117306064141126238228) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270359) (lf 107214598209590) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 138550948364346) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547845) (lf 122610042732600) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 9002893903664964468772) (lf 3293461) (lf 3293461))) (node (node (lf 127005338443943) (lf 702640712344371216) (lf 127005338443943) (lf 127005338443943)) (node (lf 999912930287337614) (lf 8855419042361449857082) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 120955675049996) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 118753162035248) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 1098993765584617520) (lf 155653)) (node (lf 6715398561535624495238) (lf 6715371526736136437776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965263) (lf 8855365002464456196160) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 9932570644) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 3219847) (lf 9003074060844199149628) (lf 86321394720907)) (node (lf 11215908654132681310224) (lf 12885426200) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348761) (lf 516152) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 12617121852) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 981874339434151964) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 8043708243428550230044) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 105014366699556) (lf 1843423) (lf 1843423)) (node (lf 9445872510601273245884) (lf 81369229557780) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 188431) (lf 1080971125167358006) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 123158187999296) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 127550328922168) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 8117513238520078680100) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335443) (lf 3359063) (lf 945859281344233528) (lf 1335443)) (node (lf 10920940896786378440740) (lf 9664659472) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 133605361377491) (lf 1135020364117213262) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722499121) (lf 111061680865316) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956871) (lf 10939924496) (lf 8560262135479863541828) (lf 9731956871)) (node (lf 133602945163411) (lf 100063611633688) (lf 133602945163411) (lf 133602945163411)) (node (lf 15034163414) (lf 14764728412) (lf 15034163414) (lf 15034163414)) (node (lf 2056315) (lf 127556637229126) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 13087719478) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 131952670539816) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005191840) (lf 860290894329774122) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056431) (lf 8707709960891962720276) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 981897981551394894) (lf 1318945) (lf 1318945)) (node (lf 7047159877) (lf 123159664394326) (lf 7047159877) (lf 7047159877)) (node (lf 8121032745) (lf 972885278027612228) (lf 8121032745) (lf 8121032745)) (node (lf 3326245) (lf 93463857463338) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3473761) (lf 118753162035256) (lf 1105927)) (node (lf 837765199679471754) (lf 927820693713305616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734814781461) (lf 117655797940308) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 103365502009386) (lf 1990771) (lf 1990771))) (node (node (lf 9731948684) (lf 1335320) (lf 1098989367538090058) (lf 9731948684)) (node (lf 134152365310100) (lf 8053751832) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956933029609626) (lf 891817738975625228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 134154915053656) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 15033172003) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 8855446054063609479208) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 111057050353712) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 1098959680724140052) (lf 8657969217) (lf 8657969217))) (node (node (lf 15101075617) (lf 1080981571400237142) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 8855256906177794457646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 990907373118521426) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 107756703383600) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10403029131) (lf 3457393) (lf 882808886426894396) (lf 10403029131)) (node (lf 131403384938639) (lf 9298140877041540218896) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 9298239996915272777818) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867123) (lf 11945836594) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 131952334995480) (lf 9003002015344788996178) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 95667980976156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 860290892853379092) (lf 15101305051) (lf 15101305051)) (node (lf 139105067180253) (lf 846753701128798220) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386137229) (lf 107214061338670) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922720) (lf 12214501430) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315693605) (lf 1044932977064927282) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 90165322645540) (lf 3244301) (lf 3244301))) (node (node (lf 15369314469) (lf 9663873040) (lf 15369314469) (lf 15369314469)) (node (lf 129757137633420) (lf 8855364996966898057270) (lf 129757137633420) (lf 129757137633420)) (node (lf 1639378441600868452) (lf 90169349013516) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3277117) (lf 1098981670956531760) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548875) (lf 3293515) (lf 1098997064119550000) (lf 548875)) (node (lf 8486322024707295297670) (lf 8855193839290336739344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 8043744292016778559552) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 111060607123476) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 3441021) (lf 9002902928456405270596) (lf 9731940485)) (node (lf 63225878470707) (lf 15033171992) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288981) (lf 13154115652) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 127555966140476) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282159239) (lf 1135014318951071772) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 8043744272225569259548) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 882810541331480612) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 1062930883168043028) (lf 1056863) (lf 1056863))) (node (node (lf 1319067) (lf 102265520816186) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 13825114190) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257831) (lf 105015977574460) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 846767993437683750) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1062952873400696888) (lf 1409392645)) (node (lf 127554691580068) (lf 8855220860888101011472) (lf 127554691580068) (lf 127554691580068)) (node (lf 1089990970954113218) (lf 9298122896727891165262) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 111225344864161882050265136) (lf 120957285662756) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13892706443) (lf 878301992559493136) (lf 9003056050843736145988) (lf 13892706443)) (node (lf 12685041813) (lf 1008911876090232856) (lf 12685041813) (lf 12685041813)) (node (lf 1794139) (lf 15838576735) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 118760812511306) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 12886237248) (lf 10537361555) (lf 10537361555)) (node (lf 12953559227) (lf 7084333443002902364200) (lf 12953559227) (lf 12953559227)) (node (lf 876645) (lf 972870984376451114) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 882786896194338836) (lf 1958111) (lf 1958111))) (node (node (lf 6509830173) (lf 1080977173353726030) (lf 6509830173) (lf 6509830173)) (node (lf 1477237858288402500) (lf 123159932829786) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 1080992019110461608) (lf 1062957277017636932) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260711) (lf 7969840210036866383914) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 990907372917112888) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 927820696129224720) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076821) (lf 1135026961187029076) (lf 51133264076821) (lf 51133264076821)) (node (lf 7718199347) (lf 458800) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 102265520603160) (lf 1098993765584617552) (lf 1204243)) (node (lf 31339772796967) (lf 1008926169741606936) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 972882532268441612) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 666609713886167052) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127537679366701088780) (lf 16107044899) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 105564793733166) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 120952655151152) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 8117540251321749930004) (lf 17249050817) (lf 17249050817))) (node (node (lf 352291) (lf 1080983764853276707) (lf 352291) (lf 352291)) (node (lf 15906611403) (lf 9298140893534214635566) (lf 15906611403) (lf 15906611403)) (node (lf 16846250187) (lf 990910671653404760) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 115454224302128) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13624270987) (lf 3178869) (lf 945859281344397372) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1080943083460100112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 1135039055815180400) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798484) (lf 13288128568) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46730922074131) (lf 10469269532) (lf 9003074085033454960744) (lf 46730922074131)) (node (lf 31339772715033) (lf 113260167282716) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 909832138022010900) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719037) (lf 972854491232206860) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6936696433977169445004) (lf 1080959575597105187) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 138550679928886) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 107758515421240) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 1098968476816965668) (lf 3375377) (lf 3375377))) (node (node (lf 56628540203047) (lf 79170474541072) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 8855419040162426601526) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 103363488743436) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 990899676335603760) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1099008059235991600) (lf 1204357)) (node (lf 57727112241189) (lf 100065222246416) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192721) (lf 1008911877701107776) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855513644349823500462) (lf 134150351650836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 3383707) (lf 972885277557784644) (lf 1171471)) (node (lf 12550856883) (lf 864786790262095896) (lf 12550856883) (lf 12550856883)) (node (lf 5973385241) (lf 13556768842) (lf 5973385241) (lf 5973385241)) (node (lf 66528305946681) (lf 13153992772) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846101) (lf 13087604776) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260109995) (lf 100066832859176) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 945860936114782244) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 882786895388934164) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 1080966176089964602) (lf 1269911) (lf 1269911)) (node (lf 5436399685) (lf 13825409102) (lf 5436399685) (lf 5436399685)) (node (lf 16577781927) (lf 1044940129527726140) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 891803990382542886) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 945863679390810168) (lf 4630683653)) (node (lf 1400875) (lf 8855256889685120040976) (lf 1400875) (lf 1400875)) (node (lf 51133264076883) (lf 8855446074954330406990) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107241) (lf 11140464678) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 107212048072720) (lf 1098987168514834502) (lf 1187857)) (node (lf 16443138197) (lf 963883575726948376) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357961242) (lf 860277698176778252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 14496235600) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 688163) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 8043645199630836695080) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 1062954526829281322) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 9002893894868871446548) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346513) (lf 119857706909780) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 131956428636256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957033566376) (lf 990900776048754758) (lf 131957033566376) (lf 131957033566376)) (node (lf 3260715) (lf 9002956957358282653738) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138699) (lf 3244397) (lf 1062968266563715128) (lf 1138699)) (node (lf 25841409253391) (lf 1008885487811330064) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 981902374564741206) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 13556596784) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422773267) (lf 113262784528408) (lf 1098997064119550032) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 1080987063388209176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1062954524816015372) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 76969572433932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 983075) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222010417) (lf 119858445107246) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 134153237332016) (lf 1990819) (lf 1990819)) (node (lf 1157563658807279808) (lf 8707908119275567382548) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1400995) (lf 1135026965952036954) (lf 1400995) (lf 1400995)) (node (lf 14832672909) (lf 7600923349557583544374) (lf 14832672909) (lf 14832672909)) (node (lf 1941613) (lf 1044956066809110620) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 129749620293680) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7453250302387237781643) (lf 3342709) (lf 1098981670956695612) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 1008892084880637976) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061472918) (lf 127556167467103) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 14496235576) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 819744752848519196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023593) (lf 123155772080156) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218653) (lf 972882532805312532) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527037) (lf 8560280119092047478796) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414155484147122316) (lf 837769597188259894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 123157785346106) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 115455096930360) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 7748515306650433257508) (lf 3522833) (lf 3522833))) (node (node (lf 88859811120682653817520134) (lf 6198808649475800924176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 1080963974181027894) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399416036) (lf 9395896332) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 972888576092618800) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 9002956961756329164850) (lf 1204359)) (node (lf 31339370061861) (lf 9664364560) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020456222141603906) (lf 981897974504915022) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926084186217) (lf 11006312484) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301739535) (lf 3506559) (lf 7969939303522319876164) (lf 5301739535)) (node (lf 16308986035) (lf 100061195714584) (lf 16308986035) (lf 16308986035)) (node (lf 66526963769369) (lf 1826896) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 134153572876356) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774806) (lf 13087653934) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9224227824150619963546) (lf 11274977320) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 1098983323445657636) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105591) (lf 1098959680723943444) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 981890282822516800) (lf 1237135) (lf 1237135)) (node (lf 7047094343) (lf 16107044948) (lf 7047094343) (lf 7047094343)) (node (lf 8121032805) (lf 909834883244310596) (lf 8121032805) (lf 8121032805)) (node (lf 3195173) (lf 1098969576328593446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 1098986069003108408) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 8043645186436697161744) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995625029) (lf 9298239990318203011150) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507124990184) (lf 127554489745446) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10035389090458612408334) (lf 1080953530431176720) (lf 9002983994349209714758) (lf 10035389090458612408334)) (node (lf 16443023509) (lf 113257751363608) (lf 16443023509) (lf 16443023509)) (node (lf 138003407855771) (lf 105012756152332) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 16375513168) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 8855364989270316662824) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 105015977410608) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 945837291111841812) (lf 8658034801) (lf 8658034801))) (node (node (lf 12953329821) (lf 981902379597906006) (lf 12953329821) (lf 12953329821)) (node (lf 15772278987) (lf 138554572243056) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 990902981514461258) (lf 7315742763) (lf 7315742763)) (node (lf 3178801) (lf 97861903990832) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2885804043) (lf 3285391) (lf 1098999263142838328) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 8043744265628499492880) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632852) (lf 9298167937122211463254) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 14764703792) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 119857706909720) (lf 1099008059235991632) (lf 12013707411)) (node (lf 855784546461073558) (lf 756690504942682140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718556701) (lf 105013292957716) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 990868890009862156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521223348365) (lf 16912769148) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268019740704) (lf 138550143057966) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852597349) (lf 882803389875388466) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 90165322580004) (lf 3285391) (lf 3285391))) (node (node (lf 1315106069458231330) (lf 1135030264486920288) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 120959836651660) (lf 8855301946572114755638) (lf 120959836651660) (lf 120959836651660)) (node (lf 13429788193594314408036) (lf 1099005860212703295) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440955) (lf 972880879511109680) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1206973497100812292) (lf 3449251) (lf 8560280145480326545468) (lf 1206973497100812292)) (node (lf 35737416572945) (lf 92367030124568) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882133) (lf 11006631972) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 16375513144) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 927831143905607708) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 6863008536317934354460) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1044916484390510612) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 9002776801278559600660) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778273) (lf 981884785264377910) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 120959097602104) (lf 16443547813) (lf 16443547813)) (node (lf 3326229) (lf 972867685371740196) (lf 3326229) (lf 3326229))) (node (node (lf 100616656707719) (lf 8043483056850111528976) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998050958) (lf 927847081992372288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 127552744914956) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 120952453726256) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 990910671452045360) (lf 286725)) (node (lf 8486322024707362447522) (lf 7084306408210998558736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436465169) (lf 927847084408291392) (lf 5436465169) (lf 5436465169)) (node (lf 16175194319) (lf 103364025614356) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940491) (lf 3375485) (lf 7748524331441874059332) (lf 9731940491)) (node (lf 11216124835161333678120) (lf 13825064984) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120901719) (lf 1564728) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 115461338054716) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 981891931620196380) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 8855364982673246896156) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 860285396368900132) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 945837291111579668) (lf 1056891) (lf 1056891))) (node (node (lf 516119) (lf 1135014320695902262) (lf 516119) (lf 516119)) (node (lf 127008023109831) (lf 131954281152576) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 129755190755384) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 8707908128071660404772) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3408215) (lf 972880879511109688) (lf 1597587)) (node (lf 128104447402149) (lf 138548129792016) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410953375891) (lf 8043744299713359953998) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129454063665) (lf 11006509092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745239183) (lf 9664225296) (lf 9002983993249698086980) (lf 11745239183)) (node (lf 133603213598867) (lf 981886979388424216) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777878) (lf 15570821224) (lf 1777878) (lf 1777878)) (node (lf 8389615731) (lf 129755660517446) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 12483584058) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 11275272232) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 882810541734133802) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 9002857866071852417044) (lf 2056383) (lf 2056383))) (node (node (lf 2214830105) (lf 1008919577168183374) (lf 2214830105) (lf 2214830105)) (node (lf 7047159889) (lf 131955757547606) (lf 7047159889) (lf 7047159889)) (node (lf 132506789404841) (lf 990899682979577924) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162407) (lf 6936777505910978658346) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 120952453726264) (lf 4765048839)) (node (lf 1053944579064422562) (lf 8043708236831480463376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158293) (lf 1008926169741606996) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 11409162282) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170764) (lf 548888) (lf 8117513259410799607882) (lf 87970662170764)) (node (lf 1098981675118133396) (lf 981902372551442456) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9224371956382669815962) (lf 891789698409218060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 129757136912476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 15033720928) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 9298167911833444024360) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 12818448432) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 7969939277134040809492) (lf 8657838145) (lf 8657838145))) (node (node (lf 1008911880453062800) (lf 117658683899990) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14832722117) (lf 8855274920576303972398) (lf 14832722117) (lf 14832722117)) (node (lf 15906726059) (lf 1044950569250971730) (lf 15906726059) (lf 15906726059)) (node (lf 3195187) (lf 108856349229104) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 8117450201319434911804) (lf 11476770955)) (node (lf 855780147877691534) (lf 8855446040869469945872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415315) (lf 1135026961187274842) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867109) (lf 134152364916786) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7748434236364146507923) (lf 10939727896) (lf 9003002018643323879512) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 100066027552796) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218715) (lf 882810540257738772) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180221) (lf 7969840193544191967244) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572181645) (lf 981880387217866798) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 123157516910646) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1098983324385181746) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 972867685371543588) (lf 3260685) (lf 3260685))) (node (node (lf 1026913085091496068) (lf 819734300642705424) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 927841586850152502) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 93467883945996) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 107757508788272) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 1062970465587003440) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 756683910288834576) (lf 1384489) (lf 1384489)) (node (lf 7584096337) (lf 981890279936835648) (lf 7584096337) (lf 7584096337)) (node (lf 16040911055) (lf 9932767252) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279629) (lf 3506557) (lf 7748542345840383574084) (lf 10537279629)) (node (lf 11289668611578869858322) (lf 16107044888) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526963769429) (lf 13289119814) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393785) (lf 129754989428796) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429642887) (lf 11274616867) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 981870488727535644) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555800657) (lf 891817740586237988) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007735) (lf 1098959680723877908) (lf 1007735) (lf 1007735))) (node (node (lf 1319063) (lf 981886984287633466) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 119860592590926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 945860937725395004) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 91264834207782) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 1098981670956531768) (lf 2483134469)) (node (lf 127554691580068) (lf 7084369458605781860368) (lf 127554691580068) (lf 127554691580068)) (node (lf 981902380672499858) (lf 8855419053356566134862) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111225898279995991998988336) (lf 127554355527716) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745222791) (lf 878304191582781456) (lf 9003074065242245660740) (lf 11745222791)) (node (lf 16443220147) (lf 1080969471201902616) (lf 16443220147) (lf 16443220147)) (node (lf 51133398278219) (lf 16375513183) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 120959835799626) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 12885450816) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187741) (lf 8855220874082240544808) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 990896932791222314) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 7748515297854340235284) (lf 1958079) (lf 1958079))) (node (node (lf 2214797329) (lf 113260637388878) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 131956025983066) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 1062957271447494724) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309863) (lf 8117450191423830261802) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 1098993765584617528) (lf 13355901063)) (node (lf 1433647) (lf 9298086833846011674640) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 1080987063388209236) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 12616958000) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 107214866432024) (lf 990910671452045392) (lf 1812111379)) (node (lf 65424767508531) (lf 1080983764853276696) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555816989) (lf 972854491702034444) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 666609716033650700) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 16107462768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 113261375242286) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 127556167467056) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 9002983966861419020308) (lf 17248952545) (lf 17248952545))) (node (node (lf 417827) (lf 1080983764853276739) (lf 417827) (lf 417827)) (node (lf 14832722061) (lf 7084387493895012302902) (lf 14832722061) (lf 14832722061)) (node (lf 16846250155) (lf 1044953867785855064) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 118753161838640) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11476885643) (lf 3228021) (lf 990895278289190972) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9298239956233342550032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 105015306608690) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549875) (lf 13556596792) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944596496389) (lf 10940022812) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136297) (lf 10469670940) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 105013293219860) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 990868890010124300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117288054694580748428) (lf 1080959575597277230) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 12818448440) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 846766895268331556) (lf 3440913) (lf 3440913))) (node (node (lf 56628540137479) (lf 981863889643962384) (lf 56628540137479) (lf 56628540137479)) (node (lf 100949364644900102929465358) (lf 981884782378696758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 107761535320076) (lf 16175177957) (lf 16175177957)) (node (lf 3473729) (lf 1062957271447273520) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 972875381952938034) (lf 1335429)) (node (lf 31339370061863) (lf 102264245534736) (lf 31339370061863) (lf 31339370061863)) (node (lf 12396716473473078771728) (lf 9298167925027583557696) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974385) (lf 91270471270436) (lf 1974385) (lf 1974385))) (node (node (lf 1140973579) (lf 3408255) (lf 990899676335702084) (lf 1140973579)) (node (lf 12282388627) (lf 1080959575597105176) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 655423) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 118760409858116) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10330573015638421454868) (lf 11677319203) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7010609527555859234970) (lf 102265856147496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 990896932388569124) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974943) (lf 945837291111645204) (lf 974943) (lf 974943))) (node (node (lf 1269903) (lf 1080971125435793466) (lf 1269903) (lf 1269903)) (node (lf 5973270597) (lf 138552290541646) (lf 5973270597) (lf 5973270597)) (node (lf 15503777959) (lf 1062954528037240892) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 91264834273318) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 972885277557686328) (lf 4630814725)) (node (lf 32438747488267) (lf 819734305072136208) (lf 32438747488267) (lf 32438747488267)) (node (lf 48933972369477) (lf 1008919574282502222) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419347177) (lf 11140530214) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26939175854093) (lf 963877532305375248) (lf 7969939304621831503942) (lf 26939175854093)) (node (lf 12684927125) (lf 981897974504865816) (lf 12684927125) (lf 12684927125)) (node (lf 104576584825608357357895706) (lf 860280996711710732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 14764703824) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 1335380) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 8855301938875533361192) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 1098983323848310826) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 7748524305053594992660) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830161) (lf 123158389325908) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 15033368672) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925227) (lf 1044943972181205062) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 9003001993354556440618) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006739467) (lf 3260781) (lf 1098997064119550008) (lf 1006739467)) (node (lf 61026049810471) (lf 1080943082922999824) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 9298140915524447191126) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 655408) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 13086916632) (lf 1062970465587003472) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 123153356161048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 1098983321835044876) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 846753699786522636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 1335416) (lf 86322065875085) (lf 86322065875085)) (node (lf 35737953509409) (lf 123156980039726) (lf 35737953509409) (lf 35737953509409)) (node (lf 8929278100447367282850) (lf 105015306289202) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 747687703466000420) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 1080987066810892384) (lf 1466531) (lf 1466531)) (node (lf 15906414733) (lf 864791189650931766) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930667) (lf 1062970471157170268) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277113) (lf 134148203675696) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155085) (lf 3252619) (lf 8707809062073997606972) (lf 1155085)) (node (lf 35737416622097) (lf 11274616856) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798001593970114710) (lf 12818939916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 14764703800) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312403) (lf 878301993364799516) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023577) (lf 131951865233436) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353181) (lf 972858889748545556) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 7231862348601457147924) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615890572) (lf 878307492667850806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 131953878499386) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 118753161895992) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 8117450188125295378468) (lf 3178773) (lf 3178773))) (node (node (lf 100617059377319) (lf 85771570872336) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532684431) (lf 981886979388637242) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 115458116829196) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 1044946171204288560) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 9003001997752602951730) (lf 1335431)) (node (lf 57727649128485) (lf 119856431841296) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438002440724053245970) (lf 1008919572671791182) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 103365099356196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154239499) (lf 3539327) (lf 8117513256112264724548) (lf 3154239499)) (node (lf 16308920467) (lf 981884780365135896) (lf 16308920467) (lf 16308920467)) (node (lf 8120901657) (lf 14093639762) (lf 8120901657) (lf 8120901657)) (node (lf 113643491687329514818043960) (lf 13288210502) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573028833030774804) (lf 12214255651) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9224227823600260169882) (lf 117659019165736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474209) (lf 105014769352746) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105583) (lf 846758099175309332) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 113260637093966) (lf 1564823) (lf 1564823)) (node (lf 7047159879) (lf 983124) (lf 7047159879) (lf 7047159879)) (node (lf 8121098345) (lf 945863686705791044) (lf 8121098345) (lf 8121098345)) (node (lf 3227941) (lf 1044926379995037734) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 108857020432440) (lf 11074183301)) (node (lf 102816082649227) (lf 8265006115321614434320) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 1135020364117508174) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663541484) (lf 129753513033766) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035389090458612408332) (lf 1135014318145765392) (lf 9003002008747719229510) (lf 10035389090458612408332)) (node (lf 103366039732372) (lf 1135020364117164056) (lf 103366039732372) (lf 103366039732372)) (node (lf 9224371956933029675210) (lf 860290892316508172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 120960775323736) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944730714125) (lf 14362894422) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 1008898681950863400) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 103360468844592) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 972858889278717972) (lf 8658034785) (lf 8658034785))) (node (node (lf 15100813469) (lf 1008923975214694486) (lf 15100813469) (lf 15100813469)) (node (lf 13893197963) (lf 16912449656) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 1044946171204460618) (lf 7181262891) (lf 7181262891)) (node (lf 3211569) (lf 972875381952888880) (lf 3211569) (lf 3211569)))) (node (node (node (lf 5033385995) (lf 3375473) (lf 1062977062656868408) (lf 5033385995)) (node (lf 96218744414351) (lf 8265105194513416765456) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 8855446081551400173658) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 15570108464) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 119859854393368) (lf 8117540285406610391122) (lf 14161191059)) (node (lf 1107989974220161190) (lf 8264898035527627112476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492374438441861204) (lf 81370236190740) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245805) (lf 1044912086343614476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506840682645) (lf 16913031292) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115624304800) (lf 102266795671606) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258181) (lf 945860937054306354) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 972867685371478052) (lf 3293443) (lf 3293443))) (node (node (lf 10773348921001831055364) (lf 131952335061104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129755929673868) (lf 864791192066850870) (lf 129755929673868) (lf 129755929673868)) (node (lf 1639371844329750628) (lf 1099005865245966440) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506491) (lf 990895278289027120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1206980094371930122) (lf 3506553) (lf 8707854098070271393852) (lf 1206980094371930122)) (node (lf 62126769446953) (lf 11677319192) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106603545) (lf 12819152934) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798647) (lf 107764756545596) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910035) (lf 927848736091652124) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 8043600157037493141532) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1062954525352886292) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 81367618945044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221207) (lf 981891933365026870) (lf 221207) (lf 221207)) (node (lf 5839118407) (lf 12885590080) (lf 5839118407) (lf 5839118407)) (node (lf 15369543845) (lf 120952655151160) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 1044925280483409956) (lf 3375385) (lf 3375385))) (node (node (lf 127005875314855) (lf 9297861653864642740240) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998018190) (lf 7896134310629814681664) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449927727) (lf 134149814779916) (lf 7449927727) (lf 7449927727)) (node (lf 3342661) (lf 127550328799280) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb72170c34f05c10cbe1a6832e8553075c154424d83aa09321c9c37107250e3e1b8838e87170dc41c5438d86e20e32219c375086511be284846e88e31424238436186960d821afc34b06bd14962828524898f141c26344c38a0e130a260c5070981131628384c48a47141429145218a0a1482293c5050a4d47fe1b891fea42315e48c651c183aa470219ec1bd067944d62849134a2830d3c8a0520f8c121902906c0c900920822905c1192413210c3c1c87d0f051ec643e87b0905b212441647d390fa1f4a903c7fd10e548160de8362a4071dec43952018bce17b42ab51ff80a2165c1c951fd83ae1adc35882a8a3f702bc0558028a3f300642a081e6a3ef13f43a38514a3eb3c2c7ef81431db947ce3a3849109b203c453d918323d53d1e7a3843908a6113c7974f479e8e111c2218f309e8f3d1c22d909ca3e31ad427786fe88630dd421851ef86a2029c89151ed83a216348c88011041547ae0d5832323d3049c0a751e7888e427a8f2c73f0a023ddc20d883110662254445883f104e46940bd8460a3c715b42d851e18e7e123c26c8a7b23bf06b48eec84b029e1e463fa87909eef04ac357841b09693dd635b83189df33be47ba8ef708823dda28cc4fd0a31476e2c685b0a3b318143018556a3af06b426c91a789fa1cfc8d286991533210c43dc87d10f529ee27e81ad09b2145253cca99234e29ec1758a78a34f0bdc1788b3095330be417782f5153141e62c685aca00b15fc8d34f279e6a429c21d90a097bf3d4c854844521c92a9638e87230df510c632f843094fb2a9453e4b399e4e41e4222906a96673fc47878445200910c6072843095630dcc2e8855686370d3418d4aa5954a0bcc1748b32954b2ce41768bde94fb2a9453e82e71561475606f8432a3a70aa4014823f026e0c728e8c71f0b821c028e7c5950b221cc2148c1cf05213e161ba80df08613bee35b831a9df33e1477c843d1df53e1622b84451f0947361ba8430a397155c2e086fca3930dc42c5838ea38f423484983e92135446e0e9858d040d1ee688d87b8a38b026c12d431d869a0c728e1c34d0d6e0c728e0c5d100e6092a136c35104d946fe1a581bd06bd46f613491bb8c2218342ab51b9839a016411e43658ea60d928dbce4d017237aa8dac7370db546ce01891aea3630734030823ca35f158c1bc47fd907a1ff28d6c0d30066111c89b913101e51dee41e877aa3570be433551a986ce051489d916d0ffe1df63f3877ca34f010c0f351038b2e440a8d2c48f0a290ff628280a907f9468e3a98526a3431d34380519f8ea607141b1519d8bfa0d2413d809b04b12186444888b10c10cf619e919b8e9a0d8a8ccc73b06b1465e27e8743082a145a8cac1c106c544562b09114a32715942de81cd00b244f411d91170f3542be0e1917a8a531d4c29447c580c208ea065c8830f8903160658191018928ae13a827f145514a628281c50a513dee05480c29ef33de42b48565215d3de67bc85611ef50b561a382d4a32315cc0f35173868645ca152c02922120a94170518f8ae6463601d81e6a31714248858029025a068a8c4c8950f71461e0c981a10185461627e8517029a460e420878b91161e2a8c0c49d224145fe35986b10aad45f60e0917b814e03220f3c1d103cd08260e98208a207074c881517986960d928bbc6b509de1c02889c50b0166444a8bac7f1108f2124423517383720d728b8c03901b200a28b7c6af02560c220bbc1c506c905d60ba818d02ed455e29c91570bc545b622d80d101e945ae304863ea2d31adc39851678e921bea8b2c5e122c721543cf51618bb614dc336515f904a22543bf515d8d9e178a8adc6f90681456629c915790a6220c42651558d9e116433641dd8392077289ec1c92279454e30f91518b76177a8a7c13d01e945362de85dea2971b442f051498126055c0ae81a2a28f1fe442ac87710a94516368866ca28740dc1d190448ebb1d74438866ca2831a2c08882e0a27f0e8c82941e18392078289ec02f03c144ee2b3803508b60de289cc44701a603d289bc56903c144d6345811108e544ce07a91318f421de642e8778900f201c4418762a25f0514041512d823a44ae35091298f0e212443f51278c0e18fa892c191031e09b439482e2a24718241365121868e040c33e82d70d421f4444a8878a23f1ad4261464380ce024a2f2c5050a5117862f2852d0bc118f631e871f0c8544762dd85e281b3036c06c81a2a227184c1fe426b86a209aa382c50b0c261002381c7030e361c12004c0090006444a855c50b07f91ece85587b2a237225442f51199106201a88bc8830f6544462de9110800f001c00185bd0475445636885e2903b1d7440e47cb8eba1f2a889c5bb07691f1e404887710351ea63d488850f8d444642985e2a21f201c855c88310a520362b9857f0af242aa133c35104cd1d863b0880c8f4f220c3d3437b86de0dea886c8450ee3219c3b8510b8216043c0145109821a0424014436386960d8a883c09b04ee02f2882c63f0ada1902881c0510415440628383bb07f90cbe19781bd06c50d6e1a1835aa1ff189c312905ea1fb063c0ca8172a1f706440cb8172a1f3115421e904e83bf07240ef50f78e421c6c098831aa1eb43d4312861f1fc143d67f18627210543ce024804d034543c68788e01005e378a878c02d00663792877c1b906b1) (ReplayFast.packedGroup 6 0x1ad492452b3835a124407892b314f54b0e09d831a829b03c40a652c186b605443c787f0a4a71d2c92952bf8c0e49fa95ec825107e14628c5c75123291f2e045918a8eb7040407f82910f961d6a185c12706154aee096812f00510c2e193830aa573040c08e519b8382466a8f2c5a323c94ade09891c2a56b1464959d209023d4ac638e87230e014abe3b5885aa55b1d2c35b8700a5571a0c39852a98d760c6c32cc6590e614a9e0de92a58ea20d8a951c60104b14a8638f826ca53f1fc494ec8470a314a6e3b08796a53300c404052978d7e0c7294ac6b509ce1c02949c12706460542948c3290e760d6a947c3270bfd4a3626d87390a2d4a2e4228771050246a2944c72506390c2e356830aa50f1d3c29352858b8e091a941c57b06f54a063a791aea4fb1cec93e527f8ea2190293ec35b0dba49ee43887eaa4f3201442252778266492293ac1b7093649ce28c9209023947163a191c5232d48ee3a2923aa4e31d2c2789220a4df099c136860d049502fe24d80bf24db443428c526b86b249a690e811ca4cf4424171526581420fc2931c6c1098d49860788118a4bf12041bf8681020e118a2ffc6ad024e0d1426d8739035a13f441f88410fb21e2c438830b0612053c0a886dd0db6455402c85bd0c9203442ef8853222e032c29c823b052219fc2ff884ca453105414192288bf3032c29c82910cfe17e442642a78d760a9a92ec0a501910a9e09a82a7063d48ee91d886b0c5d496e1e283de91231b743c8c791112149660e180a90191495e30380a9224e031c1e890aaa4ab471428b5253837e13d4293525189e2149a8d7c1bf235d493e09984c4a49b065c061524b8d5612da924c3bb0989491e2b2913d248b458c2f15231835a48c2921c08f03763dea920c3bf00e948fe09d86c1098948f6078814e8c671ca423a462d8c661c2c316523b835648e63a2835aa46f1dcc3f85235814e09aa919c74706b548c68cb922fa3060542916c5f1224d48ae0539214a4531d1c1ad91750a2d489e2b785b0a44b219431852238e8605448c1851690d71fcc43552218386149a90fc78b0f0148763c387f0a4370dfc1d5521982521aac20d84b4a42f211c43447758eea02f290ac60904d547de309826aa3cb02f43ba8630a3af20743fd51d38d5612d28e2c6dd237b21c4420436586960d928d7c4f30a4d46b6426883ea353026c05e51a7837a45e22d6c56d0b5946960c588508eeb1dd443551a38c0e0ffa8ccc09d0179461639c918189b614528b6c4431e05457630482688fc31f8442551558db6158436e514983ae474a89bc03922910a961a782a4a25f19ec8f25125891e469a890c3512379441e0d69184a1df123c8eb4f279e8e3c9a7bbc73f234929f6016912e94f30bc48904a2b8ac2455244fc56122b922761789180913713fc7bb48998692471244aca7914f9222e1408a2a911314148d1488586864662441c1c9235921f61b391ae90ef00d48d447c58b7e1f12433c193224905de3a78176909300cc89b483d8ad2078241ac03522d90a3e0e7828e83b707240ed435d86860d7212cc34904b108e60e68238847b073411e423b839a08ea1dcc36b07711fd60da91068a2f13f428b42d7868e0b5a0fac1cb03e907c60e581f083e7072c0f9425b8692096a1dac36b076909761a4825c8527073c149441f868643ba1acc34306b10de61b3837886db0db420f441d86da1072211c36d084512de27f84b687df140c1f747958fea1e523f9c7f50fe51f863fa87e08eeb1fd43ba418b9092062a3c7c8490f1d1f9e42488348ee721243b9478790921e1a3e1c7e70f851e963f387a48ed71f9c3b547cf8fce1f3a007c83d001d20ee41e883a8ed320f43b4486590ce2192409c867102520164338804904721f4411482990fa20a2401c87d100521c644588889067222c4194821911620823edc88b0fb5213644a884c8ebf22543af4831912a20c2412c8951049204644a88108fb322543ec47d1912a1f4242ec85d10e120e642e88388fcb21743f247d790ba1f5a41bc877106d202643b88088f8321dc3e0476590ee1d923dfc8850f7d14e644185388eaf220c3ab48199106206238cc89b0e31225e44f87189127225c38c4851913a1c62427c8990e31213644987188a73213429c479990a214e23cbc84f0a71062e3cb818a8f2b1e640c547938f2a062a3afc7930315003e3af800e8eb71d6c00747598eb2003a3abc757001d0c261a2830886170d1418544b589fe12d2230c50108c1118e280846287e3140c1f843b386d60eca1dbc36b076d0ec61b583b088430db4210451589fa1452288c4fd0a21144e27e8512a3db06e48fb511f844e47b27bac34d1ee9141e283911e86cb07141b251d18e4a4742558c1d515613bee1a68efaa3ab0dd48ea5197836e465a8b9c74722e546c62df91b0a2770d9c89d513d8aca44f28b7c34522dd448e1a89122a42715c41bd426986a209a2137c35104dd10062858400848b0754122424983aa0922123c1d5048d12fe28384be878b0dcc1e243fb8a160fea1fcc50b07f10ffe28583fe85bf0d3c16f42e3869e0b8a172c34f05c910b61ba842c863f0d3418f4319869a0c6218bc34d062d082e0e9820a840f074c103420d83a60832125c1d5049510be1ba842e840b074c102439186e20e4223bc50908ed11d6284847488e7142423942dd869e)) (q (ReplayFast.packedGroup 6 0x503663f834f06a20d2c9ca8d2704a2502e5a68b4916b60bac6b5483d99164f8c2a682ad107a33046b593d11a4e362c9f9cc7f06a20d2c6a093af84a20d545a64ddf8422084c69d483d806e0ad49ce8c7f107a332c66b8cbd0886503241ec2ad27c614fc2a6854701ba0ad49ce828b28164f446ef8037275e20f254acc7f06aa094454a4ddf806e31fc6ef93f31b3234dc10981df0f3e1f042d586171aaa0d541288286a7a30d341a893d0a81b084ca04540b8072502c01c844308aa4f6c6e1540b9b9610f49ed8dd8a8134ebc0ef5405888635ca645c1d919160e8c2cc8c7f03d208aca0254078d2619aaa02c34f069622546b753afa75e1e8aa01c2511a8150061a683510b8e4f429fdc05b095e0eda9f8c02105514f0e0ee8c99a2c6177a647d3fb0f3531fe9f88c7f2786326464753ff822a03ca64cc39d19314ff66a083d71aa14fc69f88ca6a7f744641da53f98ca647329f8cc7f27864fe49f88c8aa7f331fc1a783510b1a08340089212a7ef1b549de53f585d22d229f9cd89056a355a9f8cc8f072a32629f7c0d3069a0d3c9ce82a90caa372a9f6c2bf058a4fae2b786f7273d4fa606880d31a0e4e7468a53e785e20bdc5b053bf869a0d3c1a88247277e09129f2cb1304ee2c62415c81310554f8e1a6834f27c3037415453df820a4cac9eed12902314f6e0b380faa7b3111422d84571a2a347468b865327af15d49eac6f30ce54f4e42e866aa7a3019c12653cf80b201f29e6c34d06a24f2e2e8807304994f262df83b4a53b4a743ea53c78c8e0db29d4c55d27514f1628180a10315279e4f382eb13d14ea632493a8a7870d3c1a893c18b2e014410653bf8a8a006c10653bd8aca07848b1911ca77700dc2b593b986f21ffc3d281e0a76f1e6c3d1879f22321da442a83b500fa10342ef53b580b64e929d9c0610b7e0eda9d8c16b06814ebe3fe8378a75b05ac1a6834b27571bdc1a053a98d22114c33553a78faa1e1c08c53a58f461da40404a95869e0d441a58bc105e22a529d1c33f15d54e861938b6ea73f194c339539d869a0d3c9cdc0e50cbe0aa29ccc04124254e5e0ed938700f9306660c82f117b94e561a6835127054e4e021857f06f54e465c48b6105e22a129c7cb8905d22daa9c6c34d06a24a129c5c2ff16f51f3632480d123560a443e680cb0ef621b407982f70cd546ae17582e927150bbe32480d105de0a443e680cb0ef621b48d580f285df0bb4177938b81e6480c335538980b202028dcc5bd23714e1e3b2879ea70b0104941538380ce0912898c03301e644c40ef4f8588ca3e129c0c46526ff162c1c8537d90ba1e829bdc04106f54de6324866aa6ef194c8ea534989164d229bac3450d5a21329b9c7d10fd1225e3f988968cbb07540e982688cb3197432c46dd8d5a1b729b8c03303b54dbe3a79220a6db17f4209827b0c614dae0e193698e9e17929b3c19121554d9654c86a2a6c7065426353618e3a1ca431d5309836e02749848518a6bf023c0dd81728e1702744158825102620fc1f8870b26a14d7609d86c1098546f639c91bca56b06cc20892b4a6b7028c0528028a4a31d2c9285237a46e0d729acc1270d5a0c229abc1c5111114960df8524a6ab1d1c9a85353835220fc422875f0ee204fc05d5351836e104428c534f8d02041c16b432f84da49bc38f832ea69b0c9c5bb534b89b605429a4c105268f19ec2304b4189b62d02448c32711214d167268e79043e38729a1d10900520a5c1705341865a49ba3c6c8650f1945c603381d522e14cfe2d58232a67b06b409484cf245f48bc28a40e385e2038a99dc2f1020619f416b5339976e127c5465337951a2ed45b3859f14f144962cf81ad09b219a48924ed1828e05247685335a66a2ecc2678afaa66b133426d8af2a65f126c9975333822211da939c1b324e54cc60d9811ca65f12642408acaa65719ec34e50bb86fe42ea071c1032655038607180e103454cb62d183aaa6571cfc0d9849d24e54ca60e093278ea245e2992c33b23354c8e19d8360a64316a431e531f82620ccc0b6531d869a04c40d14c3b89d2149a536c131063929365268407082630ea526ca6d080a293298dc13307821312963c2490c164b1a98cc08f0189490630980b307fd04be09780ad24814be608392f8a62f1f6c3f5531580ce4c4e2e38248a62309240358067018d4ade19b92b6a46706e491945b589ee1c022d9c5b30a7616d2987c0af040209b2089c1b709fa02f43b687710ebe21140898518a5f7184c97d530d84ce0674172530b8b9e092a975d2eb029d4c261f7930790262112980c4d703664c02982c11108e94c0e1408b26a60312448dec515237a1b6a92ac73924a94bfe8fd826ca5fb0dd41b984c0a5f702cc13652f98d020b5297bd113238247da09cc3c302721312979c3bb25e520563ca8814a5eb1e3c0a752f38e361c7c26292f1832e42aa977d17925db1c7438f92dea5d71e3c3ef4891824e1ab44488150a5d300e432152e78f221b6a972c03901254b8e1a287d90ebe0c2407e828b05c14b860cb84c4a5bb07dc13482670e524b7296fc1f704da4b760ce82e2a5b7165c0288390a3ef02cc8fb52d980fa4b5e3b587fea5ab003c3db52d383d2166411852d18ade0dea967c1bf250d4aa61a692a8a59b46f428a52cb832e0322964c7830fda0d72963c5d121554b162c98390a493) (ReplayFast.packedGroup 6 0x32ec65880d1051e32dc65e82cd0426077c3cd87a701960a4429a86450c9a07d46658045008e33142c18ccd08a2045454e4583869a0d442328391239a1514010824c851f0a3c6868cbc8a671d7c3f4428f81a215ac01b844508ae114422d8ccb19a2333466b8653197a31fc166821303be1e6c3d380cb22320a4414785370a6a07c40fa8237008a011c6628465071a10b41f384ad09720ee4664416b869a0d2c9dd816b19c2115c22d8d631a1e359a0b5d3bb0ad600dc63f8cdb02d614cc22b8455087a33ec6808cf10ade194c33986c50dea338c67f82130b7a49140ef4533a776336c0b5832118fe0d341a78351069614cc222845b0b0637646e98dc30ade194c339833f1afa0b345af8b6115ce2dac5a4830503561d0412892c08b074eb4162453398fe33e49d68d010a66084466e4533889e33d42218cf10ad600dc63f81df0c3a1e6c29985810b0a4464675846507160e441f3801d085e12b425c8ced00c20ee20b5c16b0b0518762b5803706ce31fc0e5864903be1e6c29c85bf079e33b22c1cc7f0b0608542b5803719c60b340ef879b0f4e322c0f8416b98fe08542b5803708ae116c0ef879b0f4e18740b58c7f0b0635f41668d0303e1187663f82150ad600dc0ef879f10aa0c841a6834f06960d043628d110dee1bd46be8dd7059a16f42ee8b5f16c22b9c310861d060a06ac9604d1186960d341a086c51bb21be46f085bd0bba18846aa4cdba72a0d341a58cdb08ae116c6978d371a1f05ac9d54d0d98fe0d3c1668b649a0f00dc9dc4d0384a2352a66cd3c510a132d629882be994f002c1494c8b84a233725f5c7410d3a0d745e8c7f311011e6614987cf0f312f0e3a0835c8f930ca45bd455f8a6234342af8d088ef303d43bc87fb06f1157e65a87c90abd2bf601c8a9581be03ea3e4cbc300722a546838c7f059a1f2468e844308aa345468b80df27b51f2668d8bd11a2a193406b843d0522345c3e4816710aa2fac15d8d0b15fa0bfc68193d1191314f45e7c54d0ce52bf61a6834f06962f3c5e9832915f92fae2b186c5272a340c5ebc5bd0bc52f4668d87270e42066406f865308662f4468b84c5279a340c5eb82bb0e012f5e1a6834f0576342c36a82ff17a52f4632980df0866346c1a6872f0e420d3c15d8d0b09d6344c339853d0ade4f4468c86391a06187c17f8bd097873364222845b08ae345468e8d1717861bdc15f4bc38ca6341c63f82cd03d20d3c1a8867327da14f468c93d10436340c682822b04a22caa54aca9527b2336254acd07069a0d2c54a8d1d08aa345c0b3915b05812a56a008d0318fe0b341a6834f06960aec6858d0505fe0d545e7455f8abe32d241ec1f10a6a0a422afcd051a26341c63f82cd0e5e1c841a7855f1a3618fc3128bea8abf341c63f82cd069e0d44a008d0304a22f0a298c83d0abe32d42988d1d055e342468593951a0631dc6824531907a157c6868531196a2a549f18cd9006a0d341a782a9019a4e7468a84430c8e322c335913b0ffe1df40798bd71a112a569ce8d150886191c2a693d11a06322468d8a95194d33963ab8776994f0f641e88d171a2201842df84af08421f1c1db4a958a9a4f44681939d1a2a110c323800527d233641568d091a16329c3fd885d1529329ea0a8d14952b19ac54a8d04991315349e88d030b7a4e7468a84430c8e322466c82ad1a161b44336886f10aa4452644d39d1a2a110c323941110e619b4362834d06961b443678d0b2762345a640d41110b2178a2afc55f056214c49ce82ab190232246b58ce31ae6329c6b44c8999020aac2af82b3056214c49ce8c891982362c9ca93f31a4d32266448cb119ca4e5466d8c7719b9322639085d50e4e1bf46448d0f194e32fa687c34b272a343c6928d1f0da20d545c54d0f81a6191c22d803518fe0d441a58ca71a7a094466a91ab169933561a783511691329e8a28c8ba82221ca644cccb1b1e4e546a48c771a55320615582b319ae36646c49395191234da2afc2b3107a32042af4c8998ee3552640cc8b190233546c382ab1b2e4e5469a8c771aa132069c682b10556320463f83511912338c22d8d3b04a22d42644cc8918ee320a645cdad271a349c1558d8b27e635aa63bcc7f06a20d2c9d74531907a31fc1a8834b0a62159c2b08d0d1b5a0aac9c68d411b1635ac9d78d268a6320f49ce834d069e31dc2b1855f0caa0aa415982b5019a34542988cd88abf31fc1a8834b1a3a3784155938d1b3236246aa93af1a6d14c622280350abe158c2ac852f0a6231fc0e5834d069e1954154801d055e0acc6858d19196a346ca008d0319161ddc40c836d08be0f4468880610eae011c9bf8d0e991703d40a393d51a2d31de68682b31b6120f69ce8c7f107a14bc2ac856b0ad215946cf8db11b5a0ad432a8d6b19ce084c01993ef26e21e6c3d188190ef631dc22093d51b4d31de1b680f308be04542538da2907b322c41e940d18ee504c6e48ca69bbf00dc6ef81de9b9300dc9ce8c7f282e111422b845b1b96370c2b786550ce635cc36286f30426077c6e4879f10aa178c2db85bd27a234aaa0bcddf281300dca044ddf9bbe31fa8a3c379228e177aa09d41319c550562218378a827076463f81e9069e0d2c1148894a7df03349f74bd7869e0d2c17882f717ad50463fe913aa81b5034660540f84223502a06d40d1a81451622386472289))) (q (q (ReplayFast.packedGroup 6 0x188c312845b006a0d9c36786c722761fdc3ff80cb0bf214e43be8de1052620fc3c4867f106a03cc182851710a2040c0a8818b016e2882431cf730e4a1c7c7b888630dfa0d84a238f6b06aa3e245c58b890cd22dfaa23c57303ca1c7c1b0905f06aa2e24a22cb191f0f0be454248638ade15f47c346298cfa18a4350887b10c551060538266a87f289c1928a169f03211443286289ee3420c2b98f709ee73e0431085991ee615f4119857d0e3e0d845c3943b0b324d14592543b97763e7617b8a8e9f3709dc5ac4f738c421c7c1b08b870e4a1bf45de8bbb1ee60d549a686d106523db457b81e514da2c94a0e82191f393dce31085a5164a07947b986931ec13e0638f83611f363dc47b58355170e189c7c04f9b83ca1c7c2be87250dfa0d84a1d943f28823e6ca21d42d16493e6e10c82231f3551062be871f28761c9437e941d063a50cc1118e7aa87f4d34a1e85a104fe2e22a1ecb1916520c9458b543ba10a40b43498223164d50e6053943783760322a1acae504f22baa672cce501e950ce5949433162e06340988363284950ce19283271632481456d54318c920344149542f8c264df2a0ec53d0a765072a16c59f164d50ae07a800b010150a60dd80c0a84f03446f0542596522b6c1948b18a84709f45c3542190f21a729a6cbbd16ee4d341929205170d507e3688bbca83b0984104801b0491506e0378248a8330984123541793ee285c1938a268def1c9438f86f6a69b2bdc9a68bbc99ff111c67f53c38aca4f0a9efc48b27bd02fe0d780be854b154c15254078aba501a9dbc49b276d454e2b2915299d7121c6754cd78e6a335a41ec56110791c2e203870aa56b126c95a530988164c229a5c1ad26954c0639c9300a82b06bc95c5275882249d2897c483225d4eae2c393aaa2b7133c8ad4ddf8906377aa09c02f03bd504601981de999b0d34666540f80620de288ec56322394e8e19d93a2a78b0d249e25229836e48a290cc4d324313dde27e8f76913b1cfc44e5333821a4cca2c1c0370b054d661939358987706fc61d531b89da4c6a948c1ab25214a360d6928ca49313ac924527789da49da8d9c367236522260e088888f8b07343e24177869605da424c1c91091107e3a3841ea34702a48d14d078ad6115c683540d8c422c92a01d345043a088c717540180b216f411d53ffa4de0912982c68b26094fee2c385890e614fce3cd81daa7df136c8e24cd7891e335a9f6c67d05a94fa6114857304614f8e27492cea7b7019c031826aa7b3145c98383f0a7ab18f49e8c3d701894f3609984c2a77306fc29153b785da4cc29d8c7290e4a19848ec53af8a9215042d54c35809e0e32533cea3072a3a5a525c195031e05ba524ca4b1492101c2098c349493292c524840514cd4eb62e483c4a75717042b6855694971044207840314954df62c7838ea6e3012c0d1533383fa0b8a974c40718054b5e75a92c19bf202e472d52bda57a3a9474a839d1d314af67528e92a18343041cc839521b5430686083a321693a967528eb907323a7a752c3a3072a3a92951c50b0152068a899c1b10231236e0e983710b2e45fa46cc8d911b6155a4edc483226520de41b881a938f271c24289da98b713f42808c5aa527124426c8f4c94d306bc0d98a68a4db182c2ab526989ca0eec926d2f30a4e06340c884c50e4a42aa922c09d081a17ec1f852258caa19ca90bc0670495480e38f87250df546ae0e180c6a2d32e6c3348bb6a2b704a48a3c1ad02a145160d5929295af0bac1748ad6a2671cfc9954def90961fcc8b94de18c920a426efc73f03664af49a44dd382ca4ba26e4c2810179370e019913303bd36c639f933c94af3084627840b14ad33162578cc527f536b6008837a9b4f05949724da381a610ec9ff4b3d968a100c59e4d9fa6fa077a6ccc0670491363e96b80809b17106c5d74d878c9a0b341484d738b8e092a6b3c1b90e8e0d748ba91ec902b20541f74d35881602740db926d017934ae0208d1d8aee0dea68dc5c70be9213e34c887b109d346629983589a2f13dc0b84cff8c8e33fc89c4d1583661cfc28a8d1395321a82688c6490cd9343e3ae87fa9a1b01cc2e883c48f5300d43d4913a9a07006c0494d018a0a142425146d9a4f61b6267fd2030cd933ee17082e3053233e60ff85568f531ea43ff4cf581424a8a678c5f10c752b26564835c99db1d0c20a91970ecb485c31847598eca1d62564d2250fdd14962438499093e2b2227ac74b09ea1492675c1050e820bdc934835c99cf1e0c08e4ce38d8204ec18e4ce18b76336e2b191468c97192c356829299af13f426b86691eee2a6434e4cd1866a3bea666c74922d1332e0c6924c9993011c0f94cc58a6e1082660d13d197b016c2dd93b6901f203c88c87a510a6077c2ef820f0c2e16ba65bc6cf0bc2216c3d2913c996b0cd41254cb18d8a1782645c05b00f92a7602d85bb076920f68a2814310e61dec89c47a98efa03ca37bc6710df9187634593328b0700bc6f745358422077a297c0370ad60de2147c56b1bbd07d63a081f186b22f4434e416b8abe14c463f816b1ab6330467393950066034469381f5051e500c0f8452b8ad219240ef829101961e6a147d40f18fd07c6147879b03be14bc29582910f5207c2147c7a7019620f20fac5311ab631fc1668d6a82d732d42af853118fe0d3c01b856b02d6) (ReplayFast.packedGroup 6 0x2e1c5da827103721d1c5ac8155070a0c84092841f15ee1fc471c884723da05e65dd848f173905565c3827116b2184c5c98211043a2ef40aa8321083e1fc4423808f02f1451613f91451709049605385410a761cbc39681bb010a022c0ad833703464714092514584fe40843098b7d0812522a71cc4d917390e16392871f0dfa1c0433184c9173a2eec24793651eed05e657b8403251905563a381b9177a01dc392808f15ee0ca426d83590fe21e3c8a2934b16ee048418e941d1c7101160bd8083164a1c7ca2786292042184c58d8b190e8a01dc59181b9008a055456d9231263a21043c59145162e0cd437b4155a042029c2a0853b0e5e1cb40dd80850116471437b815b066e068c092d48124dd0116810861316362c8c2048b1903721d144898077039215042ac87250bee2ca40478adb284a136c946948f107e210401988110f16077c8ad934b0f362c840c08121024604949ec83ef0eae0ebc0228385098e2c7c213808728d9054e0a9817902a94c7620485172463136458e51c58e5e1cb4884931d034649bc0968201005105ee041817b04ea184c41a81c90e3e288c5c9836106ca45e45da81bd08162bdc1908951065a0cec5bb8bbd232717fc9464305a33e2ed20bdd1c504ea184c12788350e3e0a0450d923128460d841b29179144206942048321065a0cec50b8305024e1ab426d928d24aa20fc42087d90f160c2c8c9934a823f1a8c43f87870237047c0bd811aa91b05fc0a75231906a1c7c8d351c584ea184c41a871f06c20d948bc81bd064209d41278835065a0cec5929423140252345918b17060a136c94681270d5a20fc91891c50fb2464c185548f89b64a348c18154a91b28042068b1aa9170874738544988b64eeaa11d44915b509d613a8b25144609cc5ac4835906a2c94a118a22a91314eca17853d0a761854a43c38f015e099aa17d47700a250ba186c30d058952163a0926aa9070aac1705481809a082aa3fce79043238daa3ec2171c2d2b062438493158149ae0d8926aa8971cfca25547b89d61beaa3cce2b1c4e0e84710547780a20822a3acc050806304a895c67d22565052a2dc0ab28b5417e3a081b120bd51ce1ac8bd10d41511e33e8cd6a437013c23583909b6312746d84f718e4a1c7c7b840b78376023ca234083810602dc90d894d12a20c8438f8bbb1c3a3e745c38365289e0cb419d8339176a288c5bb8bbd15ee1cfc24c85ff26a151c633e810323494a7e0d8849b08064a7aa37c73f0366127428c4d038022340aa36c08d005151ae51082811645519e5488bb7090a2ea213ad46704ea0a045095469893649caa33ca0104f62c4aa32c1b9253d518e4f2827b14fd51465a4827b14295066347884ca7df27dc510933d143d4dce4f28a83152629c454686ad27dd486e05b921aa4f32a1413c8a7ea43749e4718480186fe486c2318825100149e63128e26a0c33e645c4505fa6764dcc1ac5019973e0bdc5bf4fab85d62a027ccc27916b5203693c85188f9b42bc5b34629838614f429d90af28a117e639e862885df070c2f240b7816e17e417780828afb06c440642ef8ae615f42bf81e5056e2c945dd87cd20c240ec78d845b173902de2fc82ef0106518c38f9179031e0694a2783650ae615f4394857f0642079415b82ab065a0cec82f82e1060a02dc6c08d8593ca0a0453b40b78bae14f42ac85f720c240ec78d9019016e19941b380352276073c068941904961fdc7cc8055019614e43ab81ef0521360617882f9162902de6c090611b0a40ec78d9019016e3eaaa31c2ef0bf215cc0f2943b28c6517ca3054638c4a4122a30ca7704fe2a12a2fc2f705f22c62a2ecb6104fe2c52a2dc06704cd51669058518a6070dfc23150ed950a0a0c4f2505fa6062892810d02104f209fc5895021963209d45a64f7189e21bea7aac1b909324a7a406c49d253d0bbe2b980830bf2417c1778bbb1ee21f3617c8a8e85df15cc2be90ed101a15640f2905f0e3e5164a2782b705563d54810803508b60bbc3e68b18a8b31c7c394883522f2063c82f82b705563d5481082e1006a116c1778b15164e0bc453b5457943a0a0c5bf45f98bf207945dd94558b4a2c92a23d44728a706740605451819202a430a544da3da45d420f529f8e8e4a7c20f45f98e3e17e4a2781e52899513e0e09178a89b167ca1dcb8904fe2c9a2fcc1e50bf150b65c4941f850628927c1ca251ee709ec5ad4f6d96ba09ec5134f6b8042024a7b4cf6904f609e450c4f69969a0a0c5094f619716218e1418a268bf350b414085a11449020e38f8f7310c60d8439285f901062e1c7b083551ed215bc37e941f1ed93d8638f8361170e50ec7b040838e3e0d8439286251ed6020c2b786fd1f062e2c1aa8f64a8971264689cd130a315116088902b83ee0b8a7c1c56f0c4a3e0a2fcc71f06c21c942be85730dfa17e45c38bbd177640ac1aa86d120c140ae2b9902b05ea3dc60f28b248bf31c7c7b8871f0afa15cc2fc83610da241841aa8b8903ca51127b8c1e51ee117e62b985f8a8930a044fb54478a7a14ec3978ccb01824a8c0538614a32b19f435040838c4a3dfa03fc083000601fa7c1c6d11f053dc6594830504fe46545c54f6f88162e4a7b5c6251edd20d641a8a1904fe280241ac28105062c6233fc131063517e63129070860b2ca41408a26816f034432485bd039a)) (q (ReplayFast.packedGroup 6 0x289c1398b5c800300041978a8e80030cbc05b80010baa1c7ca27836106ca0c84196833b06724dcaa59c10708c152c637c9356a957516c93754a196d2460ca44c0e31775339e0818ce6a7df2edc1788b66a3bf477c28b51839ede288a8a3c1b3035e282a634d183228d0cbe05b8365016e0cbca558c690e3e1ca45da8a23177606cc208873f01c614645b4836122f220fc0c781bd0fb20b8457b828b06762ef49ac832d16ed0cbe05b8365065d17e62cf85f8865f52ac9f782750c2602dc00085770af215b429d8a49257a52841be9489285e0e3c131801b065e508c0d38b23163628043a1849b0a324c1c9224a6994d228945db8b6b26962e5457c84fd0e8614641a38103013a210c9a994af8f06045aa45c40f291552b6510827b16ad52ae38f944f016d52a6081873d01c64cc4313878710fe465271fc2f3176a100c71f8103020a2da45d394a789564c12a52c4e50a41528e20d846098d3126c24f8c6897eb0bdc1748bf4a92f136c194944c8217042c219541d881e2d5c3099419880a2e42609d0c1213518a61cc9032816f507441a8629016d301624f8105292d02de05b9419283a2c94602883518262eea7aac29519a1304e17a861317262ed47aa8000980b507441a8629016e507459b94190c2630140008c13080615b42bc94a0a93f0a54a4f8cd0a9433ae410f8e26816f507441a8629016d527e0ca82e4a93b0a2c14a8b152937040c9f640b7816e5074a0c861304fe2c6c5918409000217542fb8f81287502dea0e88350c5202da7c0c59f03723e0205bd41d106a506430980010baa17dc05b8b1928762df45c28aeb0b46101424c81ad1de1526639f9492a43b4874899549786fe118e33d8462a92b1fa420f549383664a72a48c7430a31523e0818118a917167c7c05481863e2dbaa36c4e709893d5605b84031eaa2bdc19485f3177951a65b38b630812519294ed33b093a4a72a0ec0010ada15dca0c8579045a07e4309937d25791c662cf849f0e3150669f7817aa0433da45118f9b9f362e1a0bdc17b20422e1c1388b58a7df00049c3c5790ada08ca84cca8514fe09e45474f8189323bc2601c40518053d0e33e82f10d413bc63a18f810a313926248849d173d38fe3a39468991f10142078b90902719f4081912c8f3b44a408e40458daa1b4482e4001808a150c0008bbb0c522ed424c871f289e2e1c54782f70c4712ac73a4559970a020e13c8b56808b150c0008045041e020c0ec853d0ab214ec06286290f3a08cc2b88c8f0c2a36641f38ebb1c8e3a5440985bd07e6188c7554c97969a0bdc53f4c8f83b208a43ce861303f24df4409ce951d3e0e5c3dfc4ab1d691e76202840f1722184c0548b57019209e40e08b848c47018401b8c8f03bd003608e8007a2521a72000c083008a000400680071446184c5ac8277170e2a3c5dd849f25ae160e1b284aa850b0444171400d810601140008007050a2eec2b88b930a7a14ec30a8083008a00040038a23080e093c10781c90ab217dc75d858303be1e6c3cf87c110aa0a1c3a08f430b7a00342ee4285808a4d9404140078ab2083c9b285710b06077c3cf87c10f36446488b879d0c46189438f800706a6076429e85f70f7e0f9c3098f831bea2a74114836522f207a40d2881313ca0a14510849f0a3220fc8c481df0f461da48a2807d013e0972409c62504f650047238eab077e09223dfd1170c4a14f429d8615049e37d4a008f428f4f103c510479da70e001a38cc73d14f108e601b81de80bb124c33486a2801b445c28187c5047608e4006805d068a1ab41f788130e3219dc33c8538800f1e742ac820f26ca15c42c1942d0ade3da430990c3049e3d0c0ef87a30ffa1e6c88b800728023bc4775866910f91e767b4861321863aea1c0cb7d0506286a132c28316fa325c5c04001808a020c84c826506a601dc1078559151e288c0d7800116b2026c1b28bb5177607ce208873f2461000651180770bee093c309828717261ef43e187bf080e027488b87a710b61e7405d81df0eda000440883f107de0e043e281f322a239241308e3e800f16f400385e2992f0dfc9224265a70e189403b81d90a7a156429d82650c2a3664119856f1f06391c10786230c4a1c7c2fb836106ca45e419081a5031a06f464b89e5144227dc24f93ef2492289ca4780f11439325e2de86230c4a09eca0e8007192e3af47388c9b107e178c363941884cb4e1c31086251d7209947a1d3e904c2391a132c62527d215c42b7824f041e1c7c0fb826522f2063c0de8f42a83b09ec5ab8a7f279f126c9a8538786ca3aec207841314414d960ec8232a697126c99c400790a6216c88b87a5000e077a918c1b709321464664d10d017516162c28cc8a133011404181d921322e1c511827716b208cc114859903d207dc5dd8b690e824c7454750999ed2011404181d9046608a42cc81e92131430e2098405143542660fb942d0e7a48c27a1c1d90a7e1564397872d03ba1e6c3d191170ffa430c89b8093058a005415482fd047216f486e8f4322764262861c7c500aa01a411d85bd21854c7624f8a78a46343b424f8a79238b2d841418a14a2b706ac194888482f74084592404582f601140625145805e0e149e74e39805e01fc1c2d38703bd055638f944e808b1c7c022944f02f504969388bbc808b05ec3148083008a087c10e817b228a) (q (ReplayFast.packedGroup 6 0x3d844fb932f82623342922c36501013e063f686ff06420d62534c67d02060bdc0d8874506a61c9438f80f122661e0c3c387ed10fe0d6434e83210652198c37e8f60820f21ec0838663265512360fb8111226a197c17240818f7e00045348081091a2e1249fc0e90585123699c8bb70c1218442d594b90e8a4cdc0f482308103020424d848d151124ae392871f06420ca437e8a9284cb1ca406740818e86093ca0e87bf0c121844000826503725244421887b010224ac7c08a90925716aca5c8a808103093c534941d04ca06e4a48884310f6020405387430c2624fc9c7892b02063e04a1b8af9284a2e7a7c0c59f1c7d24fe00086110c1216aca5c87be925706e4a48884310f61c9438f85f7271e2daca34859f1f020c8434f85d50cc61b44a54438386ea0dc449f861d124909965348a85000229a45c486090c2216ac3df94b9271e4cba040ca690102126c87640cf83ee5272040c24f14d2507404081b92922210c43d86090e861efc30880010e5216aca16859f21a238fc8e281f7050a12a2040ca690c260e043a184fd049e50743df85f70e5224ac4978a19036e02749a89309108620fc422878310221dc41329245070643b405d805b288a47141a381030ebe045c0679353005a0202a64c6630cc152e60fb8230a9531bf45b6549d85320b7aa35c4c71705519e94f8283125a24c42ab410f88e611bc087838ea8c30dd41b8846ea71f4f9c9c7534187b20312997d4a916c142ee0eb83750cbe155a534c7bf25de29a45468b6726722edc9f7859f0e7a465443f8787282a45f45104a698e3e1efc30486110c2600042d5934107164cbc2548a69150e2a44545859f217529a6254932f081e4bbca279179037a43442cf8a68a68318443df871f0c261ca41b09179031e06449a084ab08e94bbe977886783ee219a9a0c38f003607e49a0545fa9264b4c8ca54558d4639245445441918a23242ab5433928e252c2ab52cd926e24ec2ab527385320b8271fc2eb23291efe30480010f7e20d4a198609170e182454792f912a646ec8578609164a0bcc3098b93176a126c201874724e603f40818b69259a38faa19c6130f7e50cc13f8b7d080a000430494610b4618442d7943b28be4122a19c7bf28c250eca2f86091b0a184c58d8405000218442d79048a59b183430886130e5250bc1c7944105ca006c151824a820f1a0408387250e5220a43e992cca84b12440d980f1241629ea990c491020a377c995844728b1149629294668f7f45f43df4f9f8aca077a3dfc3650f7d36162cf94548f7f18246c2861314923e7c24d87bea5f307540e99440a59b118497c841905161982351c497091e2a3234fc6a30e121a7a94fc8a9114a155a856c32d06c136166c28a8e9f3f51ac5da4c69944a09dc5ad47598eb2288237bc3250d5a144e33486da823f100c50d40b798d2144a000c6f7000202dc08f8a930bda18249928a852642527237bc001284a17b499086f6821711d4085846e962701ac12446f7a84a02dc93880010c123e7c37b94250bda181c392871f259a15bc37e86fb269642b419084c928be4a7c5c28b7d08061bdc00086091f3e4b349a594250bda1c9438f856f0dfa0c8437d84c9215a517c589929f84e251345914b13970a2dfc0d9851310861e0c08d80f127451bde0008f9f016e50942f686070c122c4c5a682f324e22d3c5ab86f7253d50967cf811f000218249db85a9297218f29dbcb5d165209c45c552f582064eda3c8c6db0f22053a935c10524d54b36a5b8000a1834b3436e457d85ee15f208fc0012992000408f86091f3e42b2060c24900d60302856cb27171209c45ad503f8e7249ca314d0490c5240fa846c32915e9047ea65811e9eaf4304856839d2119047e05b80010c1252e431e85991f3e4bd49b7936b08f23d5c39a9281284a2a145bf8aeb28be047aa12c735293a09c41798ae516a2047e0788669023d3d5e53b945f09921b1494084e5284a3d5a97acf9f0002181c30494d1293a50cc1388b4f25ea2d5aa19c6070c122c6c59192f5880650ca7abc73514ee2b6c58e8b21034e03c402e812925ea21fa10cc2191ead527653b827114fd50ce0dc86c50e4a1c7ca2f94bd0afa210c19083250fa653341388b172866527418d54d18002181c39a8f9f16322a145c28b7d05f212740d985a508061464421887b00ba2dfa7cfc155016d3dfe2d283ac9eaf3dfc1088f9e8433087c10c8f56a99f06cc66b86690e1e4c02a66cb4d05ee15f4190832506522d2c572813106360a2c14a949b169102de05b94cb800253262d494b68def0c8437b54c796fa531613b8b4ea9872d7413b8b8aa98329fc13b8a848eb32e1413b8b5681031d6404054bfa7ba1a72a5ec49d29771cfc28c54b78bde18f28eecb9f16f2136409391dd0a2502de0008609016e4f969f294b7143209c450954b794024f969f2827d04e62d32a5ac29522814dce08882e4865f071492840b7800218249b992a70bde52eca5e94b5065e02dc17c94bf296e1cd49598a1ca97f0be400086090bde52ec05b92a7065e09cca5f94b786ca52daa5fc73525662d42a5eca0116520d943038b1b080e4a9c56d8913121e185c38f8b23251a0d84190832d0bfe2c5aa5dc33b0ded52e62f78000a54f0ce495354b7944209cc5ab54b593ca09cc53f5373964e28941398b5a865f27dc1398ae4816f) (ReplayFast.packedGroup 6 0x1c38f848d09de41849c78b53125e1564365800709de4184246938f16a624bc2ac8081286a3d8493887ac9ec3001c33e8103034e1cf424f83ef0cd203c4a5f492f8cfa1cf400387250e3e06cc24e892f0f5a3d84a1a840f297a210c43d833f0d3a198c27b86fe9ec3001c39e8103284a0fba497c49d036613f433e8103068e1cf400387250bee103ca5e9459253a210c41f81cb0fa621ec9ba884d27da533434e86a70d52034413c81ed0cce24bc3cc4b53969209e45b04b4f8b8217d2534c6ad2601208613c8b4e8f7f04c4199829506351ef60e981d705bd1726a468118891b123427785c9000e020438f87bd0d9615623dec0070f560fbc83084970e7a1c940d9840f0a32377c4218419083621ec99082f7170613b49e645c9800e123427787ab20c20fbc0408001286a172433186730c9649c42ac445d892e4d2422e8821104d192e33d864a8b93001c27783ef286a03c40d39061091a1eac33d873d010200042e485590f7a4f7c17b8b4d069229a43df8931125a1cbc392872d0e3e17dc39486c510460d045c1829502760b7c18f91cf0b96155a534c7bf0a021c942fb84dd10462e0c4a98b6f052a4b0a4a9d3750d5a0c9c44386da9047140490c86ab1066224a3dec007286a020433487bd05ee1efe9388b8a8f7b03c40d381050cf6125c39e81190f0e21fc3d7c59f0d41172600384ef07de50d40789061091a1eac082867b092e1cf4a128a7b05ee210c41493490832106c5c191250b91192e2cf90ee8b9324c449680070c2e05ec392871f0e522e2c2e4823104520b7c9d582ab0df91726000872f0e4a1cb438f91cf0c96155c19085c923c2048426347ab96a609e45c0448d800e123427785590f561c7c36580808f5b2e2c13c8b5c8f57001c2779141052a0a2c394828507de12342ac808100021eac93886728f57001c3d79435034e03c43d687ab0c951eb626e87ac8f5f2dbc13c8b4a8f5b4d64193812725d51eae040927106811e763f8878f23d51e4e2c385aa89df0554040448d8102001c000872f0e4a1cb438f85f70e521d0c72481b3289e41841f7848d286a103c28c883f10220a148a081d3239e0a5414b84ef05ee2d3449885570c162df4932837d0c3a4c6c21944ef800e50d4207828b0e3e1cbc3968725239e074c0d987430a322104438883f0fb2210c43d800109de0c843c9864b0cc613d23c9c7430cd2135c143869f0e1e188436b464b8e3e1cbc3968725239e074c00380010c9609e449891cb1715192e38f872f0e5a1c948e781d3123a472c5ae44efa8ca533c4988b6f1716155c8b793a323a213bc5c1458584f22b9227ac59f0d3d1236003871f0102513c1f781b31c921d0c000872f0e4a1cb42fb872909b203c453d8843107e210441187d910221e2c142914103a6473c1458295091a09e44988b6f0aae4d6430585c117162df4093840924ca053c1be83210c3a1bf420c866308b912365a591f316990fbe5a8827916fd0996307926c820f09ec5a540ed824e1e52040c0071ed20d9404040cf895644d2040c0070e3e3da4a3194ad036602047c180cf094a03b400380810e3e3da4a318f83092e1ca48bc8361031e06f419082e106760cb415782ad1eda19a49808f4f0d5a03c457440cf800e3e0c040871f1ed252b40d980cf01db5144178867d19ae4c8c7b640cf800e3e0c040871f1ed21ca408882e106c20c8419d82951eda19a498086ad169602ee13d8a1681032d4413d8a1c800f18240408a8f0c1202045dd87bf000e000430886130e3e033c5da85ab29722da405d80ed034e1b2c57b40bb97761d0405d40ed8c1202043df800701aa2e74107824f016a0a243de80cb0c262e4c28185f7024a125c081867d068e0a1c43f88790f0e1f44426811927da03b432540cf97762e4c2d594b90806038c5b440078c1202045118b9d14d218240408007151d017e14e831a800f18240408bbb00be184c5c9809d0a0600044a7895323761efc38f8729092e06bc06a8007174e041413280cf177a2da427a8365068e2bdc5c38741020e1e4c094852109ca2eba003c6090102035402f86130002253c4a991bb0f7e1844394800686072bdc1948bbc800f12345b48103068e06bc24b8b93013a140c0039415021e2ef43bf842509ea1d7c5d7812915ed0a1e39a86690d39017e3048081151e1824040805f1775099608281af0e6a19a43ce932a81ab0bdc05dc365170d017e0d784790c2618240408b93013a140c000894f12a646ec4a8894d0f7e083c12785f70e52101c003826516d20d1c178867d020650543bf87850fa220443af877105ae0b541f883ef00be02ec2c2804701aa1ebc3d687ab001e1f943e0807b050e1d04a42884d06060caa132c609129e254c13291ba800f1cd433480cf16d20bc433e8007282929a600087bf010218245da8b9d129e254c8dd84ab151e184c304918314462eec24781b70e7e1464421887b0e5229a45d3932105e2033c5b44a69891a5282365c4f324410c06397872d01b203ea040c081215e0c021c0c381152212545cf4381893e0e02180d24521da4914a16849f06010e062498a88860349148769245285a1cf42cf86130702140c00086110c1a519c86187bf0bee1ca4067938f238a0d1c081867d0bf246542ea887f10f222043c387d1109a1fcca0a93ed14320a2c0d8835928ae0c043658a69142e))))) (q (q (q (ReplayFast.packedGroup 6 0x476433786071722140c4978b9b01e21e645b3810302321dfc3e8875f27da0484093828b19a22dd23ccc94712964764394829924e64ec48a080fd08322e9408c86a9a2be4d220d2c14102460694333c33f011e13be27b8ccb26bd107e27b87aa834b048c53680010cce4e3c27786a90e7e1c9438f87990aaa19bc0d2841e8f33181430192cd1532040ca1288f311de4762354c73f0102208457b44ef8e7e13bc57546678102001c00087290f7a199c3cc86a89273463406247998e4a1c7c20f832123063e0c3028603259a476447991f31251107e17b849d0e7e107ca2687f10992211c3cc866f0f5717c490147998c0a180c96691d914f623ca354c2f70e521cfc0408af7173a47cca128b7701fa24e2333c49d0e7e1c943948b8712622bac8ec866f0532198420c8b7f14f6210c8a0882926922e020d2c32116a5048e5368081000e00042fb8729034a2ed45c2894712962ee4303874105ee06c48ec8b910a06048c3d58b75064a0d643f493750cfa19ec5b38ba503db044493941238a0619145c281b105ee1d041a18bb916ae25144a485f715ea0ca41ac87ed0fe21fa43e9887b23122eac5b381030cfa417c9f693c526ea21340f681230d521e64333892f0d392eae05087250bee1ca414c927305be03f40ca81e9278a09740938235063e2dd23d6c2e105be043410447918632506c18d41a5893a1cfc5368081000e00042fb8e490c06181c0d2938f0f221eac12387ad16da2d745cb84ab08063ecc12894928f5b06cc3d6889719ae19f45b0832516bd1eb639f84fd0f5a533c33e8b7f16e64dd4a4a47ab82620ccc49a4791893a1cfc0d987ab2326335c33e8b610c97525c57341a5810229b4724873f036613f400087250bee1ca487787bf034a0bdc3de893117162dfc5b791d909ae0a647bb9141107e192c5c041a5800e02045368e490c061c9487787bf048e181424e80010bee1e440d284b3053245042528fa92716405a0d2c49d0e7e06cc0d2889796fe0c945b94791893a1cfc27e9195053245042528d771f52405c44b8b8b16f62eac20f83070f21225e39f84fd299e2dfc5b98897173143be0408a6d1c92181c24e873f036613f400380010e4a17dc39490ef05ee1ef45a6893116fe2df4575834923b2028453d829924e620fc16f80fd032a46240f4875f04ba049c11a9480a1df02045368e49093a06cc0a08007000243bc1909183238a2e2c57d8b7b23e62e828e2c73f2326069633484d719ae3ddc3878843108221ec438869f034a1b5a877c6050c0612743928729232a0a649399141032a063c252902721de0d028cad2cd299e12ca8c9cb7f292e2bba8c1c6030e4a0a548b4c9350632449609b8248a1df4c4418f4e49893a06cc392871f170e2ef45ce82f7292e533c66b8af706424d3433e87bf16d1377e0ce80c88f571eac57d4a99924a24848ec4a6d8e3e513c0a044b392ba257c2ab41a58baa166431e41418102001c00081a527ca1d6463490610966288c50c860705ee050450a811f13b706cca5e8a991c910506303811f0281225e356841f0f2319ec44b41419426181c50d80a105ee229445491d90692127438f872928ca0c840a089f70f2250fc93982990cde47c40888109085e4ec20a0c2f7028203f493944b3800e069463490610eb206cc9f280811f36181ca63840b297a210c43d84b3271e29b4724827716c112ce00390610eb206cc0408f9b0c0e531c20594bd107e1cfc2fb849d26120ebc04e84fd00021c9439487bd13b60bdc5a689310692476493980fd032a04443af8b811bbe1064259946a93b71ca43de800720c21d640d980811f36181ca63840b297a210c3e9849d0e7e000439289db04ee519448e94cd16ba0c848ec9273053219bc07e82c301d251624edc7290f7a06cca5e884310f61c9449891d924e60a640888b811bbe276c20c94c8a0c353044f24c6998d22e220a0c49d0e7e06cc27e94bd28ca516441f81410ebd3e0e3378b5294db06cca5e88430f061274a0a8b4889df2dfc2778b608f23180c392813114da0c6c0ea824905461e427b6caeb04ee2b92724c49d0e7e517a5a9c5f10df929a60c68362926b180c392831b063a075c14e82490f23008c8ec45ff8be21bea0d2c71f234e24bc040871f22f20d840d283210bfe2eec5128a91173e2edc57c860701e22e54205832d23b917fe38f8361064245e40d285ff151a2e6c57a80f1065a0cec5ba8bb9024e1ab439a916909ba1e422ffc71f06c20c8449780810e7e24d446188c7151229c453d832d06762a0c2ff8a92926b1c7c1b0832106a624d457793a3065a2bec574866914d124d639f871f06c20c848bc81a5010224d40788a7b23c2210c0bf94ae92730a54170493586422e7450e89351272181c196833b171a2dcc5d0840b232524be3518a911c922eda351c6a328aa2e6a410cb9d09de2da23d5cb6d174213be08194248103001c04084ef24f1192e33d93748b6b20845be45598e4a1c7c2da448d832a0c7a040c0810c2e001c24685470a9a18540548559038603222acc00709de185c24685470a9a185404085592486001c277892f20c24f9c246829922821eaca1a849d0e7a1c9439483ef14f6192c42186631052198420c9348925f001c277943520c21cf42468729125e2d4c14c82e107de03f4a124f618366335a3d6cb6716ca533c5b6448d8102) (ReplayFast.packedGroup 6 0x1a6251bc29515320c6a51ac329145f19f41758aae945328bc5148a3493cf28dc4f382f705e228ba51bca4313e60ba451b4bc184f62f028b4c18d0a4d2f1613b8bc4945309e451450ef8e7e104493a818524612eae31a8baaa1834ba451f5017831e0b8a7d4c62711393e6e3cc8b089f07208417588ca982f1cd460b4ab9881e101455c4f8189b643027bdc1c31ef520363a28358875720341d54f71806e00cc7984ecb8e820d62751d0730c4241c2622cc450c4e188475d4c459d7218947654c1981520fea557c74128e5014e052805295472a8c1758aae97eb2fd460c4acb9d6a2b16760839d1d4529ce0dc81ad036629ca560d333268511ee23d8489093e1254622447b95822b1423d8aca94cf299c75a4f6da60a14927abc56f0f2539262c7838a854b4ccc1524ddf831e377a581caad034e2c0a5d5c56d0f251cb639787250e5a1c7c5d54d7780ca018c0d14a099416100c5044ccb80960e3a609c5cb04912eae8e7820c96f70aac18f4b53831a4b2a5a8c29519a22a660ca82e094db008407d491d85e224724edc2f7092e1e624bbc5f11ee10b9607e82e492970dd49ae89d49293172c1234945803602bc9374935a7ba1a8248ec735034e125c078866902a5190e01d864291a31c9438f86fd07b21bfa44bc3330cff0a7433f482f85e2276a410c8d105e225da3d5c1d503a6075c986479da8462bda259c40306fe12cc28c46a98b0e16ba259d30724c91236208811e82833d5c609412387ae18f206ac1d303a208a2040c4250cc1001e06a8081151e048c003800102824184246928114e112361c08a91150a4dac54488c9118a4764394848d150219f417581a524e22a4a0d2c1ab065222145e8828681ab001c06a8b5b01022eec3038b95014200044ad895723b20d240918729028231a49b7936b070206949408af8834b2e240d88b9f0a0603c4246938f16d61e640818bbf0232139c3bf8bb102521d7a06ac12301aa4a0404080070e3e03b47cd86cb144504962a3854d0c2903b619c919e81ab0504091800700021c9439480d50c0e069409282f727ce1ef45a6893115d62df48ec83490142069c281866f053249cc8a0866101fa06545c0841919a24d245b780ed105d04960d28123028249c406a8607000e000449584970f3a03c425988210e821aa433787ab099217241908323024a285c13b8b4a8b93069c2e483588d531814301800700024a7c3548277123120860d38b4d16fa2d841a480a10a06040c08c877f0fa21d7c9f68121024e0a2c6688b6e8f3b3db44fb44b3800e1ca43de892b092e0004392871f034e03c425987410d5219bc939829901fa04440848661226610bc3c184e71f011aa63028603000e000494f91d904ee2472259c7250e5224c48ec866f24e60a6407e81110cc204645c084190d51117693889f683db063c29341a58246050406a800700021c942fb8729034a0bdc9f38b4d125a24c45758b7f17160d248ec80f109ba19a439a9273032a04445c0867b104611745c1841909ca130a0d2c7250002001c0a0812301aa180c30385f70e5206947b68aeb15ca2bb447988ef15f62bbc4fb83430e8206c4050850323b2125c0e1936b2622123457381030cfa251414341a58e4a000400381410246035430186050c0e069c0f684b30386127c9b784c926220694190834110422e2c5d08b6d0e820d64078879c9043069c41080f116fe2d445c692cd16ca0d0c44280a10a060a7408187f1063e04840c54821834e24d45bf8b65110a1e76081921c89672084495849701e224d20f6c6050c06048c00380010e521ef44a481c3093e4dbc9b584c9262207b4259848da4e6044425341ed8c0a180c39481ed01e24b346ef927283db069c30286030e4a1ca40f692cd0f3a49cc14c848c83db1cd40d3872903d91e765bf889716e61e7444249498e52001c3de81a7000220844958735092e03c40f6c6690f324f7c4988b8103da47624a2c87f10f2062c3e8937502424fb4574828b063d069630286070c0606940788b7f259a2e841948125128906963028603034a2e2c2598b6d024a040c5bd9133243e47aa0d2c1a70c0e06940928935112e251249ac735034e24d24a2c1a716fe2d445c68b6516e60d0c44280a10a06040c0938532926b19a43cc815316c124ae5bf8b5104ee2872410d4c3144d04963018725053a45a206ac081000e2e1c7cd8af701aa2e745118497024a1e6607881b10652137444285c98fda1fc43c1878f0b9109769be8476834b181430192cd0cd2181430184b315321cd40a9c1030cfa52fa0a0c365024702040038001028229b40918a8f152229fc49793191512181c54380a1151a1cfc46288c923b22a143948a7114f61364421882902a62a4c33781a5289a0bac540829924e645049d880fd151610649a341a58cde29c42f8892a82a71cfc53d884110e220fc8c484d9150a1c942fb8729292e1bdc1758a83053a2a0416f82e103d2065412e8235063d048e53681410102001c00081231776054c98c8af882a72e240a98bbf12ae256c8ec8603176e2e7c8f98b79066a0a7449a8f751b32332a0a9c95712b647643948bb709b62e241948747036624bc5cf8515292e03c4420938f0f16054c9398077031e514a091ca6d028202040038001024606945da8b8516ae1e6498c8af48f33181c5c880a103620bdc1a189471296)) (q (ReplayFast.packedGroup 6 0xe9c1ce83cb09be14ec2bf8c7d0a7e0f1c30f8cb7198e0eeca6a4cc7871632842328c9e996f331c65b8db4a9ab328464f84650859534e6e284651b99137e26f83c71949534600e80faa99b0fd466551d7a3ae32ba1d9c50309fe0ecaa65c4ff09fa533220ec4ff0a02191c20e51d7a3ae20de64683a31951137e27f85010c8e10fc26f88370839137e27f84fd0d9e10fc26f51d7991a0e841ca94cb194215cc29f853b18fa324401b91d7193e11941c894cf803a47328ebc4ff0a02110c32391d710f9533636784dea99715b465651d7a3ae1072a64c06300d242aaa63c50309fe16ec1d843b380b60ecaa61c74f0a4119363268290a9831d341b054bd887a4eea1dbc5bb076d14d62b58534a453136c1949228929325249e590aaa257127c89554af893e3d0aa4ac051292952a619f8702a9431d3c303852703220ffaa4dc001220943ce879820ca92b165c1c7530b8d0e11d2189c3132615524e304912328ef51dc134548d8a8a14f42d85485872e394a32dc26904d602bc10546578cb6195c39854818d061cc432d8476a8ef02ac12554758ca2193c39854738d56134436b4d7b81ee03e48fd4d799af635e40d1546d8ada16aa8afc0f108fe04648af8460a8d70d740c287ed0f06515aa0ac1b505d24b24a0a5237836a48daa34c1c30ea645e254ec19d07fd201e6458807153948de91b80bca8cf0a0c7c154658c0e518e3a78640a8bf041433d874106ba1fb43c1882910f644cc9a484470d39118e082848b08c5515e0d7811ca8a71d0ca2954558e2a18c2a29c1b7082a14628b9c2f722e501fe2f092af00fd51460278390a88b299c5659437807a484a59bc0f9012205d2597d4371cb5280e5018b2f141a09dc59b543fa01a40442248ff0a86f397c1d28e50a86b17141e2542f8b261cc2a16d3fb0b55508e98685b2a83b16341144b2d87c234741ee4a03965a0a0c13c8a02965b2cb413d8a069c934b6c13686131c91506e0e9826ea7db06d41ad47b98bfa096c3dc8ad78e7a2b5a9efc4d1083643925e7c575179e17d29eec37306de153c2a085f507b54f26329842ca61b08a42c685aaa61328745bf828317393c3e787930d26113e3e2a38cca9e173e3c7f6901108b63c2a9e2c2c9057e195415453b18a7615142fa53ab89a219a45ef53a38722012c85543098b8617d216ac7ed0fd21f4c3ec830905a94e5e392871b0c752fce39e840f17e54e2e35a8a1ea2631c9438d863ea093169c2d4917ea08315ac22280d3226140ce2c585ae9e0305140a48f00937f0dc44df4b03a0660e9482446298c522c0c81d8395208120f6016883ca25f132c8974afd82ce2bf28f9c5d523e5305e39f8c16a6a71ad4a36467f8d7619fa991c74d264549ce3429272a6a30bc4a4d52658c024992975c5652825225e35d8896850b1a2c14251f18b2e51da407c565101d20562818814a3cb104c8f2475b82061d6a809d1f1292116462c8942e938f3f4c1d18fc4937f163c2ab48e78e7e1452470c6930d2a1a5c80944838906271c47344838906238424589be8907127424188d89e1f4c2422784511e1d08664e289d1083626e210ac21904293ffe7938f4708a210dc7a54f078e4a1ca423b819509852cce9758f071665079e2bc81e69f1f3e3c78784551e053e3e22c84571fe108567ae8fff042a3e3a103c591040d450e8a19052a69b0a547ba45c981e217229a3cb1914ee0bdc5935339962a2c8c53b80e3164d47468e88b848c5f18bc91c4ceb963251945914b3d967a10142078b3a90d706c4675462f90d618ba99bc06127913c768b68b869e2f2dfc577832316e53c5678a8f1d08863c5a995c3d50df54c6e98d8e2f1c2e086c70e531ba63608841098e3ca63739e410a8e36a09f4c6c22d8445209d4c6e81e844720694c4630f8e60a61b403422d8f08a6133fc47f584531e054c1e72f82211c314bae599844708b63fa2974c6470cd94b367288e57072a394a965d279258712ac72d529fa4f2299a94ece351c324a4e1098e4ca4f3395c1d08e50816f06b405b526f800e49b672b8e5f07463942922cddf16a603249518ccaa47b19c433791d8a4633a3473f83a31d09487e1758a9aa14b156c2b190a484c309846095009a01249c4003892f1cb52f7632f8bdca43b01649cb5219806638228f9c5631ef129d623284a294e729d453951f18e861d92818c1d103c600a25eac2f117a93eae9c78fab15212c0e31483a3073a40c2539ca73160547ae070842ea3bb06c417b867b155d45b68ee8af697e752442cf876495af167c3184aa195ae2fcc17b8aa09e933d242218f32980751d42078c02a01349c42554f838e8a0d72410cf8305ee2082317c7450c5d3c1e8b68f0697e32fc41748ad48d273f3c804869320193bc62078ef0a3c303c494951d1a3a22bd28eec32316ed47461918b74a24b2a543304cfb8f7a33ea67cc7bd02220a149398cf89df73dd48928efa94eb29cc0d881ab14e9472e15482c68fc34a343f0830a97e72b5c5f9430982fe0c228e2c669091e135c8de5195893e50528c0c4dd24792f0639a849d23012006209859f0cf604144004a29978228a28c9c4e9249d305e3a08c16a0974124348904aa31b4114868d0d50d2643428c1c1b90a312f161c7847697832f041418bc49993332428b4d138e7e19ec2418d1297bb03942194bc197822f7254cc84d0d8e) (ReplayFast.packedGroup 6 0x2c2c2788bef0186138426f8caf09fe13ec38f87210a3e1d3c5d18b1101c20ffc8558413085e0e1c62485ab15692fbe0618caf09fe06442f2874f0e962e8c0548bcd9622104c5d8cc4918c619a46324ba38a0613fc2ae8c1c9623294c531866914c92c2e27e84ff17592ad66138dcf078e113c6d54aaf877a155a526ca4d1b42116c6794a4d8886293252ecdc70886111c52e4a5f87f20fec394819d08ed29362238ce88bff17fc28084fd09d631723c2c3f91832181c52f841318b11af61fc83fb0e4a4b822ffc4bf09821c9497843a98276498a061c0c309550c069348c2c829b13fc2808ba2822f1d2c5f740c3818632bc08b84e509fe140462a84f1188219a462b41178186045c0a6924d26ae030c23c84e10a0614046158ab517fd030e0a6847909c2137c65785030f0a17fc061830126ae309c557855d0d7a4ebc2d585b30a8a16241d48abd187e2934603922119f21c6c5f3924f05d23e6a35eccaf0f0a137c2708479029a17fc0618301184e2abc2ae8503259e1d3c293818d25fa131426086bd08ca0ea455e8b09187e03c426e8c511b520e546da4aafa1560fe40c883870a4e1d3c2d54301995e137c2708479029a1e142ff84ff0a361394279855d22260c043348b0b15a62c44078893505ee05dc608430189fe2ec2061ccaf09be138423c814d0f0a17fc27f871f235e2abc613851d09ca157488986071616318c5688b0f082603c45318cfd01520c0401c80c29617138465784ff0cd22b4c5e68c65225a104c608944f14c9157628184ff0ab92abe28184ff0f262eac30b8607000e35146a98561196e19a43678c3109ca35322ffc4fb09e249449ab8c27032217fc5578b0b21552abe28184ff18622adc5578c0097df139c8b493528f0b1e1428d851d09fe2fbc272944f264e2fde529841318911ae635c86bd0aad2fbe3c284e109ca45823c2c4e10a064d5c8b0878524d2308a3c2c4e108f24d5c8b0850324d21e12402c607215510762b4843f0da64ba20a6c5030a0220140a683bb09c2107461584fd18524d5c5ff8479156b2abc55a49d385ee24d2402c14d0776107426f8caf0a0613ec40289d317de17fc6118c3f17ee115422c84dd0d9e31445848daf27c62ff69d8946c97ef10746524bef900a05341dd850309fa30da59ac3730976109463c49d3900a05341dd841d09c2137c6578503184e308a402c14d0776107423c84e109be32bc281880513a64d5c613878493a7140c27e8c27183d2016255814d07760f0420e837308f21384281935707521e165fe8aaf15650ea627d84df0bfe4d5c2708caf0a0619a41d48aaf181117fe928874b0d6a064c2ff942c8753140c27d8abf11a649443a586b50b7e064c39889772859053620e837308f2138426f8caf0a0613fc0be811709564d5ca579161029a237455b8ad115560ef45fb86690b7e2b4c9388cf913de2a7c2098a2f159e0c842f88702829b4d5c1b984df0a0613fc59a89d31862303c1de85bf16862fdc1d4814d17dd0ea6a50879318c60ffc20980a914c505369ab84ff181e140c61884e109be32bc0c1817d03121c341be838729a616ac08c936f259e1e043c28a63161e1e2c4029415075202e422a814c97ef16cc2d8858b29412d0e17982e916862fbe67c8bee966b0dcc27084df0a0613fc6598bf705e20bdc6008b3517b20ef43458cf8926b1c5c0be81890e1a24d2a69c459088e534c6da516188f213fc8b054af883a12ac9ab847909c2137c65784ff184e45866258ac3155e302a6dbcdb7072a36aa896c71702fa1c3417b82790d422f447c14dc581520ffa628d39918f5309e6ea845508b229766d5937b19f9045e23c84e1195e140c27f84fb02fa062428084fd184e314452e8c53259e5284303874f161a0df42938193158e310407881170f0a20141d4844308aa371432b842c955f0bdc5fb4a5d8a0213fc27e8c5126ae30342818c2708f2138438b817d18aa104c5638a5d05ee49c45578c570652490c586441d8a0613fc28084fd083a0f3c1e6912d184e314428d916118a6104c7bd8a5ca2c313fc2808503224e309a896c5030a0213f427283bb185132ce17c8bf6883b0f1c20e8c8c989b1e4c2d5858b07fd2fde38b817d03121c348964be98e520fcc23b441d883a119440ec3951921107620e916109c232bc40e8443193d2c2e3038792903b03a4264847909fe060c0be81890e1a13f462384f309e22b0c6258b0b189a045c3c087870f1621fc0a794af064e2fa4a5a8bf6883b32bc2b383cf193e110c20e881d0ff644ec1bc80311965532e53685bf221603ec23b80dd0b1619842ab5161995e140c27e84e509d60eec60f8c390cd230da63cd3fb0aad29b600b802501f521ce0098a6c8b7f162434185568abb30c43348c3289c3202c2df84e1195e157426f83d506f60f1c0158041008631e464a8c7b18fa32f442445bf9016329426f8caf0b7e32bc2ae84e10c3e1b3ca6588391076215c4399160a3af00ec049510f873a366a270c3a309c23232405c3a31919138665683d707a60f2426f84e1195e32942dfc4590b7d138626f8c7909c20ecc64a44e1901620e465284ff09fa13840a285bfa6f631ea1dcc03d06f5018628184ff00c216fc1dc44df995e475c2bb8cad0ae232a426f910ea2a704f471c510f8afe31f464a94c72232214c8a94cb78b76531c88785da89bf))) (q (q (ReplayFast.packedGroup 6 0x4e7c52f455d87ee207464643f7802e06442f28527034200ac27d83f708d251d439886e108e319cc2bd856f106d0fce1ae8bd10d350c061f98017032e492493481a109f600aca3a892f0ce612ac2bd856f060236921f9c729002e06741fb84770056194c0cb92490ce6030e2bd8470802f030c00b84aa8217150c2aa8672802f49a400b406189ba4b9c8c0401787e600ac030810b21560fec305860706e215742bd837b002e155a2aec02b1eae20da238c56f0765042e015806107e6147c08544238ade19ca1f9c60f070e0ffa085c3f307fe0e1c08543f38056181c1f98f57076736dc1d1910e8217030c1b9802b09f60ffc234846b02160d3c39885cd101632a42b78cfb0b61042e40580c307fe11a4085806108f200ac27f84fb0e1a0ecc3988ca90b9a0dcc2b785ab156219cc2ab832f242a49c49c5896711ba25f44ce827728290ece0c98c750a4e15bc2d593d7224d042e25580c280c3030c030802b09f60ecc085842328e9042e27f84fd18c200ac329860717d2318c0c784130a4e042c53143b38e1a06240be84ff0e2e00ac329865508f2198c27d83b30956108ca3a860707e62fa47ab861d031e149c23894bf159e167c1e38db688e311c417b82f117b22fb4a2784131465108e32986550c8a13fc2808c7f18e631bc06b8423103e31c43e78d86876713fc015865508f212ac1d984710056194c6ba8445088235b41e38d7e88e3450454f82eb1556513c0bb89ef08262b3a1d9c4ff01e20ecc17b82f122822f648d38afe876700ac331871709fe0624386869d10fe1e1ca2b91af13fa4884085c3cf1ef5018688990ab0c0e14fc3c9810b09fe0ecc4e689cf18c616742cd80610c8a32542dd929b298d018629f879302160184656410b8056194c32a86450215018601586530caa19141d184711aba001c03043b38056194c32a86450216187c1d18627195a11c46ae806180c20eca238c6530a7e0dec1e98c9f008232942208c7a876713fc2808d9d1b42330c06b84230f8e0eca030c4ff0a0211c41eb8d9d1b4234a406b84230f8e0182238d3151aa5042e27f85011b7e35946e380d70846206c40494c700c20ecc6ed8d33262a334a061c02b09fe140427e80c30aba1ca430586130216191432a865308e211cc1f9818f0bca2b3424a8dbb1b82358406b84231036202403083b31a5a3664667410b8e52182c015810b13a615ec1bd8017137d157601584fb21560ffc070838713a6147e1b9857b06f6005c55740c381864402070d4750ca6193c0cf84728187137c01580e10ca61ca4a30860b0c1e030c2ab44df805615ec2b783b1860236941d38daa86030e8c1d08dce81c31ca42ae8470818713f493489468057030c070802b294a038401584e50602030c070802b0f0a1d3c38d8caf0a06148c0c681c3098a147c610841314890c0606180e100560c0438e878509be0dec27280110a46063c23a83b1071d0c0601580e10a061404180926918550c0601580e1018632bc28185010bfe203c33483010a4217942738191220230b2180ccaf101e19a401580e10a0614043a58300901f140c2808c1b0f0b00ac93480e08bff00ac07080c30e3e529228fc51f089e112c21c8da90972368228fcda5088611546e084b91b9900ae061802b19420e6c64844e1884a1382015c3b100551386341810e87631384526402b89fa140c01580c309be32bc1c78011076230dc27e8503183e0dec2498dc1088636921d8c38f0022137c20c837b0bfe331a015c51f01c21e1421283750186137c01583b106f60eec00b826507f10ec61d88da5072a36ca1d8c39b0742366a015c0e107761e141c3851f01c210941ba84e109be29741bd80170056010c13286b90aae42ac2db8197098a0f4c28184ff192a32a463e8cad101e0ec252ec5ff018632823c2c0c313a603841dd8a5d0a0213f43c24a5d89c2137c5268dad072129362c58ca88a3f03841dd851e93a732842ffc3a11919147e28084fd0a3e038465785ff188619a462d451f81c2030c238851f0e52157639283f326c611ca28fc0e10a3e0674880451f818611c407084730e464404263c19707ea131a238c47108de067439483fe81c332bc26f80c301c2147c2ae49b585e244aa2aec4ff09fa311c56684951b82110c2238da526f633da28fc4ff0a02147c62a850109fe2ad428f8c57195e19a4620451f956a038406184e109be32bc28f89d306e215741c38bef14ba16ac9b4874f0c0e063c0df8521215611cc1de83bf078e1c8c2df8a4d002e532a28fc9b501860384239818f0bca1d3c38f8523033a11bc55a84df195e2e8c1c390ab0b560f1c28f49b58186140c27f871d0e5217940c889b5215630724dac0c301c21c742f2818f08e20dc43438683156a137c4da8cae926b0bdc24f8934936b13fc5d189b5155d2ad60618a9d8e9613c429049d38a52140c27f8a9d031e06440df84750e520ffc60e8c0118622adc58280f1092e274a54ec5e50e3a1c7c3a58475153a2e8a28fc0c309c22ad2070cb0b17de030c27084df195e13ec28f82ef26d649c40e1871f0e42148c0708ba308660ff42a383c70b562ad66e783a11b55147e58580c3195e13fc28f85210e9e1d2c5e6451f9616030c28f85e5032613c45f784df195e13fc27d8ba31622104c55a860717612ad61ba865707fe42ac2168433070e0ef401285568a3f) (ReplayFast.packedGroup 6 0x27362e39216937f103ca4888431006103c9964861836e52ea315c6d710c218aa4d7c68b26e5267e25c8bdc933b1afc18f497d8a8e14fc2d547af83ee09b2243c67b090e1eba2fcc2f1093e17e23d9c5e30f6646c24b3c127064e05424a4c245015a252249ac2e9257123f6128940091bb0d3c1a5871291a71154a074757833e06840c98199069e0d2c3898d7883df032c0e5864901a214e43ab81ef1bc1142628492aa9137151c29f85b0906f19641544833814e46ac413c74f26de0f6431f462f85061034317481f9f423ee417f8fc28fdf2fd456c46a18e7a1fb43f7887b10ca5154350481d868e040c3ca481b832a0c6a407c75106c1017e35d805e9017525498245ada76216b212cc5f7000e0962404c2072236190219cc339237d1f3e24d85188ecb09ec2fe874328a610543b2470d8aca1c323e3d04f1e291e1e5ee861c8c9b06c496440d781ae19323c2c3dd286a0f923a9c54b0a8616aa38bcbdd26ee0b02389c52327211c360178cc08e13425486a844321950ec61d890888e0f151429e85aa8d830754a0d469b89e64ee233fc3510e9e18243984651852e0b722ffc7250635166e2b28c9925d515ee2ff872f0e42166c31f8d411ad615ec1a782790c732da41748a8e8af731fc1a6834f06a20d2c5a68b610af60b3412382451ab615349f845ff9a824e342bd859b869e0d441a5940a8af731fc1288d268a470d4c7d5451b836206d44f8450b9e023b340a38ed689f700fc8c844df8a12142c23844c7881e2e4a213c443281e481c97443b38ad2367c97443b1a17a110c85b41a581a6111c32384208313062478984431e21062622d84452039060e26d81ad237905f6268889a829b063c8bc40e18e121c1c20d8461096a030e419882680c34764320402b835a48ba00bc4ff002e140c5c7814d09ca4d5c00b850316fa053407084c709ca00ac0309253187604cc2cd871b098619cc23280c280c3053426384e526ae005c01586630e2e1c4c281818302fa062438681a50762308c584806115790ec60a684e5002e140c576814d01c24d5c23c80170056198c38b850302fa062438683b10c722aca1d8c6630e2e1c4c281818302fa06243868061157e0ca42ce84dd1536364c180c2af2281018603083b0834b13ec0a6874b01c2131c928818d07e6119c180811706e649c400b802b0a060ecc21381a511fa27e491e8413160d109e00b802b0a06267c522923d082630821d9c0170056140c46989eb247a104c55d41a5829a038426384fb0e9649440c683f308ce0c04003802b0ce2109c07881a501c20534928818d07e611940c9811707821d2c00b850309f60ecc2cc8b35126a26ba0d2c1a519bd131e25380e088e3162c1c543b1984a30fc60482f7076103860a6802b13a6038427284c70af6148c0c6939f08e10386015814d002e1c4c28184ff030605f438680e1183a14a4600866309e213cc6198b0500c22ada070c503002e13fc0a68529180200ac331871302fa1c3429193b90a42070c55b8b050e9e1d2c5238c31185e30cc14182f706520d7407086d8898f1d2c273852088e3130c38d852087e7139c28343b181e2125ca5f41a5808203ea0a6c0170a0613f45c840b585720acc18d4017829a137c00b81a5016a00ac97986eb0ce505360a684aa83e307041af41a59616053600b874b016a11c401540e18056198c38b817d0e1a187c31283f2816b005c38e802b0cc613fc2a6853f0aa6195405a80e10e9e1d2c3a9814d08f207c43c281a518ce318c5688c0f08262d0c531879924862c3a0d2c0e1029a00ac33180170caa02d43a5875308f207c427f81a522820ec417b82eb153d0ec655582f117b1069600b80e10e9600ac0a68663016a1d4c23c87850e9e151c29f85ab0a361c5c27f817d03121c3434e887f0f0e069455594bf28ae03c451e92431601069632984ff034a31941d88ad2834b1c5c38686630d3a22043f9817d1d960c8432984ff034a0c94263867f15e5131e27f8aa717f60ec62cf89351b8e11046ea41f18e2e13fc0be870d0a02315c6068c55098e17fc0f8414d802e03843a780b5029a0ec2263c4ff0a020c841948325161a43dc5fc43f78db649ec76543b18a0213fc29f8547158e140427f8c5318aa16ac24f859f1b9d053600b80e10e9e00ac329853f0a8e1c7c38e84730b56063c0ce852321560f1c1d840e1961602d60158653002e1c7c38d83bb07f2131c8554017816a005c27e8b9a816b194434d8017005613fc27d86c1016a038493484f117ee1e141a583f681c349a434d86c1016a005c01584ff09f62fdc30384f101c20532360c01709fe1f1c17786c08f8f005c27f926914a6513c3c2c4ff18962b0c23c802b0cc61c5c0be81890e1a18e460546c1a4d2294a34dc52108f24d5c00b802b0cc61c5c27f817d03121c349348c0b158618e46254651802e13fc2809269188118e617b800c8bff13fc2808c0d05ee2b1a2cec2eb0349166e328865327990fde3039475029b166c339413b82761b0418d4017802e05341fb455d87720f821fbc50109fa2e920a6d26902990c0635a84e70e62064c2934061865201820a6c14d002f13fc27e8301002e02a41fb8a610056104c62f86070aba166e2ba856f0c7115760d084fb005613fc27e80a914c2104c62f860728ea48b433943f7802e0644015852707ee15742bd83c709e2)) (q (ReplayFast.packedGroup 6 0x257c39a86ad068a0ec41b883750cd2124c27e89b9070624c40de86d70cea19f44de847712c204ac07e88cb03664c0428a8321107e4a943af8985013607c445546d793720e0c27684c90dae22cc4b486010bfa269446f89d08daf26e449884fd0cd21cd4356834507620dbc1b8837306ea2144426884f108e221c28886db0dae0c842ea861f14be48141ef8751011e2a9a459c9b907060dc41b983751166297c4b88c0912c522ce09589b9126206f426486ad11be22cc19092a491671d4433487350762471436d81b7111e211c3f3851124960faca2788b293731ab40dc8ad88def0c94175944c8927257c4ad86690d5a154c2a08c5d0ce60dc45fc89cb09fe04ac249924b1372276446f89a90dee0fb41f590b48def1cd43568345109a221c37b8c2e937319a439a8c3089272fe433487350d5a0d1441887e7110e214437b86db092624c4190880f13b105f65f780c302f922d61d88ba31832237c4b288b51372514c2fe91ac98cf0dc41ba861d18cb0ec42528bcc986706e439f82f72641257e62e895e985b1cfc1d88c330a212ce662e8b3912bd30862818c20967324ec193895b0d5a04f42a9854118ba19cc17e83b1004e0dbc00c83750cd2060c07d8b3906820d946164c638762129c5e64c6192b622d44dc897b136b1cf42cf89b498bf0bdc0d894668b931d0417b85c89367256c1b883751365317662c8c4b86de0dcc2788c4b07b9316e300884d107e100c2884bef883652ca4d9c67b0cfa26ca455c6af09fe0d144ad837106e60dd445a912f099622dc456867d1156213441f8bef0812297c45948ab8bf617f44598ba3115525c62fd860112e126f61b883750cf619f44de4c59876212ac5e64c5387d2314a62bcf4508863cb25e8d36f17a1315622183951e89314e1b783711e72110c7944c5186e20dcc1ba8f3b1e7a0fa479b4c4b8046006492992710125312680489ea988f37bc8c14c4383665162620c403081e26b261fd20911cd308e1b883750cf6308a619cc33081e278261dc37306ea21349ba86ab11d1236608291329197154c2a0854f0a920dc41ba867b0cfa236430e88ca986f029c3d74c338806237c4d844b38c0212ca618cbf9181e0ec4249859f109d30be9538930985b154c2a0854f0a9250ca5fcc37106ea19ec33e8bf898330dc41b98c1898574dbc9ee48cf86e60dd44674c298e9e18fa613c32723d125e61b8837512f218744d148ad86e20dd44564c2586e20dd408281031229308e33e89149843180466c4c1d85ee43ba4dec9bd0c3a25fa60dc3b1030646f40d988c098230ec45e6462f8bf618ba607c34306920e0c4b54c0d86fe4992474c9cb0752264a249c5fb0bfa26a45d1896a87630ec424988d687630ec4249c495092623a24e2c9c5231622da605c4f3118130262fe89ac829f06ac094814e93774c5c9ac43b1893e26ea0cdc19b0e6108e62b5823887330dbc1b8837507620e64870844321d1300610c8413116d2ffe2b5940897f716ec2b28c9903bd2f361b7837114cd082e113820a90370a5416f82dd0e46206a499ce2b042238ea494c36f06ea3d1c85389259e9e11148714915930e18744e448f388f23ffa46fc37106e62cd21c1c38322fa24c2419c609106523268049234870724c41c1833911e522a60d78dc8903b0a0404e85fb23c90e0e4988bcd17f622a40d48ba30aa615042a785491266257c281809d07064bbc49283652866102c946884b11be207446448df86e60dd4094812712860ea449443839152257c26485530a82153c2a48bff0706237c5d18933013a06a4205928d108a1dc405e4383915224548fc8ba31266154c2a0854f0a9202e41b294330e724a34421878328820e0c10e92b312750e0e1b88e2306fe4bd41c14bff974624cc04e895f0352154c2a0854f0a920d94a19840b0e72332246fc3652865233e46f83a9119d2fee991893097f3260430e89c097ef06448bc4bf3865a203a456c8ad0c3a22da5f7c73f093214425e6c93106722f325f6d3230be92fa65f484dd09b626da5f4c90309ae24225ecc29505812f469408bcd80460dbc00c837301260f72274c4e916212ec624c8bf28dbb0c9c36e4ba38c262e8a385c37f24be12043854ba386e20dcc0598400971f06540c781709687437c851844321cd2cd630383f8962304cc97e4b0fa5024f72586c71f0a4d1c160598704884f159c21349b392f618744d9412d825a03dc0b84b0b8cd2125c0a94b09a68e2aaa583d10325f50c3618682c8960b2edc580cbbf292e2be257fcaeb04fa27da56cc325238912ee39884bb15a12b4e37786e50e612b4632b8432959f18fc320858b23c52b3684a90d508b63cfa563cf45088a4332406c4db035a4952038c071078914ce299880c958717042e18730957f127408182f1266127d6a4b89f4956f001c4f5478589f21e1255ad1bb0aae171c1354ab3897213e2557c5c10b8e48d2555ca7716462c6456d8b2716521274a4b4aa794463dbc5da4a9f83221c7c1354a9b8ca610ca531c3bd215529765c4941f1775293687a8ea2948f3cd42258f329483092412285cf063528b68d9803125b100060008b4e80d7171c035488b911628b41398271148128b6516827d179528f6324829294671d2432049f98e3a1ca432049ef85fe329c11e406b9ae6091c035826c93d7029c13649d3815220124e7c5f10c7d) (q (ReplayFast.packedGroup 6 0x19cc01183b117a24ebc0c489bd13a217ec2cf8ddd109d06261b98375075213a447d41539276256c3348153031224ec10c85530a8219cc1c1802706de00641ba90d921364334279844501f631521c1c3712169062649d895b0cd21cd41cc81410a06008c1d8837306ea264c6078bf90752272c35586db111a221c43d8c3b050e18044b5838305ee238a0a9c93b12b619a439a83990282140c10c85530a8219cc1d8837106e630440c48153181e2fe44c088e305e20a1c43c90c5216a0fb461d415398220c840a9919f1261054e0c4832906a6256c410893b0cd21cd410c85530a8219cc1d8836f06ea436484d90cd181611140d8815309e623da1cccc110a1a12aa0a0c93b12b605041cc86691362111c4ee439987d6050449d85530a8219cc1d8836f11be12ac9d78399214d111e5d1895b076225cc60c88df117e27842cf876487d7050449d82190046256c1d8837306ea26c44c589a90e6a0ea427e84d70a222694421883f1082211c355882910f620c443894730db60c841f589790cf6106c230817f23a50fae39a83b1068e19f434c8851050e186417589ad101e24c20a0c37106e60dd40a08a5f18c5050649d82190aa61504339802312b60dbc2a4837106e60dd44d8898b0cd20ea48668141134a106c2d589a325021f1a10cc93b0aa61504339844704320fac2588395088a009c00c837101f63ce2258c44706e20fac2a985410ce612c21f5c219088e009c00c837106ea110c22d839501f63cda10cc219161e086436b86bd1622153c2a985410ce6256c1b7837106e60dd44478c0f13960f741ed84d127564f7c0b285d521ca27041f58a5f0ded223e10c86d70d7a2c442a785530a8219cc4ad837106ea135c85f90e507d222bc37bc8b50836269236bc36f06e60f7404786d68d7b0864011895b0cd222ac4cd4219888e256c26484f3043219a4221845b13ba23ac61183b106e20dd40d98c251eee210c3c1882902321184178891489630dd42584219888e0dc42a985410ce60dd410c84b1872a42e210cc4ed09e6111c2a785530a8219cc4ad8445096222cc20d8218896313cc264836f06e20dcc1f48db91e72059c0b483df0baa250c1f5c3eb002e12c420d86bd1846277439f91ad18591af600b83b106e20dd439a9473111e221c423884d0cfa2fe4205840923da22b4498918b138a18744c244478d7a228427688a10d7a153c4ad836f06e20dd445b866913aa13cc4ee8447210e0fa44d88c1911be22fc20a89e0888f19a4264844708361bdc4e448b78aa61504339836f06ea428435e88a106e60dc48e388b30836256c27982198432237c45ac9b112f226a423b88d48433086462089a884330dc41b983751832297c45b8219138122ce1b8837306ea26942798c1911be297c4e588b90433105410c48a18d7a153c2a985410ce60dbc1b8837306ea2c4445088ab2152471c85084af134a22be46f93dc915704c44ad866906664d7c36bcb0f117e10444ee46bd8a9e154c2a0867312b60dbc1b8837306ea1b5c35e88a1115619a4486894b09a6427c845841b07d2272452f89b091570dbc1ba90a9214212bc48384dd129522862a985410ce6008c4ad836f1336264433484d121511af62a985410ce6008c4ad836f06e20dcc1ba83a90d7a266c4c58669238d1b5e2a785530a8219cc4ad836f06e20dd436b90a1210e19a41f489b11832237c45f841313c11b5e2a985410ce6008c1b7837106e60dd436b91c7114213e41d4898b1326306446f88af082a265a450c36f0aa6150433986d706e60dc48e3895b09ca1f1c455841b134a306446f88a1117122ae1b7837306e2471c4d18c1911be3002450c41304311f1e1b8837306ea117c52f8979136223fc48e88d48daf153c2a985410ce6008c4ad802700320dc41b983750cd2111c4cd83a913aa106c4e48a5f136203ec629454f8aa61504339802312b6009c1b7801906e60dd436b908f212619a421f84471336153c79583a913aa106c4e480fb0def0dc41ba861d130e0ec427989dd11d630b40d98c2505e2482a23bc67d08ed1b5e1b8837306ea1b5c221839521611b5e2a985410ce60dc41b983952165153e1b7837306ea424486384432191144639f8510892719f4175869c849b1c8c37f41bda01218fa011c1bd004631741b8837518c613cc940861d1856093463088d6849b317401181bd09e630ac1b8837518c61874274895b12be09349ab8930849b1ab41a98325104209340da81b111410936334873507620d641fb87ed09a221ec4de8286837b009c00c80fb1672240c2a9854118ba19cc4ad836f06ea23040de88f705e21f1a0decb390aa6150462e867312060ec4494818986e20dd430e84a6804706f459c895b12be242448189b90706008c17e854f049a19a42a9854118ba19cc013836f00320dd40c48fb51f62111407d8efc83132ce44ad895f1212240c3348be90d5a154c2a08c5d0ce60bf41d8802706de00641b88375179a03ec2528c1b0c3a0bfc1548189203506f64af81bd16221b5c4db89cb09a2124a36bc1bd1276256c4af85530a82317433982fd004e008c2a7836f06e60dd433484d713722f7c63383830552093480f8fb705fe42040b283dc88ef0bc47b041bd8992256c4af87350d5a0d141d88c67037a26cc4db897b09fa1bdc45a83831342316c4b241bd899213b46328c6712b6) (ReplayFast.packedGroup 6 0x15463128ce08a9f1b3c2f0454194fa1b3c3b3876b10ba216c3368537113d14d6272888881fb03f41ef451b8e4a19020cdc19903350bae0d682ea82fb06d40be43ed88960fb2285c1b30f9d141e1089292890f1cf424344e18a8e1382282c0370a690a962aa82a48a031d1c8c144ff8ace234a277c1b90a35139e282867e8213042432844b3866a4d32189c067062512c600b8c9a8907005c6b844818032093c00f91fa868f0d1ca38435985da339a183c1ad23bd0bae39c8f80839f073c3ad42e5805e4872152c68505490b5624084b280bb1cd402e40bf882202fa168c1a71781095e178919484ab0ba482f410b8e8238fa07ec3e509da0f12012c02501fa023c07e802509de042a129c0a9215503f62a988a5090603f427f812b036a007c04d834903ae074c46289570e820bdc0be87f10316040c0828921135e24f207ec0fd02161d2401285f122ee25020bec27706b903f63a981d103a608b43a9891103a2074c98d402591de0094452825324e2042a012c253233e00944968255025213fc0d480fd03ae074c0be8921135e24f408288c482fb040c4624025804a094c08589410be20a0207ec01f04ee026c1a4875f0fd24fb43a08956804b007c496827704aa06a404d810b04a6075c0ea8f750692074c0be89af05aa00944ca89c3024e140407e875f0fd20b4207ec1d703a626bc4e1810511c900960eb81d3135e007c13b81a90136042c0ea8f750692155401292390fd2095c07e875f0242049c4c784e7239a141a07ec1d703a603f216ac1d703a605f400f892d04ee09540d4809b069213fc094894f24721fc407e818a85a34fb43a089de82fb007c496827704aa06a404d81d703aa042c7ba834903a60b9427f812902fa26544c189df0d5e1d04175867d27da1fc416a818b05a23e320bec12909fe007c13b81a90136075c0ea810b1eea0d2491c87f1031605f44ba8103119905f600f82770bfa48e43f49189113246743ec874509fe026c1a4916f02fa2482172c92d060e250412a801f04ee17f40858253050217541724307803e09dc0d4810b03ae07547ba89951306277c093874105d61542172c41324750a063a5929484af007c13b8d3e84ab095412b83231259095e0eb81d502163dd412a850b131109568cf825384a6075c0ea810b1eea007c0e98359124e23bc4a38127035a12c42a78f8d060e095c12a828112420b942a0892c8503007c12a825709fa0d240be8747050112c60eb81d502163dd42858483925a042c0eb81d109620afa172c4fd003e0d240eb81d30e8e48cc3f887e903160b944264359803e042c0038359114a466c4968279129e1d244e743598216007c13b8281a64624b2129c10b2646251c2a984fd03ae07540858f75003e0d240e9892d11de142c0dc8747024e3e2c7d38fa304a60a040c587f106b20b3449089af090612a47d6455383ae07540858f75124d154600f809b06ba1fc41a488e50206062c00b9236829f134c0a7410b83ae074408582c08a9f007c0eb81d303aa3e9c7dd82511f210b9633a82e48a9300c49c4454183ae074c16f82dd0e3a14560c7836281fb03f416e448383ae074c4d785550a8615442a584828a231664117401f803e0b4e06a89108503075c0e980fd05a20b7449042159f7a0bfc7d2417d860e0b4416991a4803f24640e981d522ba24640be92f9003e085428888bd081626aa10ac5430a96083c0e881d30b5e085200fc91925f2007c4eb88bb0502395c288c01f123205f428a85111175145600f891902fa105420689a68a231024458450b91de0c8c49344e9893e200212ec1b50c5d05f605986130d81007e48c81d303aa1974133801f09e60644586401f9232197438f81d503a6099c0c88527123219740e992fb03aa457413381910e521eac0eb81970e4a0c7c0ce871f0bee1554012801f0bca11e492884e50866097449e84e911ea23e4482890102fa242a274c4e9131e25d44c6899513320d1c3408737104513a64a0895d124224dc0bec68102f90976394825c829b0b7c16e871d029912c619e8a6c87e31c8c38e832d14d20c6a1bfc37f102220941f887152605052e0a5935488c3119496d444786360c5c2e78d988873121446c44359e8e3c9c4798924872f299c21a83a1072e3a7a21ace9307363a521f6c44f0872427a1f5c44b089210d485043b18a1647d21cccee520de051478f43839116280a1bac1151cb50dce3a28ac886e309ec726436f9cd6086610c8e6c84b71d1c6234219872a39c20a0c5fd028106269498e3482a71c9437f414ba21a1fd20a0c1e904b5009e3af87890295008e39c851480333164625802302a624340a0893b0432154c2a08673004e0dbc00c88eb01f603c462b8c5082a70e6401189dd12b60dc41ba8c6309e64a0430e88eb185627844c389b5117d008e49d802306e6054c26e818907620dcc0a984c917a20e0c0a082190046256c1b8837513a2318c2fd861d119e17e44bf43b192b6154c2a08673043224ec33484d121b2256c2a985410ce6086449d866906e6009c1b7801906ea13cc84d90cd088a03ec7a24373870624ec4ad86690e6a0e640a085030432154c2a0867300460dc41b983751326303c5fc83a9139651cc85a888718760fb48624383873224ec011837306ea054c26888e902a6132449d84d10d9213744ad86690e6a050428185530a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26f41704bb382064e9c99d4b7b96f60d025d1c4e524b52e4621293ac8f53116c3d44b3b8d164b7a59cc01123912b6656c822896231cfc39a8c6a961f159c2b591f31f112c362b786e311c92bf621a8a8895c327247a94ad98b1a2362569c56d28da4ec437886e711c92b4614a834095931a2c3644ac38b164c2a0cfc72b033e11d2560c88f13ba142255acec31d360e8475d431f8d760c7a559c74f09552a9e47b85f48f8f02143e34aa38e9218ea53dc2ab063e04dc09a86d694db17cc2f589bc94d3450496d4a678cae473252fc3bf21550a5e1eb82972579146e38d851a948b137c1c84a39842e38ea51bc049040928c69e092bc8b3b19f42ce465b937a1cc2000d3b10002196a504c4791ed926162b589849407115c47f49e191fe116c5ef49df947627b41748a3093bb170c35d85528d0f1424343855293572f6c4d58c1493b310a425248a5914a132c2668a5a93af06cc4f441c7948a102452a40818d7202020b1c1630a3a071a4ead2411a19274655983de9397116c22c90a293931144229844d215127162c7838e93870cd44e0c9cd018926f634486850aa5262e4c580c480d701ac13443118b8e154a037c31100de35ca4dbcfa9293126ce37386f10e6126c67428e81072a39fa4d6c7890e0126ae1788aac8c1b183433f8897049526a61d08e8888db40245a7404f809e11b24d3c193034203224d2c0c903424912305c28509510a5e0f293c125b6525402891410d161bdc30594c9052e1b5a4c5c3d707a2094c4c549a3a3822686855898a93370d7c1b0819125411afe18e86bf117d265e4cb8ee49333019c223824480cb0194049499781723a124cac025032e06443b5816c932715e468d4991848222fe01281e5117d263e04386c8931b43042018a3882e3065c0c881709317525495e48cf832204b2026c067009a4b921d4c0670ba247041d483c4858f237c32c82c6809b019c467815d009a1a6210fc21f1d19262637488de818f070406348d38c6a234a4c3c80f0b55261622b940891a700942d3856d0c6e234c2a9498381ba00a24c0cddf05c525fe49c8573296d25ee36786d51fc912362d786fa823f123408f497992d60b8a4bad0011eba3ff476c92eb028a25a43d1497380ea00a24b8c5a7111d2576207895c92d71c74394863e92d300b43bd876928552596016814500b6258e9d281da8fdf2fd455187ee92c3301c1748be692bf0b8c2c485aa92bb100c5f2495b8daa1b4c86e448d891a101c5c8411f823e28824abc0070c7d252e7b18f9504223f1a4a3c00704da30a481049438ad250424a0c569070924f68b1854e870b02e40178385117924ee312854e917b00bc64548bb8c0622f22e6cf651f9608447cb44bd8b9a0f120cdc4bd03351ece2de87b28eef0d545f044c58d72131207ac0d3028a00b445d877701e9201e1f48806926f0d2c3a888d69263525c5db4929826e249e09a80288d53181c35449259412101c2088b3a88db11b49624921a48a4b3248cd12707a2274a48ac40f0a012446a37917522e524366718bdc87e30a5419683f0921708fc09b928904d524262bb8018920f15b48194905890209ba024c04d0092068a481c2850861240622d8f250886115483b8afd20fd23fe47f89011e9611547974901887a10fc79a48ff9e923d4a198c6b706621bfa47dc49724c123e624e873f1e8644a455f41838d5a0c9c0c148118aca077226fc4df1021163e26f858e91ef137c56144bb89be12ea47ac4df15a123ce26f8ad2906f137c41b48eb89be47aa474c4df2901239626f942c91c7137c6bb465789be195a46fc4df28e9236626f90f291af137c9fd48d589be333232cc4df0cb11a6626f869891a7137c95448cf89be44da466c4df239d036626f80d88e63137c39841a389be068a465d403260d144e39a8512918b137c408838e9183137c0e986df0dd217ac8e78552916b458c8a844df9a02328c26f8cab074e327226fc4df116a324a45fc05f0aa522f62f4863e9177446440c8cc4917344ec3fb80cb01a21924a13856722761ea43fd82f127a5035e16680d68417163410545238a46300a45bc08f204122d61cd8c9c916715a468848b18cda14dc88a48af8b3e168c57048ad80225342446c88d183d22ae26b84cb1765229652984d714c9123e2478a7a8a2306c412a8a2f03d21442450c73924e91456192944c87e30fc451b82e10e361452447c5e90bde154a446c40b081a313a409c1b10e82204a445d3291129161e2c385711b5a0e3a443c6490ac21b442de866d10da445c06589ee86db034c222836c85a7159c22a86cf1a1e21f2139c01f05a6229413981d103a64a72428c6b528f5122e245926a90474ecc88c9110904315b42fa4811809e4dc2400c32d23151fd603985d1049102c605880288f9f06dc8e2454ba3e2444ca4a45438a96150c2d843a9a6ba0f3c1d44775835e1dd456b458f8b1e50ba00cc01915691f2e00c92fe8d73006435c45bf803216fa030c01900c11f1e00c87ca8f57006495d4789803241223b5c0191af51d9e00c92668eb7006491e4753803233ea37bc01919f11b5e00c90308d930064560426580320992360c01926b51af600c93428d3300648b8467f803246ea328c019240118be00c91d88c3300648a445f9803244822d7c01922fd155e00c91088aab00648854029803200a22a9c0190aad) (ReplayFast.packedGroup 6 0x9ca419d2f904e5209e0f488cc8c571cdc31547bd869230823b3c2f1161511f623e945e8d7b04148af45c9892e172235cd2791cb509f63de86bc84b709f412d465196fe2c7413e8a1c8c970be452145cd93a64d1a2a1c4490a8516262c489c9148d162685190a708b23cc22a1c44f15c1052e208814a8a232ffc84a450985c21ef42ab45079782074c16e448b8882280c85043f7843a396a1dec73507ed0e263de876686af52742a942d58cae11ca152caa113550a5e63f82171905084e63f8213042e3412100c20118fd09c6a3f8e4c84130a6c18b4207853a0c620dec55508e506e65ef89e123ce23fa085c5ed0e9219442d78508811706f4994808b021620cc8f79439037207dc58441b9821650e48f781e910664ca40458713155606e42cc911f188e162428385cd113a150a0dcc10b23de18244c5863c82174ca41038c4703724dac0e1874f2502129c92b864b0d721c4c620810b150a2e2c5758b7f123a2d82085c1b90e9e311c9949281040e4dac25381c324ae192c35c8713188216646278209036209c40858881018a1fcc413800706b909c65b68ae713b62d92104ca93150229c42ce8a888373311c103932904121c4c2d28271018a023c53982a503722e245a68b7d1702305c16a41b9989e0a5c0dc42a5854a529a0dcc4a903723fea152d4950b160a141c542978806122c17b8b9484e3468c60f83bd0b16377c062808d12321c743de82e323e216a415285528413311c994808b07124c645558a730b1208245c28b8917162d345be8aeb0a22305c050860109b641141ab93d906fa302a104d329188e081c1c4931914e616641388297160a14445dc820915ea28bc4428b670fd252d48a087d916ea10a6145935884e32c1462784a9208a144410482708713311c44591a30712081c045932924862aac2d4858b077a307c6ef80c501aa02342a985bf005210a42558472911712a473a46b9869e1d3c0e182850d16450430e81d30b1a48345ee865f0b521ae431787308c9749748e445a5951a2edc17b8b8486af2e145b0882f1711081e2d281d30c7a081c1ab81ff111e377c9394357988e1694994808b163229dc5948b270c960bdc591888b052f12ac82242078c7a16941038233052e0312103c63d040e262a0dcc1b906ae0bdc5ad8bb7172a0b545d445a5846227e4994808b163229dc5948b27189e06c417b85a5000e518c5918981162a511c58e45a58b4a4ca40458b1905ee06c44fc835d0fda1e0c6ef82e325722c5244dc2990c5d222e994808b1632100ca4b8b1b24862b6a404c74903d231fc0e98be88d0f1a1c398480183d231fc5a980488c974dbc0e188330e9e48342c68c588b9b2c045c445a5811630ea2c4c589151916465df832516f10bae19382ea8b132a14549949714e1150e5b0864b16d914462018b7d172e525c5764507970a2edc5b382090a21122e543840315190a860c48e1c84231d24380420998a62e120c4c1890a0e087471b42019a76084468441eb80920822045c1eb069e022c30280070402070c0628c0f12410806623808b000e083c611858904021644966420183d6377c045872905c5022e0f5820f091625fc0628ddf010e02344138c47291a150c045896b0b4a48ac8f78201242e00a415082e08b4b122c10780c5104e311c2c485a523e212ac1cb45a58916083c062882703d625fc6ef8c4712f2022e107856d0115162610790050ae2022e8ed84ab0b110216042808b005116264998e5a891718f406283d7257a083c62b80c50c7a0f442a542e798962a12138cb85151a122c5d241eb841e09c4445880911f2001c44d948d0b4a4dbc419874f1852526c56783d32236478c49c858903d60d2c49b88f309ca200436141eb96c22d340f585cd05ce252a2d2c2712652169247cc20f11163932404c2711012001ca31927f0b4b2a145b08b89170a169447c4809841e222c1389329171216947e942e7872a3e4a138c271037b17c40de4271841e0d4c98c8c6126d620cc3a784791012315c2cc82e704e24edc5ad8ae5169206ac51a42e785ce3932630c2e718bb24bc3114c5b89563f3a62cc63d0c82001c1e9926c98af083c31e931b0af224e2173c2f305ce2a023e4c3230f91315612d8bb6837306e45464c4198822e7a47dc1a711f5314e8468bb898a303dc07c8028989f1d0439d8bbe98972a4c1948a70837306e43a38a8b14fe0b5454346d98db20d6a623c47926d624ba620cb8915222be43cc8bbe987711e424e936b1645274e4e98b8905e62a424e9c2f51f0d0ef61de89d2919b31fc4664b4189a22eb207ac44101e92b765a08adc80eb065403a855698630a5422346738aea19ca06cc0d901f52b8e26c84d715c530be4659344985b0e4c95e4c2b8d1604443de92730aa5309646f867298474f549364c1f877e274a60dc8e92616154a60cc3a1227d30567388c119cd60e8c73c4c0f87aa4dba605d4a70951302629d85470ce5301e1ce8e2e935f26bc7134c01893a34521cdcea707363b0a4d7ce2b0736388a2e7c5cf0e61202e40589ae941314945049495135d1a362c4868c97f3006c8e44be983fe2fa25fad49525992fbe7ed8fe107463f625f4c5e70bda16bc32d4be79e123fac8068fbf1e1e22e25f2c2e117821c743949104837b1d240de4be190e6369a5edc3d7072d2f462e290aa979b043c0ce90aa9783)) (q (ReplayFast.packedGroup 6 0x10b409289e8932f1c8c394872b0d0d243621f909c913724349cd481189ba2b7a36cc997017237b2290c74913590dbe2f0916310210d5e00a8f6a83db38841ca8e22829b0d5c118836f0a42053404582730bde1b6444a8b0b113607b2489c9131129231e4fd8a5309aa296a290c35718290dbe31e83578a420d5c1b785a7029a0d942b6808b04e617a4442871305322ada290c14d06ae0d9404592810be214845708a251432279451389f713b62872290c36f0b4e0d5c442814d250208a431a874f01160f6446385270a42063c0c988e9094d0dbe1b7814d06ae0d942b6863503db22541a7874f011609cc2f885e91616196c4de8659052a1b0c17184e503d90dbe1ab814d0e9e18d4567836e93c7278c2218eb3072a3a824f1c2a11d790bd617a89e2940f06d451749ad811609cc4d643579576169c2d48a070db205343a783570e252aee50386d90756225451ac285094d0d5e0458273117625ac1ab4a07829a1d3c31f80071c99230e3c491668977119c25d489d872a382a430d3bb1c391b661b2814c8c1729c41748ae6808b011483186d320b50e2639d86d885db3f947f186cf1fbd0a861ca8ea8829b3174497808b0c2e0534118889d09520a1444a9323254e203c196860b15760a841768860829b31740a6838909520a143894389829a281c2d393e918ba24bc0458b070e26230c31a839707124b5a461ca350e2505364618635140e08a440792a70b4e3174497808b0556053455d84ab072e231c96b4abb944a27941788a14918f475c68194c9071d230e2558aba90c32a344638a91118629c45498a83251e218255dca070452203c15b875118ba24bc15582b912ae2f9a508ce1108b63b12503c4ab1139182e045889d0c162aea4faca07141627d45084b91811609cc5c8862e963f27945128a21105e28522e7d3950b9e485a55dd3391646104450044718062336a1c4c28504e62aec1c894c9002211c41c44b1193ce104415242a1841e0bb41504b0b811609cc44a85e9156d01d60ce8074960f286451282f713c92b0e80c8a8893e306a44f845bf806e387216acac30aa616fc16a49f38aca32640f049e98cae10b2325c8df08450bd617a82f30c950bd64f482f513e5298e16093e1059128d6142896b072e0b8c2c59450927b159449e81de88e30e44238804b14c5283e9d1847087570eac1b28a0f0b6628d48028c2f164e2c942cf8b06955700fc0f34a0f87560d9450785cd1c9a001ca314a0f87561d3c0458a0f0ada476c1b285e50b9a06442458e4c941f283c5559005185e2c9c1d583650b9a29dc24f8e74960f2c9c2e68a77093e414a555ca0f146b0eac1b285cd228628d453b849f164d28d61d583650b9a28d251cc5a31775283e2d983ab0e9e283c2b8863f0c0a16c2507c5b307561d3c31f80070d710dd67268aab06e9244ea4a8aba921f3d5458b43ab925e22741d5890f164a2c9c2cf8ec0921f24bc44e83ab141e40148a1890f0b463b02487ca8f05f22eea44ec92f113a173473a489d925e185c1d58339101e4c8c196889d1cea396c1118ec0913b243c591891315b62ca458b83f7a51e22721d5c5b307ee15cc497808b1cb639d430b859923b628e41d543f7925e022c30b859907ee0eae5918a01082229dc8a38b07164e0df439f83aa86eb3f3c1ba8f08960f243c591891314ee28048a38b2710c21cfc421887b1e862c549828b1f1a26173419c932307e22b6c594928f162d0fde1fb8e74960b2c8c580c40f16490a86546841113c9062694e82a1031251f2570d1b71ce12b5646b855295a326f41714abb850a0e2c61a859305c52ae675a8ec107463a5a507ce751c56088476049e393c6283c17b8a06956f26f416f4aab822a380a550c01306f528d651a8c2e94e700d47024a6f832e09ba527c1b11f050fde1fb8e2a946b39e480283a51cd525a673b86cf1cf5252e0538b1284cb09941fc492786320c6c11f89268a87150c2c446938a9a1a4a07ec0fd129510360a28968881328d42048a6b081a30e2204c409082a293a460c1951181291e5da8403172523fe47f8fd294870f54293416181162adc0bd415b82c2056c0d14a3594de31ac2058c3c85db36041768b6a91ff187c7ea448b906a448c9f241b9837223fc22c848a94071adc46b49e18152031a4e9c007246a05ea2a0cab91576100c56a44b988b21502217c4b9085d274653689cb800e23ca4bcc979143918ce3198c1a8cb70d3c32d49738f5625ca4e4d06f1dde050c7a049b3960e49024d5cef302863d324c5ccdd1a7222e622d88b880ff1b540a4807e93030f1c803497f85922b441624979973610545ce49718da245924a5c9d107c924e65d183e4926f065c1354933887a438a225d43f08963fac22a90068897113c2258fec8d2714fc2fa469191c21a4c7e986911fad248613283fe923319fc13648af915e2bda485cfcd1daa3f247e880f51dfd0e264de838885cb3ecc1728eec921329b447cd009136523060c7816c809b4efc026488190662422409c5f311811f2e17b88128ecf1cd43b340199066006223ec1b108f91af60d386bc8def114c4e5446d811611b235dc88112e1124e3a084928cbb19743e545f98d161bda14bc8330bf1084e14b8c86840f1aec103420184260802466c73d162122760d69184911f02ac48543318e9a0cc2247c73f091d221644788818116) (ReplayFast.packedGroup 6 0x17dc56b88690ee606bc3ba91990136300a0aacaf90b3e048400385f714e20554177caeb03620bdc1b9425983d20a14578412195f2001c397871f0bee23c44768017155a2fc457a8aed0c0e184c57b8ae508261cf42cf834913ee070c177922124e2129c272847915de132457d8af30cd21aac427862b0cf219f433b85d70bb22b9c3cb81110ec24a8c0908c3f10fe21e43f3918924964cdc1da809f04b130fe57c8aad15ea1c7c5f88aed0c0e2bdc20989f715de49c457d866905de11e42cf8a710d3e0bdc61f4bf1880e10145f8437fa4b22bb204ec09d23320dfc3b64c8b86ca2baa61fd44f15d5300e572861315d92ab6645841115592fc657b8aad811627da4ddc49d036630fc08c495d93764a422a0c54104f24fd231cc08b170e15060458638898f022c2a08c0305d22574045854105d22ab45f844038806131a64ec2cd0a550b961728f7c90234fbc546442d902210b2566c2270299280e12f804c9207154c50192169137240c44d4511959a144264dc49f20c132665388af515ce038c57c4aff95fe2b6a51cca391cbd24ce3a584f10be624ca64ac9b516d9324639f8c909927103c8e849ab99263b444d54c939e423b9c0a2907a99231d0c5dd4083970a020c5da492d925a09e44a74c8d880a2df238ac7152895322e2078af6990f0f5c9954c8180ce4b1a5a1d3b11a362d0a61dc6f10dce30ea63ec70f050d31ee010829b1ae5315662a8b8898f3397c1cf8e5286070c0c5c34c7588f24c2c23d45858b0a2baa4bdc6d312f64052639d00f0da24042638d3a1171531be045909898db09e45728323169515f60458a8f176a2eec2be8b8682e713dc0b94c6b8e3a0bba1c8c58f0721262e69d898b1aa9319e21882c493a7022c4e947878f0e450256ccad90465319651c8fd28b0b161457b4c5d98ba136426b8afa87df0fbc5ce4b0f961e3de2468c3d111a242aa631d025205e110c8114c6183a601440144c5d9772137457a4b43804a2d0a62cd4051b112dc65be8aed06462dc2443c8871cc1315e2b08c8098a70e849bf8396989f365463b8d8298970b741708595241928e6a218d8514712f8e82c8f1b028a3b8a556c40517c51a862cf86a08973158425c49d7828a138a4d6d335135913be27789d6947f13bc55681af147d311e59484db164527c60d389f098032854512867d18022792556c4ef13ae2ab2600ca2118022892620caf517720c9c5ba4b55970609dc5aa48879c82393c73188871c951ebe00387af204130f60fb92fa982f305c5124c3b8bd61a1a61cc00720420d443984c179ee62eea4ebc1b713ad304e13680af18252cce50a8a2513ca526451049cb9666272c0dc4c13924e01aa4dcca171442286451389b914492d1e5ae8ae516960bac5ab42998532221248eca1d13ee28545138a25123a279255cc5751849250682289411f9d2aa690f8aa892833b847b390431282415a058c8f70161204655c8811168d2f56413820c93fb13444fe4bada73607fc85d4b2b84ee2caa5cbceb7161b305c72e497382ea43ec07b89728c1b0754306496197aa25824c1cb9721a107b60f68e268a8711e42a149199066246223ec2f708f904be044812e8c2b143430a42638b96098a0ebc1d713050c460ea8310929f09cc045894e95331cd454c49918dda2c32306c60d18251afe4c886be8eeb104c3ba4a57853a249a4d6cbb9175a135457a488d935a14420e3ca57111a071a431cb8b10c62ef25eac2f717a92a7e1b08a9f06bd30d67ed8ed902923ff2614c36106be1c7c9b349bd96ba289c13d8bbc82370be408d4075937a01d2446c4151119308e54482f116c9258e0178962984338b471984551c41307e9d886930031306e3d5817293932b9413d8af6884f109c7fc43998732272260bc0b91bf5303e87c903c80eb01d41704c0b800e01ac8104be98b8e3bec942425d943a2e345bf8b9d1e2e09725f3c00704d240825efca21176a0a0c5c24bc1822a383a131c26316252ea60fb82848f5b151c34287ac842b08547ed49978e3a265a5d2c0311b1d2e8e8c6904b172f1a5434b90da9687277418e4acf9cfa39ac2218e7294c326f43a9460f802a01048e543fba1560fec307839087332b3c1cc48a5914a298218fd0031ffa10fc7fc4267852e099c0cb831e801b19f4081800c94bf3f9c5ff8f5c8a2314447be40ad805202b452f4b3f8e964882585c53b27812b8ea428e5095bf11545ff43478e6a0d1a29dd1f70a7527a672480af01660e32153c297054e29ba29dc9e9292a14eca434add8322149a567c14702923b3a2aac6df0dd223920afc0f90aaa057a55dc14502923c8a55ccae3085929be240826694c3298452a4a6b835a1462530ca6b09a2298234ec73f0d39296e34384a694a700d47004a0d82be22b24fdc743220d27a68fb9495052e3e3c13343a5890209aa1d0cab9074227a41d28e9493d30e8475c48cd8822103c5064615919a1ce43a18c6c8163185439840ad815a02c20a9c71f02a5093638e824c93b7265c23943a187420e9c74c415f82be05640d14615904e1852194ca3b14b60ca44fd49ada19e435422a9094926716bc37f490d82863bd221bc6a1149d0fae38d9168862f0c5c1f5843708aa243221bc3eb1266429a216cadd167d0fb638e842c862f2d0c1f690a9086e4392103c025040e0c5c33f8a6e885b1c8c3948686824b))) (q (q (ReplayFast.packedGroup 6 0x237c56a425b805e4ed4a094259805e37a212bd389255e2f5a11fc3b100b9081e53182c105360c5430c41e784660eaa0e2c0350ace33fa0dac175135601720c3c6f3157106063a4856f0dbe179c31a898915a905f62b787310f123092095c49b12290486141841302a9031e090806b0c1215e406388330cfe19bc392871f02561bfc27b83d30c2224cc003872925f602fc1a8817d007e0ac4892417d8d8a19bc161865f1396071c0a5cfe72006109c76c412b8af2048403580c7000e02fc095814b200904ae15b857910660aac37c833b0cfe19bc09585791066170455b889502972eac118412b9fa23bfc76a8fc51f7221dc7eb41218af20484021812b05560cd40a6899304cd04ae09081e3008605344cd8835017e00fc2bc83ab02560ec40ba881b112a16cc4578fd2825720cc1a8812b053a19fc14b85c71a3623cc27883ed094904ae10382c30de6346a090c57910660d4415381210e3e1c9433f80c704c619bc14e83350dfe33444938195141a0b0a090c579054e08fc0f392fb017e0d4432e826d026a31ec0ce8cd11326048415b833301ce04ac442842b0cae1d3c9c98784825719742bc82a718f604d40f38cd11326169c11841218af20a9c2e3865d026a33444c988d3046102fe2bc8833242200ec09080bf139a171c03386b7066a04b462491d707b21834095412d83f207ec52b8552824300ec90885791066031c9ed812101160f5c8eb83d9259e04ac11381f903f61eac014888501ee0a7c44b89cd04d6067407389d9074104ae035865d04da0ccc46741218af2031c9ed803b242220cc2fa83092762307c3498d1b07ae1714557911307b202540cb8191090202bc14b91d7098a04b453d822703ee0ce4190812124da0d0c0a58bbd14462a3c5c98b7716d22ebc39d81b50206140c174812b1a31052e1a1828313ca286c50a8a1f13ce285c08181b10a0604ac2994121a4da2a145c58b6f16fa2e1c50c8b8316c206bc35685fb025629743898483068d031e3048b4e817f23241eb83d9242215e441980bf000e19fc3378153067e475ca2d822724d902fe01d93db04d60e948eb8191067e04b204bc1e925f50176538809700ba2bd40be8afb036602fc0f88af906420cb457486ad038902fe02e8af502fa2bec39c812115ee103c285884b0fe6126c0634097812e017457a89f702422bdc20780bf05060dcc57540bf812e017457a81b313ee048457b840f02fa2bec39c850b108a1dc41bf849b1a6a2bb461e8c98812f27dc02e8af502fa2bec39c812115ee103c285884510ca1dc4421880309362b6c3ce85a3030222a431680bf075a46cc04b8ba48243048457c41138e72228495a818502fe061c089412180ba09dc04589f715ea05f457d8739036613f4090849d02962bc4082867b0a32210c41f882908c60df412c8adb04ae0bdc1788aeb15ce4c9c97783f103222b9457493750c020ffc57642578e7212740d9851904ae210a12cc49d05f240fa0a5c08b13ee05f457d805d15ea052c3458ae702060bc4450414b80ba2bd424e808b13ee09645758aad02aa32640a58aff022240ac572425982420d2c3a887310d4a017457a817d15f606cc4078321038b4714577417d80ba2bd4577849104b227dc1ae932315d6140442587f3038a2b6c0be8af718be2be20e2c2f304b505f657c825906ba017457a8aef09224c8c575850110961fcc421887b0e8e27dc09088ef05ee30cc0be8af115ca0d441da85e70bda042c1f681fb03890ed63a4916a86ff2b944e491a886e7017457c8c9906e64bbc572418193ee083c02e8af5092206cc57b879d0e86514c4df928b103a168c41f884506fa2b94576901310621dc4382871111520ebc1dd818115e6132c25b435d80ba09de5568af484b32bbc02e8af5155a4c9402e8af501162bdc3a1850b10961fcc24880c795f22bac57b805d15ea167c063917284af1e0c082848928ad017612c8ae504ae27dc13b825713ee01745788af915de0964572847d15d605dc1b98af684af2be4577805d15e2095c23e835c84af022c12b8af884ef272413b817715d50dce04d85fd04f61dd21aed46915d50bbe4158c0c84b30d94575825905ee2be212cc05d15e2122412c89f7020a515c3bf882513d2490457c8c0515d909661b28aeb03620174578808b15ee096456d82f304fe293c3f68783020a122408e425986ca2bac02e8af1020a04844f581f703d22b9c30584890d024d3c3ea882d26060dfa02ec05d15f1095e24f8af70b3e0d94063caf70e7a048412b405d80ba127c09080c715ee1cf42cf836504af2bac2c2828304fe27dc56d89eb03d207dc53c8ae6838b2354a4940c7811627dc3a7805d093e04843208599018e2bac57f82770f962b9459d8ae6818f07148bc405d84ae031c57d805d15dd031e0638af708261172063c74b0242273a02ec257018e2bac3a081b105ee0d743f6887b093e0484334805d09ea1664a318af6818f2fc4576812126ae05dc57b841313ee02a41fe83cf018d095e12c82ef04ae27da177c49f01162bdc2cf85fd15ca0bbc8be8aea85df0bdc21b425984ae27dc0458af70b3e51a41774257991605560d7849f0e820bdca359236824317dc0038af90242055457b808b0c0e18244fb8aed15ca29c40d791990ede1db43c188292312095c602889904b22b9a0aaca7102aa27dc090800715f2) (ReplayFast.packedGroup 6 0x42c25bc4ab05a90e3e0cb819102dd042e2d3856d0c6a18dc16a808b04e6149c0c984a702162ae427a838f0b8a154c32c83c9159a0b021c7d2cf0c6e149c0c7819103260b5425385a70c6a022c85584b71a061aec1c788e8896f18d431b8527032242ac04582730ada06342d384c5031e064c16a84a7021612dc2b685c313ba1b0c4748b39165913d631b85270326169c9ab92cf0c6a18dc045827305aa129c085856d15820d0225bc5e90d0d118e0ba805c8897196435d4437a54e1c4a204d1ff05bd08ee8e4839681f703ec109c87325c903ee15b823b01f6059c15e84092952084c9c9843708960bb45d04437a37e05348104409817e1022109c03902ae03dc0ae827301ae084a204c4090072484407b815d02ae09cc06b8231042701241094409856e46fc0ab82b1088e48441eb80fb044e0b5460586b881f7055c0b382b1056e0af4139840909f6089c9cc8acd01f610dc5fe9253095503ee07b815d02ae035c01c876b01f61a645374437959a46fc4cc9021086d0bb6176897b18e510de72e88871cc61154728440986720ac401c827301ee022401480d702ae0574024810d056e08ec2238167057a08c490880c1112a52a42048fc2821b043416e4409846209c4a1e428f851e303c82e428f851e41342219038851f43e421f9034847709cc0ae80d702ae03dc15882b7007203ec109c089005103ee02489450bfe197206bc46300ee102406b855f134e084c1e782b7272a14c42bd843706a20d2c1ec90211a7a355469c8d1f1aa2350c2b382ff0da21eca06bc0d703b208ea06bc1d9040201dc20485310af60a3c3d187fd0f36032c0b28437007214bc63f8a9501f6316406684b71cce035c6e544b7806e31fc2218c9d1abd120e6aa84431a9108ee2048077096d084e03b84090af610dc10984830abe08ec6aa8adf1a9508ee03b84090906157c2bd8437007213d40b2823b09fa115421e8a951b9513f603b84090906157c1098bff0af508ee9ca8c7f081215ec282879b222e00dc10980770a6210dc6ec8d631a5e09443e28dbd07a2375c2de8d7d04760b34005852a89eb102403b8483096f10dc29882c08907120c9ca8077081214c421b8c7f0e4e0d343908351056e1bfc25b8d3b1b1235a46918d570da6094417f8bc8896f4e5463f834d069e12dc6aa8d391a3e34f416682ff0da62f4a25bd39518fe0d3c1a584b7059a33541288d371a4a1b4c3bb44b79ab231dc6904483a72a34bc6a582b71afa31dc6c84409934e12dc23183510696120c1c18437079635541bb87270e5e06843908c8707aa4ff46a390ab1a961b3c20444b78e42064c521448398fe07a49cc823088c71cbc390864108bb31fc0f49399029910de15e842b069e0d2c44a842b18fe07a41a8834b018234ea215cc7f03d208a2022c045205e40a4367902c884f22ac5a08bb887fb12543cc43ed828e115c1eec0350ef10ed62ba81810aa90ec67ab856f0ca618ba1d6c74f241d0dfe9c9823286fb159c336437398da3c721aec5bd22b24532172c1a703562a1216ac3730756083c1ae86370c6a0b94a6185290bca0f640c7834705aa0f3435d88df11d211ec389894085ab0b9431b85e5031e530c1d585a706ba18d42b6808b04e617a41e682d5141d0d1e1e98acc85cb0eac1728317a7262b32172c37d07560d7431b86350ada022c13986bb0bd2195c17283ed068e11ba172c6350c6e0d741d586bb11be195c1be83730b4e283c59a82e507a6022c23d811f0e120eb2172c37d0756169c31a8a0f166a18dc1ae86bb11be195c1b9820f01160dfc29282e5062e0eb650e8b6517362e643858b8c85cb0f5c96b811f05c90dfe1d5837d0ada022c13985a70bd20dfc4ee824b242e0e460098b2c86ff0df41bf801300ce2cb21bfc37d075618d431b835d0d76237c32c808b04e64c4c1bf82c51406369c01c8c1286ff0eac31a863706ba1aec46f865907ba34ac162437d8ada0eac1ae86350c6e022c13985a70b8a154c32b88df0792083c1e68317125e28745cd841111190dce1d5820f06ba18dc31a856d011609cc35d85e90cae196446f913517ca2adc0c7819d044e4b6c2f2917907fe28245ed837307920e5a1b9c94125ae2c1a1aec637032617944978756868f162c5078bcd05a90d0e617858d03110c56113907885e7162c153c56f0b5509d62d991db029907ae5b4882f151d03060b093e4811f1a1c1c8406b8e9a1d2441a4001800e023c13a883500d609ac0008191033a16b4060835f185e45e438e94828183023c41a85d501822c5c19c8365054e0172035c5c71042264c047883504ea001c0f5806b263603020f5c69327620c442bb85c71042264c047883504ea001c12f8c2f0182268a047c007018a0f441eb808f0b8e4c5441080a7134227aa047c0c52422269c5a993b113a607ac0c4808e83d7001c4e99235038207aa153cb2916461ce414d8c47035a224403b80b91402022c4f08b3c81832fcc06082a704ea0fc400042a7818a023e003808f07a20f6402e825326ae311c59e8eb681830a9c0e0917d0b8e4c5406042a7964a17545008275054e4bec58d85fb065a467c59181b729162c9a153c32d03d22804592919f1646105453b8b270756526425494b516290a6e35683271019099e2b7826708450a5e02d911d255e4a6213bc4ab125e3d9c78c9037130a4142133c6eb0dc2)) (q (ReplayFast.packedGroup 6 0x5b40bb8c3882db022c316939501ae31fc1a888dd1a4609446b7862716b105ae33e869c818331fc0f4835106960304040902081af1c9c1a6872f0e421cac1a8834b01ae05ac0b68d31272a4a1431d9187187105b64d3835118fe07a41a580c10e5e1c841c8902082d7035c185857b18fe0d341a783511a7a347c9e58d43250a4e5412382451aa232e42a68021055234e40b582cd1a7505ae1a6834f06962d7c5b08323064a0a5a06bc0d70287237469d40d781ae0c2c63f834d032606641a8834b04a2050c5a58b4d06460c9402e8d1716b9050e0a1830b090636520a1c0d703520c2c63f81e9069a064c0cc8351069605ac03b816d00ba050c12880c116962d341918d951b2e461c163902081af0c2c2bd834d0696035c12b820102e6353c69e8d05197211742b58239228a01643d18769253204f478e84131a8d05ce06b8c7f069a064c0cc8351069609445a58b4d05fe0c8c192805d02e62d7217fc0d706a20d2c6ca918708ba408212bc0d706160ac417f82571b2a35648c384b71ad1095e63f830b05fe094406b8727069a1c841a8834b057a2d2c12b8b4d0dfe13dc30742ff856231fc1a6834f1a7a34e417f85671a7506a618587270e4217542a480d703520af415886fd04ae34f46aa862b1a71095e1858c7f069a0d441a58251169a2d2c5ae832507b906a6185854901ae03a42bd8c7f069a0d4410086c304a22d2c0d48531197e0bfc65d41a9869a0d4463f825116960d2c5a68563006206a42828d0b064a095a361c57b1a0a06a465c4549861615ec0c981990a9205ac03b816d00ba14140a1c14319b9141663f834d06a20d2c12888fd169a2d2c88b83230f36141468545498616152466e8d3d1a761b0c69c939d0a620acc6a4883d1aa91b0e69e8c7f069a0d3c17f8567859a2d7a2a4c30b18fe09442a48c4f18fe09441a6834f06a20d2c2b3808b169a31bc45b854106e635a22a4c30b069a064c0cc8351069605b45a68b4b00ba0c8c1eec6c71b290c2e2a483dd06161b0a363d1870acd1b0e0b58077230e31fc0f4872f0e420d441a580c1092240822b3cc7f03d20d441a580c1159a408225bcc7f069e0d441a58217059a28a45668b3116562812185c30b07ba120e63f81e90e4e1c8439583510696030456689a718710f762a48cdd061612dc2bd834d06964e741578d4909063554069856722761fec42e83dd25d204f43628340896f33742bd86c31a0a51249dd8d071aaa12dc9f58d4a8d8715ec15c898a8a931b0c64141a98ad600c40ef87a30ffa46cc3cf88550ed21e6c88b914503521522361c0d70c5b461c39387210e560d2c61c8c7f03d20532185c34f06961c4c6c141a983524534a0091b90a922f5c26e8737184e1e349b6418b8ca63e1209fc3d702e9015e22d803506ce1924068862d23661ea41ee86cd0d8e1fdc3fd81a7027e032c42e942728624de4081830b0cfa1f743ef87db0fa6062c44982d700ae16e40f746bba0d20f5483f46a59d160f1c74146998d32051c0a28ee88d33243483e46839f7a3e94800862b200518567448ec50da23b0a194ca590652294451d91dd13d9145e30a85168d0306ac5e1466d8b121bdc2a1845721cd196636885611161195e316853718ad050e0a18d3c8c6b3b4c7a88abb00b918ce44e8e0e8c5b15843369207236504ee8e087f502762752315c6d10ac216f45eb8853222e032c32489ee8c33231c4ff84d314c90bbe1778c048c27154c2d788f70e01183e191805c8c1b00140f0460b88ce1282300d17b241917fe2b191508a430204290448b82c2122a011c4d7004508263a79126826b04d410444ef947e143427745c1835a27c2000c08b000103f649c80fc8b5b010c30744bb8976299a2d1c1bb0f8d067e0cf86328b3b009460d458585e22eca2afc6071721140e2c58a0e896b0d3c4e840c3896a030c9a444918c820e46040863e804706cc2488022849331e472d41d58a060e449c685c70be607544cb874b0dbe1cc4278866f0cfe0922281c4a70a0515567138c071c4514be73c839d1cd90e463a584f10aaa14bc37f42498b8e4c5412487f50721155627886b70a5514ce44a890a8a5f0cd4295c9cd23820e446b94503953a171c4108d1b0aee0e82000c0010a06171c29583ab129603240c6852f1a3631240fd831100be2702297c0011386346a000c52b0b8e15dc2bc85f300021ae2295c4ab215e140a000c8210466000228cc46913d1142e98682328a074c5406244fd84620eaa27ac74d17ed112ea58919e854b1fbc20782a4885717cc2d786868807323c52343b7880650641db44038116100a1dbc08b17690d1e02e8c5d1742136c5cd42219f863f841108f5a862b4bec2cb9240861b0b14186939a847f15cc18a4187895a0eda0bbc7210e5e1902085c175047d02060858347085618d431b844b0d76020431a86370216061c1a382c08103022c13982d50c6e18d42d3810b058e15340c3856d02d21be40bb84a1010213e20bbc10b0df20b1c16a81690c6a18dc2d3856d011609cc0bb40818d06020225bccdd088a3522163c5f102160d1c16a83d308f2022c25b928109ea18d435d86372502042c2f885e9068e0b542d3856d011609cc163817782ee0d044ee8a5a89eb0d2c1a8834f069a05ac1a0805d09ea320c4958c690172289c50a859d143113d667781431b190e661cc805c8217) (q (ReplayFast.packedGroup 6 0xfa42ef885310b644643d2800903bd04760d78843108a1e0c3b8811d030a09c215dc007092109a6282942884a312ac1d542058dea00941da403d8e9600f403685f124e209cc3ad863e807b01b41029283002200f412886f50dc64e4c2bf927104e60cbc3a5866f094e0da4180864b045e209c134851f0e26114417f4269904e2f542a9867f0ba50816102803c84a301b401e86e3272615fc93884f1065e1d2c102825104d20c2c15d833523820ee4253836908ce0a1411788350a6509a601e806d0b964a0c0098cb484a301b4128826100264a0a128c74b00da1b8c41386f50afe13c41a78ab10ab9081603693930afe1d2c37183ab06d208ca01ec57f09e21d2c01e81d50e021acc35b8aa1049500f69c9857f24e209cc92984f1065e1d2c01e82050e0217ac1eb8527031e064402e822903122b4408b8c35140222548db4205807a4e4c2bf927104e6494c278832f0e4a1adc35a85af04d2408402e822906862c7458b8b1916420c8c215403d80da13c43a5803d0e0219bc123403da72615fc938827309e20cbc2d7858d040a010401e8233106a042a102d28300d9045e003826b2041035e0fd825080db4e4c06b874b09e2149c0c8806d0c5a0cbc9388117000e40840ea826a822f0cbc278863900da035c1e483d7022e08141628bdd121608cc44a42058afe4dea06bc74b09e2149c0c8806d0c5a18e42bf927104e6494c19787030df6123419a86b30626184481080d71a0616b4119820481af49c4197806d0c5a13c43a5857f04e6123429381910e061bec19a86b30626184481086b12406214431c86c507c21c4c06b84bd12424f042d640d78b0200841c185ad0b2e035a2d6c22d14710c4e125831300e60f82036c61309e249c42bf82730e9616ac4be858b00da2b74490406d8afe0ee42bf85ab0b1616342c0874b06d21ad435b87930c7249c419786c50b5a0f248e084bd004201b41c189470c7516b63a5857f06d21adc4be86390c9a11742d68d1c8c9b13c41f0463b8e26035a31cc57f0c7213c4938832f0e96149c0c7863b0c9a1bec55286b30ea6192a326c63b0e9613c4293818f0afe18e49388273065e17ac530864b906a28e231dc74b09e2149c0c7857f0c7249c4139863b0bd629842d9463b954a12342c682e28c7349c413984f10e9617c43168aa5091a149c2c690168c5b25dc51946138e9625dc4e740d79fae3f547d08fc71f72158432481cd0b7a035a308c61104d5183e5c48a85170e26d45b0457f8afe15c4a5b860f0ae252dc2bf832f24e208cc41a460f846628e2215c4d31fbd0306060842a8b47030430940d9818203621dac0c10769023e060808e84cf03041334181818206020bec0c102f9163e0608c3a8af7030448140b1818202c2092c0c10249159e0608ad88a930304484415f8182057a2a0c0c1141912ee06084ba8a630304325452f8182299a296c0c1154d141606085a282b703040ad4503818223e226fc0c10d0d12de060899089070304522445d81822b4a228c0c11389111e0608a36809303040244429818223121f7c0c109bd0f76060858e876f030447a4383818220da1b9c0c111d50da606088e486a30304471434f8182237a1a6c0c111b10d2e06088d68617030439841a38182068a17fc52f1ce10b364c6841121810b1e09880b4852f0a2c331893e816f115c05b4271835e02f212bc8cd1416104c5a24251a8ee2462123c0c1102508ee02e823b1c9d09160d88934847b017411dc7c918e1088e5e08eb48437069ca4742179762167c207871484034d44249828b0cc60b0a0d4c2f71d95068622784511c29066636886568327064c0cc8e3d042e09c20ccc193044609c20c9ce351cbe086c13841778fc61f9488b87a103ba076c2968003047902de22a8e14814b1e9c51140a381d21f6421482c4804f181c2818b34802f4e4c00b819d05560c840548077004e463c11382dd01464c9419c8365065a0edc738805d011620440d680a5024e02dc5478a9309b6488a05bc05d17820d1c05b40a595062d7c1788b788147009c05280a9047606741558027231e089c16e81d100761b0400b819701ce0c8405280a9014e4e0405181098e2639c2051d2cd18de028c31c85411919028e9668c6f08f216640458e7b0c4a2e1c5b481b1145e2eea013c027014608c41d5858302c2225472640a3804e029c51840278556074401d86c1014a02a4053819d0322042462581ff228230b200bc2b703a200ec36080f703220d7c15e80df01ba03a405380a3032e022c03b8a41088e005c013868301163c7402e837316de31c4093870324e213244fd8082804f3f6c836907507de110c21f906507aa41ba00bc19106be074401d86c101ee017417280a7032e037422382bd01be03a40548095011601dc00b8177032631bc1f78199034218945ac8b770692049c01341a1a10a41dc480843f0d7506660818105033218947474199974e45045b44193832202a41af81d100761b0407b80a7032e03742238e4f02ef022c5b884051e3905ce113918e82db1934899414392c22aa455e40d786d2455a060c1430342064c1a8834b02da03040648382818331fc0f480c101ae08aa0b6c177018305b404581430e4203044ab416d81ae050c63f81e90342064c1a8834b019208a41c140d7a72605b42bd80d70746351a0b6c0d70b321c9c390872b0696) (ReplayFast.packedGroup 6 0x8245db422b880e10445b1820916cd085696681bd8e9e0aea0d4c15f09561d3c15d808102be12ac104949527324b320c0c39b21a505de75685ff1d2d057e9cc86b9000e0204045827312d60e5c96d949500a2057ca648039037a037c014415fa7321ae4003815f0e9e12420afd3990102022c35c839707be0aeca4a83bf0e920eec1fa83e504e6057c27c413d8ade4e7c72c40d386ee15bc9cf8e031cb2083c01993f30066022c13984230c9e06040be874f0102083c0698fef1f3e1e8c3bd8fc51b4612ac7f540d38066083c0ed856f273e108c322864f011609cc0c0817d0e9e06a43998081062e185c73085650f3e2154a1b88190196034c21186450ade489410785e10bbe45442dc82151b86108409e84ad09aa13e40bb4215a86e034c21d844102ee0f1c2558ff482ef15941078663161a3f0476e8e3902ee0a4414982cf042906a60408317041e185c7fc8f05200200cc2b28f9f0f361e7c40c885503523f9ca1b91511fe60f1c7fe844112e906a6820836d2696117c0d4418183020c5c11441818c0e001c211864f0ade4e7ca4a818108de11ec72d41818ade1824644822b03021cb400892d0845717e425341818c0e001c5fa814c82ef3d642b28fd107ca3b54a0993990f463bfc570876914f905c6559853081ef3d5c383897d04cd035e16d8228815f022c139862e803f093c00f867e80d34bdc4a44061848a03dc333833d00d21bcc36f86f500c20af40ba8b8f017e0b1c98a83d705660af437a86e90de602bc389826d05764082057c57504ed018605780d7045603dc03485750dd2199c19e92530cde24bc0308117095602947fd406184e6020403040af815e03dc03485750cce09cc0cb8191033a17ac5308566815f03dc03486f50de6199c1398177015602bc628817082ef035c11580f700d215d43338273062209aa06bc66704e603dc03486f30dea15d40ba90fd21f6035c15a833d027a03e40bb850705ba17140fe897282ef1bd410782730d8a1c4c1198181022e207c7d08fc31eb205dc19540d781ee01a437a86f302ea0ad403480f70aea1bd436f86e90cce09cc9978be901ae0c2c188c66f0cfd035e2e385750e52193c06b831084ef09cc2f58a6d0ea508ae07b80690aea1ba43338273262a27342e3932f0caa0c442bd81fb0455015e2588056849b12c454c42158962254a108c4b125c50716258875e82a712c43ca40cd89622132048c6ed0dc60c2a034c4f702a601a4551833f0a4101a627b866704e60cfc95881c5019a4ccc10884f7067e4ac45a8815325be4e0c33380f70ce209cc5c787530d66174c03480910d91071e7868457201d033607b833d0e260854929892f038e071427b833f0cce093415e803b056605c40448277223e0c7c06684ab204e3c6481b905520a242941f6431f98c218a213bd4ab27fe4084136c81f1dfe3f147e8845716e509363898273049a05740ab808918a20124114424d841e09da10ac1c701ee13dc10792530d6e4cbc16382b504ed071e0e280f70ce20ee20e2c4f7067e4ac407b8667067a494c0ba90fd21f60ad499782e10e264e1449783e32382045c62d4153867e156207bc4f701ed04fe2fc84a481ef03dc09f833f059104fea5480f702a60cfc09f4153867e03dc0a9824d1e1609b410a866724a61b1409e817502e20b0c9cd85f111a2071c78290031fce07147fc424d84da199c19e85f12041085695b8337262a05d20a9d4a90af203dc122833f049a2e3c2f5875281ef03dca54412f83ae142207bc33f02a609b418f9285042a09141c1834f070604bc07b438387fe0fe41e890fa81ef08cc01f80f718c208c218fc21504da091499792b7066e0ac498a87f502a643ec200834f04650856333826d067a0ed48108245041e494c09e8215265e4adc1589315262601545248f5d12c63b6210ac66704da0cf41da9021048a494c09e92850bd617cc19f80f91a3a292418f82b11fce400c7fe821508aa2dca18fc20f05820e0c20f8a49063d107e5d6889a8707071c52f83c907ae0e0a1dac2450cce09cc3a483b5083e33c21dac081118500662bc801884db13dc19f94a902a609b405f90fb02ea09ac158932f0a5509b612284f7067e054c12692df0cce09cc16482c10ed603dc07c91fd04da09ac37f81fb03f2081c3a4853f267d0296052841108262ed21c1d0031eba3b647f9856904b50d3e2f8858b28d909169298250842302246284201925a007a0d4c4a31ff502de2a185890cda02dc7a6411989520eaa04bc73f13ca06cc08182f1012e0464513833d00ba509450e41198cfa0d3a04bc49d1432025c3c18244812f28641da8a270232287c35a838309920b2c24e81b304e61fb44219173035214040038321012e08443a485e70bda0c2c37f864109be193c346411994320e0c1da8a27093a06cc267805d02321fb442191730a02025c3a485f112ad046617881030f061f4c43d811901d20cfc100438385e2040c24e944d23da26ec190884301d20e0a1dac67d05e206cc1a743838fa621ec1004369942a19f44f282f10366001c2868b1f0706025c248874906d10e0e33e89e505e206cc9918369944e0d3e66b8a1c812f143451190211492025c4db434396462ed413f8b848627001c93f82d512ad056e0ad8340860315bc1a7855285ff29a45854185807a12aa004c5650c4a02e46f98df10b76))))) (q (q (q (ReplayFast.packedGroup 6 0x1efa0bbc131086e05c406983330f7e206c5ec85c303fe22fa0b8c43701a6043c0b882bd046505c608780d3046605c408793610d121a14442417181a60acc0f182b905c2142404488c082bf043c31e413da1ae1b4486c410f800a034e95385cc813b0414a51409783fa0432040c105035e020204ad31f066630c2040c407013901c62b48647083a12bc436887510321e943068420804f18f4002c3170009006e04b8a14800b001400d815f0451006e18b801b037a24bc00385a90b4e00140408617041e25ac069810f07720254013807102fa2c3ca3c8ab51ee2077c3cf885502ed025600d81bd05761d24069810f012a05c404583cf0776229409e41718116287204ac10f00ee006c15d8751037a02545bf8a89173630745cf409582e2043c03b80d300360aec3a88749037a001c0458347012905c6087807701a6006c15d87510e92020489881bd000e022c93b8427012b04f41e790ab2226025463481f30eb104f62d4810f0772020400d896b037a24bc00380051e9a428c05b844502fa437a087c01b037a24bc00292d701162874069801b05761d2418b81bd000e0014040808b027a043c855413d925e083c1dd88a51bf238ac7618ebf0aca454c27c410f800a006c003808112d6034c0878171062e0aec3a88749037a24bc2d485a70116185c107819d299a11cc1f081810b6e04f20c0c2730aa6109427c8897137105c61ff819d08e9043e069801b05761d2418b81bd125e001404580270776229407e8397078e3afa07ed2db0451034e00d80d3010225ac00380fd02fa10c418b82c481fb043c00d820f000a06f449785a701a60e2c18b89af010206042b2861701fa43c40ef879f10aa454475683c70b520dec00985df0b6e0f1496b82bb0ea21d24898859901164f349ae89b90651043e2d380d3071600141cb40fd803606f449780052889034e00d82bb0ea21d24040896b062e06f449780070b52169c002808b041e043c0be80d30772047c28840d392d6043c49780d309c2197c405892f0b32022c96b88a513ce3002069c08b04e6185c2a985b7023e05c200dc0d3032a24bc23d80050e9e17940c78a9d0b5202040458273041222ec24889db033e4df42c3801b01f906562d480d3077249e20b8d0d31efa166c776413d9bf238ac2cd8ec281a704f49c9813d000a3c24040900b0c2e083c7af803302e23b6c2cd85bb1fea034c806893d1301034e30b8081000a402c107813d02e23d7c76d92eb0f3e21542f086c501a505c68058f5f0aca3c2430b83cb04da3fd209ec0051e1202048058acd1fd63d7c2b580050c2e083ca088bff0f3e3c3c2228855196204f2048c08b04e602b2038c46f08e606540c7819d100a10a2004ca25142a025c510400580122b3404082151c6208540d481c7000e00140388009159a06f40488ef90c1605f2048c1a9038e02440048acd042a294c00380050b4e022c139861719b616dc180874902e108560e38007000a02442d3820f0ad608e43cf8855042a06a40408e130456341c048422b80e20204763820f012208e43cf88550ad6071c00380050b4e08560b8808b04e6185c10a41c7801201c45668e19038e397210ac6c50e920c042db85dc838f06a4002809100e20204107861717fe52f40e3813d0d8a0dba0cdc53705a500161338617010200245668091042a08ac70c8007161e01c42d485a704ee38cc610854f10a6216440c87fd06f244ec0028e01033612a4714845f278d09de0408009159a0854718426780122b3410a81bd1c3108ae10a8009159a01c471642158122083c5ff81a9001201c41488f0a8337022c13980df033612aa048c091010200241488fee835300240d44091801202440d4c1a902990246149808100122b341338b0f042a06f403884790b52169c107808b0c2e16641ed82bb15621d4432282c704ee1e843cf885d0f82215404883210fea093c14482cf045630f408f42cf9e5a426c51590968123178404890a92296419a163c009159a3882149c08100122b341338b0f00e2083c30b829310b61e9413b8e20852745342f08fb10d9e3eba133c215000e099c0b84277a8223822133c749057508560048e5083371d3c0cd40b98f4214dc3ae40918d9e1b548354071801202042d3808b09561d3c104851d0576124430184e5250201c40488d03239102460048215095501c61ef807108524b32004c267001202440458eb704ee3972004c293273216a4107861707aa0f1c9c9837b0022472416382cf0b7602e40048de90b36386205ccdf50b36389a004c0b900123792167cdf31d5602e472a42c7a1e2083c30b82cf0b760b1c711859b1be10b3e1488e54858f2fec6f288071c4d05f62d4808b04e605f43a4939e852702047308291837a12aa13bc2bb0e9e047a136c8b52821069601981a481232acc2648091286e16a41bd801100260e44040860726fa0f849d68f07094d024626485a90102169c0458273012250dc1bd88c300260054136827703360f842af84a684ef13242d480810b4e022c139874f07c212844d683c1084a154a0cdc4bb0a5e0edc2628467033502462d4837b002a169c045827327f20ec49cf865308ce1d2404885a284db4a0425541a592861e8c3bd879b10320ecc0d284d52271099e04082090955091607282c4845708ac1228a07080e10445be8209170909162038411172a) (ReplayFast.packedGroup 6 0x1c4c5838ab70a0e20240ff855700be1b62117c0fb155615e4158803f004a0b3c2f4822e859f408496e8712845f01d4389414181361d94a298599107e46240a0822e858f292472b4257800a08ca106c257257e2492020c039018a013401f8233000a0104114902103ee09a40f4859914ba0aa498e817e8083013401f8233045200142c6946d041a013401f822903ee08cc2c6800506ca01040f894c1137a24bc0a382da80830d94255820d00820044156914118a5083601f804d045208cc2c6800528da0b4c3a6871b002200fc0268229046616341068365059e0d7c54f818d002200fc0268229046616341068151000a004c49782d706360ad416382db8956185216bc24b0a9a322453142cf85a61d343998011007e013411482330b1a08340a881e9000a0d9401c80e906420cb419c805d059e24741a385c123ee292457088110a2e0c1c42181270fa62a0c5af933b16f10b4e008803f009a08a4119858d041a001c8bc819104d642b4167c0130412092a163ca2715262ef464a8bbe85770134726420b841614e208ec49b082204749e742a7975e022c50f412b977629745c4812b1f3109a61538a14848705fc5ef8b3329320a9a0bfd0ed151d05460959271009a04ac9928007186e24bc3898622825745f40a88007009a30dc9c7812b13d607e40f480a7106642bc045892f1cea12a4134805d04861c645df8931171105468be80c500ee04ac548867d01162a3c003804d13d607e40f480a7186e20cc38981510a0a2a2c9a787d110f2121a0a8ca851526017417382e522b61fb43f887d30f1e0b5c0bf815109ba2a22095c04d000e30dc5b5917d000e013461b8a8116c206c49f3808b16d20aec76587f1108e04ac3e642bb809a001c61b8b6b000e013461b8a8106aa42bc24f862285531d0439e8b86854f2d841418b6885430134936429981d213240a284628527013472b417582ea0e62025cf850a8e486c9c0804b0a810a46119800504ff15bca11427788ca4b320b0c161030b051c0c28c0882c30584966426d8b16486a133d2cd04c715cc2c5810a8447088c7384251843a393a0a5c2d5074104962b6810a823309441e684f109d6049408c87870a960a12092c5f30bd609442fc86c50de61be49a085f109d613c41e683d907a6094401284b50be617ac37286ef0cb6098c5369333024a0fec0ce8a60824b2924092814a84c730f45d492dd10ce29241318373029509566498f1c84a31be4a608713048b1bbc37282450ada07ca122c4f109560f4c73a8b0318320e9c81d4243976a2e1ca4b8bbc844b0af470241c7838e51b2105c6770d4e199439a80cd2841007600e80152425007600e820b1c3a08949dd8e6a844b089400e820b002a484c7028245209d08e62c6810a845725f415442258b1a051a10ac03714a500d601a80331c4108262a2853d021504fe09f8ebc840710c4142939a83e70d2c08541c7a83a16ca0decc9716b505be628816e837713041f584be83731c6c29341b5802e03220d7c03327ed067e463861909ba27f2085c5b1000a16aa036d4370ae2067c08585ab24264ec41e9804100da12ac49781b4821750dc002804d07a64e64085419fa86e067c30b8005200a01347318e611c32393c6f489712279067e2d980050ae216ac2c69213008608a20cad0c3080e2e4a0c4d0730d9e41ba0bdc6a907f105de129840282e31c6c9e641618b16051e1538005244d01361288365009a022c0bb83430312103c026808b02f650e402e8177068606540d983ab08f205840f48b87164a2eec0b88b6906b209542c28843028e47b20b8c04d011605dc1a185cd075611e40bd943900ba2e1ca4b8bbd17760654062807716a605844e9825f0192080410181a902e251346d8853d0ba213242628bae831301340458177032a05ec0b081890406067c2be86010353022c0c681bb06063d5478e419f832a06240bb85cd075611e40cf8ceb16320134045817702f650e45a9805d16120c8c487419f800e0134045817b032a0624987816113a6097c100827f0b9a05dc1a1943b036616846898b8104d201741d584792922210c3d888030b66067c0788c2f22820ac478d419f875611e4026816103d23dfc9dd8224832b01340458a8514ee09fc5474189809a022c0bb834302c207a40c4943b293251720c4d48916d105de026808b215e05ea0b8c0c516a63d5490b406b943e133428a404da7ca20d40b8817712ae1d3c0359131023e26cc97b9113077601343df84f8809b20d40bb89570e9e05c49f2811f016647dc97d92410c7a06242d885710ade0f940268651037229d405b4189862a047a0bbd3e503120c540b8811f106a1d3c0bb418982e220d49f291e3075a047c88983c90b9a30420bbc835000e1904882817127ca476c24592fb0322047c29383d3029905c62e68e7082bf083c0a69005031104fe1508e9c80bf08f409b805f0aa6090c94b410f972a2a1c17b8b7c81a7034c08784370c7a04fc142914103fe0a6209fc13f01a60aec3a784a9254e04fc06982bb0e9e1694087843702e252e40458c69160e10444c1413f82e2043c0bb88e102be10dc06992810bd217bc09f417782be175404592a7160e01840bb8a91177e2e245bc8591035e1cec9f686ad0fe249f442384c9259e16940118ac283031dcc138417da2820e4c2c9840882ef10dc0878177272e)) (q (ReplayFast.packedGroup 6 0xad416f40b1951e00345dd8095174e11f45c38081094a029c5da8485175e44bc20d84cb16ee437c9e48330814f02545d38bbb0cf62a3c0408bb5090a06cc26484eb11ce2e745d7884310520272040c095174e2a3c082800d091202c402e80a724e20cbc5118b8701022e4c9348baf173a04a407884d301c208bc0b640b1951e02545d3800d177621ac0768b86814f2ef45478095174e003402e80a7170e21ac5dd40a781622ebc0538b9c81632a3c04a8ba7001a14d49348a2301022e4a053c4dd151e02545d3841b02521aac0618bba812b2a3c04a8a23014e2ed46488bbb03660034052811d279e038c17c884516d22c943b88ba9017a026c5ac4095a6320252053c09501da2e1c0d8809524a62ef40068b9d014e0c945bb8bbb05ee125c3348beb0cfa02c2053c09524a62ef439d81b1001a0d6c3f687eb10f621c40538bbb05ee144c24b8c7c814f02549298bbd0e7600340d8835b0fd246243f6887b037e25442688baf026649a45c98bbb05ee125c33482870d3e124c38786770cf22da41c481110ab6068c0898cf516b2029c511819502a9025602e8095177a033c5c380db16d20ba41fe8b9c81b702545de805d001a033c5c392910fd621c43f487d90fe21e3c5ce94b5029d033e1b28bb5173a017404a8bbd09b6069c01180f110821e2c6138b7700ba03c404a8bbd034e0fc45b48767177502c6a5a8b68812b2e740588bb51776017400680f1092e02545b482f101b61e0c3f68681065e2e1a04ac0b1176a1d2c5dd809500ba069c00680e9065e2e1c1548f1d02360d6c26987ed175e1e0c067411ba2da1722074c6b71eaa527c259830b026e0982067c1111776125c02e80f101622ed43a58095001a1ad418585f72012288c08d8b2517520b8c5ac81e9113246243f4832f170e0bdc34040b19776025402e800d0a1a12745ce80f1091e210c42587830fe645cc5c3874d0676036c5b4828506c6063408d8b25019e4bbc5d786b509d6492405891a081b70bc410d40cf895a45045ee80ce812b0174006868b16d22eec08182f1012a2e1c34087ed0f0623ec5ce40958d162da402e833b060a00a65dd82f102063244a128b9c801b2e7404a8bb5001a01341b28b871776253c54782f7092e04e402e879901e22ef47028873115a010454a812f00522b2433a80db01d22e9a09ccbbb092e02545da800d009a0d945c382f70362001c4a78061037e2ef433481790f7e2ddc13586ad03ea0ef433a84c909a24b7c9998baf116e04cc09c816e82f302545da800d009a0d9400387230e364b7c3659020801b0034547414f80ba2ef426e8b870e760c0c0d58b7706821ab46139359052e1b6a006c00d00ba02545da8365170e2da44a782e9173a03c424a8e0504361e6443988ad00822a540eb8781177a00a43c580db07e633445d78f1d029d03a635e83f31b1500365b48bbb173a02545da8365170e2a3c17481b100c22ef439d8669092e003204acb9d177603a454781b31eee210c3c18095157e2da204acb9d177603a454781b31eee05e404a8b8712a2253419c83f1264601745bb928f177902561a9809520420bdc0e6417997760544511804d082205e45c392ef03d505e65dd8f9d012b02545ce80e989b2135c11e805c812b05e41a9894f1ace47b4a26804d10860c84135878304ba2da4a5a829510362e9c04b81f7204207340d4843901d20afc0f189291eaa0254181425d951e09745dd426b86a63c745bb8061064a2ef212ed1ed0487210c3c18abe847b01845de422f85ee2eea0c4c08b1601034e0c490748123095c1d54077805207e432e406584ba090c117803b011601dc30b863d24fe146c32080bf0e661d3c3a4931501a60d5c681809300ca2dec1ec8091063a04e411e8bef18d21d6402e89ad20fa41bc814828f0d2e4cf415340d3845e09741358e5701a6271a135c22f0c7a4844045827313f200ec12180bf01121b241ec83d10c821d3c93f808b0eb231a428d924f0e92034c0ff836916aa09ac1478b35278208c2147c75908165314166426ba08e20bc2668b6c84bb08bc0914243845e048c937822f800a463a095cc1703e204aa0bfc1cd02fd081e03b829883ff073483041a5887e069204ec47f0139020624480808123181c04840218ea20c4a009c0130041074e01b9218839b05446374135841e0132096c1d30259044e0e6835c818317ac06040758822044a035c5f30b1d019e14a82dc80bf0d0418782c4807f104c72b40218042019c482401b807e017c4c9801a80bf00fc3498673007e1a4c810804d000e010416080dd074a120432e87af03f2081a01fc03f0be6142c026403f809a408406381f703d2006c0ea8a5d014a090a00dc007057a00fc2ea80fb00be006c810811723ee0e944ca80df026a0974035824527260a3a035c05d10c608f426e8c6307a640a200dcaab000e12442bc8025155600142f482b1007e01ac07d8075000e518c2f8805f0e360c6407d8ae1144a26e400d8a5480d7017c07d8007155615e4158803f004a07fc00285f128c612444fc851b0e660c64035826b25da2654570891c80d703ec6348759193608bc1e18ae1144e285c0358a18845f4184158803f01d2142495a801a83ff17140039021022e2f9c2fa91f7074a065c05581fb048a16bc1e280df0985017e07d8aab056200fc11782cf0b8a001c2bc802501a6) (ReplayFast.packedGroup 6 0x14303808b04e601bc28d81e30bd2221405685f9053e4f0405092f680df038405b857901524b6c23484610b2e00142f488850a3630ac9e08b0b05564bdc03780b50cc1038612b80b78102181c2f880a908f2022ca3280b723e205340c9857707ae0f4c9bd83c9009a27e493f88051cae06741c782e316222b844fa40b7815214644f492fb08d60e1c88182e125ee0a8c44240a987560b541199393074102860968790802b02847364011802200f40524011814a34ac9c9808307a600441e49357179e00540dd923f12fe4e6a00ac3d32726004400a8bfd0466013472e4015833e104c011401187a64ec4349857706122d3c1eb83c91a560dec1c78011002a42ac0748a488107020c16240a187d239ba041c083011602841b2802100260a44617804d01c1028604180a105aa079a050c2bf0dea020c04583d307ae15dc0098291185e0f240268e57010a19cc9cf890b05ea2e5c21683ad0f5a2252042c08b25020e3c05b4083857e1bd45e7403781c608ca007c151018a022c003802302aa07fc0418dc50b6a1014007839701ce088a007c0a9002604240b9808b0046055400380831b8a16d42fd8405009a08040ff8135286e39c474a813f03da0d9c01b8569039207743d1810b0a7a4e1c6cc8139271e06f475d8e4703fa0d2413c80a117121a3c1778b810c3a4504a5a80e516de021411b805d05ca049c00787bd102a1ab43578822801f03fc080800e821702a408481730116508a084c08b0046055400380831b8a16d4202804d0152377c9f4895f0211020e02680a90b16020c9f4810a8107022c01181550152162c4d281c30106103c02681ff000e52549e081fd25b65324345812f02c2088a097c041025d0586054858b134a070c25540a9800e01340b08231292a02a485583d101160596622802282c3022c01192bd07ae31120aac04d0382377c1a880d501922d4ca27871d06ca07c404686c90ace005c0a7c4ab0041052e0a58e9d1c12114c74b4111822204fa0a5c1a1142104f6292888a82731d141548b88826f256c09e41339d2a039e9c9939901cd04a62b8823881ef15c408540f580b24b54a0040f196a645ec2b340e79cae08cc02640bd88b6066202dcc55042e2e147c186a118a9011e1e983c907ae039c69590f1008e02f42b481df0f4603c4878856903be1e8c3b4825b117a2e5c0a2805a81e33abc7068459081902f61e983c91d9238544b28eb080b7383c1c28e02808f0f5c69590f101ce0f4c1e48e251c0238cc716805b028a03d422c8e29017a38bc90980112702388c023858d0249011e712836b1c2e072c0238ce501a2386c5ee923f040502f62cc85551a3a119400a80bc81cf15dc9bd8d1d07ae37fc6f285691bd643c40ef879b22320f4c6fd80f11bc611641e48df31bea004400a80e71bfa4e046f883e9266e379c092858d146a0c32073c56903be1e8442e94070c8a47341ce84651be1021e16482c5065a4e6a012d19f047e15cc1b0835f03e2266c38e818f05c6009427d810b00da162c02984ab253d014e01194ad182e0da420a827b14fe20bc5a4402586be06341b0871b047e266c0f891bf298215cc012831d1686190c3fa806d07bd009611f83610e3a0d7c0c782e3058608ac10482c3053e08fc1b0871d06be063c171939b233e15cc012855300da162c2558c75086a39d46118b9e8027039c0c28087000a0bcc071805304e615bc0a382090f2603dc2c684ab025249041f283db00260f1409983a904dd04ce0cb81910372130a094c1610b06014c0438005204100d601a8ef681cf15bc9cf808701c6001402980e702522a6c25b8281095504a6030835681cf15bc9cf808701c60014029827301ce2a6c00a92d101ee0f92073c08701c6001402984eb07c20f941dd9385007a12dc5248174810f15bc0c2827480a7022c2d9808b05e615bc0a3858d018a021ca1182bd0566377c5a980530dae12ac0739271273d047615d8e4d025239ec002811d001904ae312800c8253038c15d411d8c4a39c208dc395159e39d40258e6c82270adc702411188b618ca082d1f1259903c66f18df71bfe06946f2409588ca0252076c4a708f62b2a074c69b235e464c525838f094e1c7421990ab178902de402892480430eac01080b70ea21d349d881250741033e0b28be080430f5c06283d307924e1c2948021019e0d7c61494c103220b1c52485f527621a4c4408175041204ac9c28ba2819f008429480cf01d100861e4852905aa008499384fd1cae24bc0c88805292a2b12074d38717d9033e1eb80c501aa17a42e3820903ce13f415c82b705560bfc0678a491746088c54840b781da513c1b093870a52052c22e85f503ce1be437a82b7016e03a2076c209074103a64bc8ba3173d038e002820517f903861068e5681b74c4472f40cf8a7a15342e282648187430c01140bb804640849918339065a0d944de805d168e52b414d80ba817b4fe463340b18c420032053c30d161502762bc830916f502561c5838d0a8e533a040c58b024900a632486d106f9008e5478095174e00340408bb5090a2eec33d8029177a2e74011847d0cd211dc4218b8716d220a41f89349013a2ddc20c8baf030601748d384ed02e100a65ce80a701022ed45dd8a8f012a2e9c006894f08fa12945c3874d067602c419e86b500ba00a437f870123c22da4337824714da))) (q (q (ReplayFast.packedGroup 6 0x29495e837707ae15dc1e981331a360e3c0a7811680d7395c06992bc80a700dc052802300ba01442ea805300d6013411881f702c204bc0b280ff0b3e0a6c24c81ad1de20fc42fe8b4a80d700dc02fc0a51cad014e01b80a51cae00dc052805127624af41e4857707a6014c60f8197023e26b475b4053809a00dc0294051806e014422e8bab010201ac0b183ff032e04942c6805f0bd62c4c8e194c100c2020c06982551361020e72b806b80a204942c6803708ba530408c80610036055405281750202071a028c1190bd617cc0b68061006e08c40b58007004601740528233010605c496d805111b6023c035874d003603c407f859f017e1a6431a4083a92a4af475280ad1d6e0f5c0a2808282e3001c01b924107fe13d407f416fa9920424119416d806e01342d9816b9cae034c936411182223a520a9c40302660ddc1cb410381a6395a067d46f108621ec3e9849d0e7e0bc4081935102d60a5c62140358692026c0a9400f842a074c01a4009801e0022005c00f0015017e007805e80a7003c0294077801e033a00bc01700ed02ee00780ba8187003c061401b801e006a0b2c00f2959058e00782c682c3003c60b415f801e09a20adc00f10c505560078be682a3003c1094143801e374a08bc00f022d029600780a4827f005c62840fb801e03ea047c017011d01ae00b806a827b003c2774137801e1eba09ac00f282d04be00789bc825b003c5834129801e058a08fc0170989042e00789de8213003c8eb4101801e190a07fc00f204103c60078a5c81db003c98440e9801e279a073c0170d9103960078f6881ab003c45340c9801e228a063c00f143903160078a268183003c51040b5801e279204ec00f143102360078a248117003c50b406f802e154a02ac00f1425005e139800f801e015400b806f0382513c06280d501e21c74046898e80ab07c4007c0c1001e0152037c06f011616ca048d2170b96173a037c091001e2c8c03781890123064c04885cd22fa47c446590052579024661790051829003e00793930121003e007809104ce003c9364091812202742cb81c31349027604e8091046604a400792cc813b02440e186010b2a2d4c8bd84471002070c0628ddf06a2023413e40918122377c14282e3094e31aa048c00f01160d9411488950b663192008d3932579000600880011c9e0134002800c802300440488e8e8023004402380e480033a1404e8e85016a393c3128e8f01c6000205ace4f0c2e3a143128e8f001e241c05a89b0813b00443138e4e81233a14727800f016a48c2000c0011c3e393c0078037009a00941138037001a031c7b440019cd2024473f80011d0a027474880131351027612880911cfe00045ff844f08aa110c22d89b11d123a2c743804b1c0d024674280c901223a3c06280b4812300040ec8e850122027474840918026393c048812a813b03246f68e850aca00bc0738e07109232f404e86a481cf4e6400040c987ae3a3c7428e4f0c4a159400083cb1d06454442d87a51cd209449cc94111c0d000602380111d0a032491880011d1e03960588e4e81c3011c5924001800202d2064d2311d0a032474780d3a7a202d2064c0111c8a16f4742861f2786076410f8220813b081c6f64097806e449a027c3c71cdd005e02782b900de022c15b82ab01a6005c049c09d1c99005e15c82b70556034c00b90050541005e0278097018a0ae40499325002e2d4c6ef81a303860adc155900901a60cd403780c90461034e062943701a60302064c0c925ee131a064c06f01164f046e28522812f024c02780c51bbe0ae415590092906450416e8aa502e60f3c12991ff01d9024e062804f0572030404582b7055603840b2804f0126030415c80171bbe056c15b82ab01c203240e18b5303a203940f2871310ce025c530899d190205f4255824881cb401493640e1a86e034e0078e631ca2380c45c8e4a8183003c726409da1fe0032049c04f038206d4062404f8126013c0694093a6824c64045804f000222245a9809c809f4c942bc81d101c24d0459f93250de21b9c2bc81d1055611b42818dc504a6013c1ee83d10b8a03042838093027903869a08b3f0de21b9c037808b0bd611b42a484df0a4604f2069c06f011615e45a785f50b8a05da049c08b0fde01bc04984051ef6050a05bc5d70415024e04582a480ab01bc0458023081e1692008c055008e41c40499083002248c205ac0370021024e2ea80931fc102be4cf83de81272934023802280ab003c7f0400b801601548a7809281532b1c221845b1e79028609b80d2810b467c2554083a7263baa037c00f1cad01b601b863e80bf4bec1634047806e18f2013c027006f02a4023806f257a00dc03783c9166a17bc9bd83d307ae011c045806d000e02bc1bf900500be020c1b292870cbe063c4859273014101b6023803700de0f2459a808b28c6047a02fd005185e2492023c5f10bde00dc037808b000a18dc00981f3008e0f5c1e483d3273240140bd91db02be2494042836500be01b2023c0050bde09d201bc06f0526001405a8acb257a083c01b9393008d00de9c98036816b3a7c1cf8eb8815b3a940998e0e8143050c20389e680df02a40379495029a15dc9bd83d707a60f2404a808b02be02840268e57121624941b2891281430014118406f816e001411880b701c215e496d80510b2e) (ReplayFast.packedGroup 6 0x141ef813b02a9006e00281c7056e00641b29399003602049664021807207640a8808902ba055c0138e5702a2055c0ae80770582004c01088ff0075009e0eb83ef259900868df813f058201240868013045a225200ac0151cc64e14009926c802b008472b8e610ac209640f0879f10aa00541e380270c3e153c72e4027802a4e6472f40219cae00549cc81d91cc200ec30f8edf004e3fda00ace51002a00840b381508043005473093bb088637a40138e5900423952013c70d1cad008606f8277085d00569dd84551cb9001601383ab08f20134961874f012e009c02382090e9e001401b806d009a181407b893917f24b32005c0c501160c9404e4005801600149658027029a02e405684e70209002ea1b8122800b009c026400382d204a406c40019ce2002c73580d31cf6001473c861f0076002c73580d31cf6001473c861f0ab6000c00080211cee0adc15582b91c0a399473e864901a225a4515886d10de032c42a8a3d0bb60bf42dd8058800b002c73580d31cf6005470e804323223934002812a802b002c735811d002a37ac9cc800b1cd6034c0108e7d12d239dc73d8e0508b2017a00ac00b1cd6034c010811d1cfa25a473d80030002050c1e58e051cde00cc9de4003801639ac00a8deb286e002c73580d3000639ec73c861f007500560018e1d001639ac0698e7b1c8616f40108015023a39f44b49246802b000c70e802f001639ac0698e7b1c8616f473c861f13e5000e721800102260004010800b1cd6034c00189690051000e0108e77001639ac0018e6f002a21643b4802d079637aa016c145005a4e2200ac0150001000e0008003002b0054014c2b91cf900560058e6b01a639ec0108e7712763932001c3af0002008473b800b1cd6214c42c8857223220ec42e933727660f9c00a84af1ce6025473a850f089a275c6f582b9286e0aac73e8e7927523992000c031009639f40058e6b01a639ec0148e6f0b76008473b80010daa38740d791151c0a01c49de88531ce6000c88c81870e2d00c60058e6b01a6012c0278e0500620194a1b8092809f00a4010800b1cd6034c07d83e08097002c73580d3023a011c049403b846630bc07040298002008473b800b1cd6034c73d80291c0a0f2c6f5803b1cf2187c03f403b80164e647354029801639ac0148e79023a0f2c018ce7d001639ac0698e7b004239dc6f58ae1097100a600080211cee002c73580d31cf6187c1e5807f1bd500860058e6b07aa008470e8deb001639ac0698e7b0e1a013a010c00b272639aa005c0211c3a4eec0058e7b003200a412284e50176031c73e837708b62b3c8ea8e0480430084738800b006239ea010c00b1cf600a41228051004100a60058e7b1ce200a4018c037018500a601480c71cfa39dc22a800b1cf600649ab8861004300dc05980211c9900a60638e7d1cee11540058e7b0032143436280291bd613fc3fd885d1072138c4eb81491c0a000415b8e1d11660ab47324029801639ec00c9253006e00a4080810926ae018c08b8e4c805338740638e7d1cee11549dd400b8016012c01d80291cee115402b8deb006200a473b887d0ff221540cd889e80b347047374057801603ec025ce1d2776002c0148e7706ee1154224843d1cfa39d4739811d031618a2014c00b00ae00a407d8860805300a41bb8099009500a61bb85d500b2031c73e8deb0016015c8d980af0ff6399442e802900020adc4304059801603ec1e78e6f1ce204cc02bce7106ee002c07a83a30cc6113c08d8e7880770af473e400b86ee04640058e4d009a089c60a400b829a002c73e811d023d002e08c8e051cd6321401d8001001637ac02c823500ae01e201dce051cd602f46f5800b823239ac5398e050162053471b8125023a39f422d913b0fee1ffc3fd87f90efa217442a800b0cb20002005c11d1cfa116c726803b0ac60d9c00682ab1cca002c32481ef0bae0df2058c11902e6019473c80b11c9904667028e1d1cd60464a248e7c826716fc2a88e4c824b053408fce791c9a064c118940c8233047460a40599cd6016407ace7d018f047473c83a31ce1016672180591c0a031c02540599bd6390c02c85bd1cd6116c89d8471145a1fdc88b83712801031e15882b71cca18ac000404b9bd6387415d8e6b041e4bac5ff87a30ffa305408e8e7d159e44ec27f844f1c0a39dc73a804b0431026604c8ae1018d02667358e73159e1114112407f95c201fa03cc2ab1cc900d626d9197108221c43c5883f0fb2212c20a8739068a1b749ac812712ce1ab43f080790db619240e78035038a026407a4083806e020a083c6170271040e01b8bfc817f112c00c40bb806e1a4a05cc03712d502ce01b8992815b00dc898408f8c1e027202bc56100ad020e0ea801880e310fc038401b806e006a035c1370099017e2b2913d0172491a029c107011501461b2801980a200dc5fe8018804347dc07f401980a6014401b93b10032065c0c88ccb07ea120c059808304620d34345802108f201ac29687551852017c01b85d5014a02ea035c053003200dc02893b1199602cc9c380828043006401b80512762014c66580b3004203fc047401980a60064118949500a24e1c01b85f5169e2f4200cc051006e1a4c9d8804d01060064617806a811f040c5974083809a00dc02991f1032601ae5828e5680a7014c028803700d6)) (q (ReplayFast.packedGroup 6 0x266c00640258d7e003200fd4b900190076127802c802f4bbc0064013849e0392007d2dd0019002e055800c800f07ec006400383ee0032000cf7d007600040ec800326ca08a407e81e9001e0bfca4a9141058200bc034832d0021000e0018007072d000e001800a801f076402f400b83b2000414882c4800300ec000800780d64d92002c09b013e01f2000c03b0086001400081d9045207ec0fb800b056a15bc00393c5003a261c389400b808600040ec82c90016001411481f9001e223c0eb80410702396a007c00503b208a40fb800114c600dc021400b8006004c1644007853a01bc00f8241126e4a5a002c03b000a00040ec8061237e001c15a802d0016013c0df800f0ace04c40ac8a6301760bb2007c005001606fc000800701f2076411480d72666039c16c8351002d002e0028001237e001c016800303b208a400593c1253d002e0028001237e001c0168023056a000c0ec8061001a2f644978fdd1cea002c0a085a4800f076411481e9046616640028001237e018400682c90026008c01685fd06ea02d45428a9311321cec8c4885f26d9001601d800103b208cc114858d000a15bc4c3800503b208cc0098229000e4f040124007841e076400282b5001e076c3cf8855046608a42c686550ade01bc2db801301c60a2c14a805d005a011c1ba8565150a2a0c4ae85e2800b00040ec82c90452001c00293c106c21c7c1af819100060d94031400583b200041648003000e53041b2800d07e207641148233006224bc0028fdc800f001c0ec8229278200041648003004b00b494f4007800207640068bd9004600b40128007047500960838025125e04b401085a4800b008c0ec813502823102000c2ad055e001400083ab041e052c5ff4001800a07640078051000200ec0ed80b50f421f5c025802300ae09ec57e800d25de021a000c0011d2e04547044005800a00640038058800b0014107803a800b014c002802f009a0d940228054809b01340f4802d03ee004202acbff0152118408840058076008c74a802f008a18941b28005008d014e0ec806480a3394410e80008097076401d822906ea3f1478180531fe23fac44182fb15c63fa416580a6808707640214025827a0092024c02300ae00a40288049093e167c3e54025804624bc0124027882609c2012c04500b5008620a9453108e00f2006c021001a2d32010c021016a008c1a981ff007d00865ad802302420152006c00d26462d72006c365001a2d5a00bc1bf09e62cdc2ce400d80aa2d6c00b800d004a008401382f700e900960068b4d082a005c4888a7e801b0ce40064017801a0ce4016400d80ba00340119229169900360128b5b001a29fc48d8917169600561938034801b003400a8021002e12741fb4025865a0fc45ad850d0096009453f40738c361884126406387fe018a038c1b7036602d2036c0b500462a3453f807100b90196114803a804b033c5a44003805e01340018233095600bc1b2802503d20134016822729720042012c02f009a00941184047805a3982002c005005d0046011805100521c6402b4005804600142098c3d24820f9c107824f0a1a011c3128011010239ec1b280e88023004462240478512105c3e18816806b049c39b841509b600d40758306807b09ec2fe87bb10d2226496986308073465c42088710f1620fc3ec81b70e861ab44b386dd184e1f849ac832722aa46d403d80d128020a343db87b50ef62174079801b0cd500d68cb88410f1606dc01a80ef184d006e1219196800f00f405f92510322001c72b8083008d001e9288191007a2a742789253000a017401185f3017e00e4017804d000e189c00d806d02de2f8a01ec03d09e20f6c1f280730e96470419a806480e70cbc9288191008e00ba038c5fd04f6136c676406d8e2652e40164065a5624ab4048405982060042029cfeb0d2a3fc200dc01b002100c62c68147044e07dc011802d00b21cf4991836507e20ce40188165008a1a8c029805d14d60c9c09384db107e028c183404f805e0d94030804e8097008c02a841516ad0046021802f002215e400c804b0e96013411892db11b611a4003830a809700641b280b30a7600b2021c23300770134017c02f1cae49b406980db272600ea017c02f0d7215c4025802f27261ae2017c0130006395c0008e631c0601b40358e5108b601941b2802f27763862017c26d008615cc017810b0826008a036d2cd00d74e4c2b8804a80cb011472b4005800a030a031c00502a5017e002827e804700140114059800a058202bc00502fd0146002815e809f00140ad404b800a508a024c005011d011e0028116808b00140524043800a08fa01cc005189900de002897c806700140354031800a04ba017c00512bd00b600280fe805300140784027800a2f2a010c005152d005e0028bc6802b00144b7400d800a25b2001c01b004a0034001939900423862006c01b0006009400a8e1880070014012801b00260134006800300ee0544114806102ce46fc0ad80ff014201140fb841301d1000e002804d0082009400d939900260f941ef801702d20ab41148a9500060bfc255836501fe03b48fb80c313c63a52001c7f52382097c1968002802f00149cc83df000e0134020808501fe009c06e83a500e6005a013c0130581009600d939901f60adc15880050026009411f8263259a) (q (ReplayFast.packedGroup 4 0xc01180010012005c2fe8349016a0304046849d00e21d0c06480d506724c8c1f8805d018a022c09a82d109b61ab409382eb030620fc42080cd005617643c586750cf21a3c6138211016e03bc3b18004800300ec0118003264600045dc8a93177e1d0c20a800e8003000c25580010672004c1af818d0022005c017802d046a04040038025125e000c19c805d001a39d496088110fc2002a008c92f0021004e00184ab00020ce402e8321065a0adc15c800d002a005c497800300460ce402e800d003239d44088415251a004c421883f0cd21f3c43d900d1ba243ac3878072802b008c13d869106ea166401b400d801a0c9c5bc40138046136c0098a8100722a0a009c02309b6006c5af8923123e0052008c0230e6e00845468023008a1cdc13d803d01360602007c49d105e008400b8b6c800312ac022892f00010036011895512b22de45db80351521002e5ba8a83019e2d7a001c03b002200347268209009200740198003001e0674005806704950036011812d0e26004c0148057003a0a0c0068031170213a40874013825a00fc0114011804e004c00f823103d2004472640278026007c38940138046004c726823103d2008c0098107025a104c01e809b0ee61ee40138a90806f093c036400d987a0032018cba9001900be54f800c805b) (ReplayFast.packedGroup 0 0x20d9400140018076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32153 : (runProg 6 (evenMask 217) (s32153,get4 s32153 0) p32153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h22 h36 h68 h76 h86 h88 h90 h92 h100 h102 h104 h106 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32153 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R (R Z7550 u88 88) u104 104),(R u1 Z3 1)⟩,⟨Z960,(R (R Z4768 u22 22) u86 86),Z960,Z960⟩,⟨Z2029,Z5727,Z2029,Z2029⟩,⟨(R u63 Z2826 63),(R (R Z6731 u4 4) u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3864,Z7729,(R (R Z272 u22 22) u38 38)⟩,⟨Z1201,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1201,Z1201⟩,⟨(R u36 Z2247 36),(R (R Z5970 u4 4) u68 68),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3037 63),(R (R Z6830 u4 4) u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4162 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1454,Z5143,Z1454,Z1454⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6166,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,(R Z7084 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z732 15),Z4456,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1771 36),(R (R Z5367 u22 22) u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2594,(R Z6481 u92 92),Z2594,Z2594⟩,⟨Z3433,(R Z7276 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,Z7630,(R u65 Z28 65)⟩,⟨Z985,(R (R Z4795 u22 22) u86 86),Z985,Z985⟩,⟨Z2108,(R Z5820 u106 106),Z2108,Z2108⟩,⟨Z2872,(R (R Z6754 u4 4) u68 68),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z320 15),(R Z3976 u76 76),Z7758,(R u15 Z320 15)⟩,⟨Z1273,(R Z4987 u76 76),Z1273,Z1273⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z6011 u4 4) u68 68),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3096,(R (R Z6850 u4 4) u68 68),Z3096,Z3096⟩⟩,⟨⟨Z618,(R (R Z4262 u22 22) u86 86),Z618,Z618⟩,⟨Z1500,(R (R Z5203 u22 22) u86 86),Z1500,Z1500⟩,⟨(R Z2501 u104 104),Z6298,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3252 127),Z7123,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4624 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1829 36),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2665,Z6547,Z2665,Z2665⟩,⟨Z3493,(R (R Z7399 u88 88) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7657 u92 92),(R u65 Z70 65)⟩,⟨Z1064,Z4856,Z1064,Z1064⟩,⟨Z2143,(R Z5838 u106 106),Z2143,Z2143⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z6779 u4 4) u68 68) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4052 u76 76),Z7795,(R (R Z400 u68 68) u88 88)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5036 u76 76) u106 106),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2343,Z6062,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R Z6875 u4 4) u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z677,(R (R Z4294 u22 22) u86 86),Z677,Z677⟩,⟨(R Z1550 u86 86),(R Z5297 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2528 113),(R Z6362 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z7154 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4680,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),Z5432,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2727 113),Z6655,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3547,(R Z7497 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3827,(R Z7686 u92 92),(R u1 Z213 1)⟩,⟨Z1168,Z4894,Z1168,Z1168⟩,⟨Z2212,(R Z5864 u124 124),Z2212,Z2212⟩,⟨Z2961,(R (R (R Z6804 u4 4) u68 68) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R Z4106 u76 76),Z7834,(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),(R Z5071 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2370 u38 38),Z6118,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3209,(R Z6977 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z711,Z4320,Z711,Z711⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5341 u22 22) u86 86),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2546 49),Z6431,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R Z7227 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4728,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5607,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6710,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3596,(R Z7519 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7558 u88 88),(R u1 Z7 1)⟩,⟨Z966,Z4776,Z966,Z966⟩,⟨Z2038,Z5731,Z2038,Z2038⟩,⟨(R u127 Z2841 127),(R (R Z6738 u4 4) u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3874,Z7736,(R u102 Z282 102)⟩,⟨(R Z1205 u22 22),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u36 Z2251 36),(R (R Z5986 u4 4) u68 68),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3062 127),(R (R Z6834 u4 4) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4176,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R Z5170 u124 124),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6186 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7090 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4470,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1809,Z1809⟩,⟨(R u113 Z2622 113),(R Z6490 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,Z7292,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7639 u92 92),(R u65 Z34 65)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z4800,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨Z2125,Z5824,Z2125,Z2125⟩,⟨Z2880,(R (R Z6758 u4 4) u68 68),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3988 u22 22) u86 86),Z7765,(R u79 Z335 79)⟩,⟨Z1287,(R Z5004 u76 76),Z1287,Z1287⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z6019 u4 4) u68 68),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3126 63),(R (R Z6855 u4 4) u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4268 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R (R Z5207 u22 22) u86 86),Z1516,Z1516⟩,⟨(R Z2505 u104 104),Z6311,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3257 127),Z7128,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4636,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 (R Z1842 u4 4) 36),(R (R (R Z5406 u22 22) u86 86) u124 124),(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨Z2686,Z6555,Z2686,Z2686⟩,⟨Z3500,(R Z7429 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R (R Z7670 u92 92) u104 104),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),Z4879,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2147,(R Z5844 u106 106),Z2147,Z2147⟩,⟨(R u49 Z2921 49),(R (R Z6791 u4 4) u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7814,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5043 u76 76),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2348,Z6070,Z2348,Z2348⟩,⟨Z3185,(R (R Z6880 u4 4) u68 68),Z3185,Z3185⟩⟩,⟨⟨Z691,(R (R Z4299 u22 22) u86 86),Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5314 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6378 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z7159,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4692,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1956 102),Z5453,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2738 113),Z6666,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,(R (R Z7504 u88 88) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3831,Z7695,(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R Z4899 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2223,(R Z5869 u124 124),Z2223,Z2223⟩,⟨Z2977,(R (R (R Z6818 u4 4) u68 68) u92 92),Z2977,Z2977⟩⟩,⟨⟨Z459,(R (R Z4116 u76 76) u124 124),Z7847,Z459⟩,⟨Z1400,(R (R Z5076 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2378,Z6131,Z2378,Z2378⟩,⟨Z3214,Z6989,Z3214,Z3214⟩⟩,⟨⟨Z716,Z4352,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5349 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6450 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z7235 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z917,(R Z4740 u76 76),Z917,Z917⟩,⟨Z1978,(R Z5633 u106 106),Z1978,Z1978⟩,⟨(R u102 Z2782 102),(R (R (R Z6717 u4 4) u68 68) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3614,(R Z7525 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R Z7563 u88 88),(R u65 Z19 65)⟩,⟨Z971,Z4783,Z971,Z971⟩,⟨(R u36 Z2048 36),Z5746,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2850 127),(R (R Z6743 u4 4) u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3879,Z7744,(R u102 Z291 102)⟩,⟨(R Z1259 u26 26),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2255,(R (R Z5995 u4 4) u68 68),Z2255,Z2255⟩,⟨Z3085,(R (R Z6838 u4 4) u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4190 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,Z5186,Z1481,Z1481⟩,⟨Z2475,Z6202,Z2475,Z2475⟩,⟨(R u63 Z3238 63),Z7101,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4496,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R (R Z5393 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2633 113),Z6518,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,Z7321,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7643 u92 92),(R u1 Z42 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R Z4831 u106 106),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R Z2133 u106 106),(R Z5830 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2884,(R (R Z6762 u4 4) u68 68),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z344 79),Z4018,Z7770,(R u79 Z344 79)⟩,⟨(R u90 Z1322 90),(R (R Z5010 u76 76) u124 124),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2312,Z6030,Z2312,Z2312⟩,⟨(R u127 Z3151 127),(R (R Z6862 u4 4) u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4272 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1530,Z5236,Z1530,Z1530⟩,⟨(R u49 Z2512 49),Z6338,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3263 127),Z7132,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4648,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z5410 u22 22) u86 86) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6566,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3510,Z7452,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7678 u92 92),(R u65 Z130 65)⟩,⟨Z1130,(R Z4883 u106 106),Z1130,Z1130⟩,⟨Z2151,Z5853,Z2151,Z2151⟩,⟨(R u113 Z2943 113),(R (R (R Z6796 u4 4) u68 68) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4080 u76 76),(R Z7824 u104 104),(R u1 Z414 1)⟩,⟨Z1355,(R (R Z5049 u76 76) u124 124),Z1355,Z1355⟩,⟨Z2354,Z6086,Z2354,Z2354⟩,⟨Z3195,Z6896,Z3195,Z3195⟩⟩,⟨⟨Z695,(R (R Z4303 u22 22) u86 86),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6394 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z7167,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4700,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1960 102),Z5595,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2745 113),Z6685,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R (R Z7508 u88 88) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3847,(R Z7715 u104 104),(R u65 Z238 65)⟩,⟨Z1187,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1187,Z1187⟩,⟨Z2237,(R Z5907 u92 92),Z2237,Z2237⟩,⟨(R u90 Z3009 90),(R (R (R (R Z6822 u4 4) u68 68) u92 92) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z472,(R (R Z4127 u22 22) u86 86),Z472,Z472⟩,⟨Z1404,(R (R Z5082 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u102 Z2388 102),Z6146,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3218,(R Z7021 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z720,Z4360,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5355 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z6467 u92 92) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,Z7246,Z3395,Z3395⟩⟩,⟨⟨Z939,(R Z4747 u76 76),Z939,Z939⟩,⟨Z2002,Z5647,Z2002,Z2002⟩,⟨(R u102 Z2793 102),(R (R Z6722 u4 4) u68 68),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,(R Z7530 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R Z7575 u92 92),(R u65 Z23 65)⟩,⟨Z977,(R (R Z4788 u22 22) u86 86),Z977,Z977⟩,⟨Z2083,(R Z5750 u124 124),Z2083,Z2083⟩,⟨Z2860,(R (R (R Z6750 u4 4) u68 68) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z305 15),Z3883,(R Z7752 u104 104),(R u15 Z305 15)⟩,⟨(R u90 Z1265 90),(R Z4980 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u36 Z2259 36),(R (R (R Z6002 u4 4) u68 68) u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3092,(R (R Z6845 u4 4) u68 68),Z3092,Z3092⟩⟩,⟨⟨Z588,(R (R Z4254 u22 22) u86 86),Z588,Z588⟩,⟨Z1495,(R (R Z5197 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2479,Z6222,Z2479,Z2479⟩,⟨(R u63 Z3247 63),(R Z7113 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4510,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1821 36),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2647,Z6530,Z2647,Z2647⟩,⟨Z3467,(R Z7340 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R Z7648 u92 92),(R u65 Z66 65)⟩,⟨(R Z1045 u22 22),Z4851,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2139,Z5834,Z2139,Z2139⟩,⟨(R Z2906 u104 104),(R (R Z6768 u4 4) u68 68),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z369,Z4032,Z7786,Z369⟩,⟨(R u90 Z1332 90),(R Z5032 u76 76),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2326,(R Z6046 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R (R Z6866 u4 4) u68 68) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1538 90),(R Z5266 u124 124),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2524 49),(R Z6350 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),Z7144,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4664 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R (R Z5414 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u49 Z2701 49),Z6597,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,(R (R Z7489 u88 88) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3816,(R Z7682 u92 92),(R u1 Z200 1)⟩,⟨Z1153,(R (R Z4887 u106 106) u124 124),Z1153,Z1153⟩,⟨Z2155,Z5857,Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R (R (R Z6800 u4 4) u68 68) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4098 u76 76),(R Z7829 u104 104),(R u65 Z434 65)⟩,⟨Z1381,(R (R Z5054 u76 76) u124 124),Z1381,Z1381⟩,⟨Z2361,Z6102,Z2361,Z2361⟩,⟨Z3199,(R (R Z6952 u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z704,(R (R (R Z4307 u22 22) u86 86) u124 124),Z704,Z704⟩,⟨Z1629,(R (R Z5324 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2541,Z6406,Z2541,Z2541⟩,⟨Z3321,(R (R Z7203 u88 88) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z864,Z4712,Z864,Z864⟩,⟨(R u102 Z1970 102),Z5603,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2764,Z6698,Z2764,Z2764⟩,⟨Z3589,(R Z7512 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z249,Z3858,Z7722,Z249⟩,⟨Z1191,(R Z4924 u76 76),Z1191,Z1191⟩,⟨Z2242,(R (R Z5955 u4 4) u68 68),Z2242,Z2242⟩,⟨(R u63 Z3023 63),(R (R (R Z6826 u4 4) u68 68) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4142,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1414,(R (R (R Z5086 u22 22) u86 86) u124 124),Z1414,Z1414⟩,⟨(R Z2397 u106 106),Z6154,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3223,Z7047,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z726 15),Z4440,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5361 u22 22) u86 86) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2574 113),(R Z6474 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3417,Z7255,Z3417,Z3417⟩⟩,⟨⟨Z949,Z4760,Z949,Z949⟩,⟨(R Z2024 u104 104),Z5693,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),(R (R Z6726 u4 4) u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3635,(R (R Z7546 u88 88) u104 104),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R (R Z7551 u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z961,Z4769,Z961,Z961⟩,⟨(R u36 Z2035 36),Z5728,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2834 127),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3866,Z7730,(R (R Z273 u22 22) u38 38)⟩,⟨Z1202,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1202,Z1202⟩,⟨Z2248,(R (R (R Z5974 u4 4) u68 68) u88 88),Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R (R Z6831 u4 4) u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4164 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1457,Z5144,Z1457,Z1457⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6174,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3228,(R Z7085 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z734 15),Z4458,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1772 36),(R (R Z5368 u22 22) u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2598 49),(R Z6482 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R Z7277 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7633 u92 92),(R u65 Z30 65)⟩,⟨Z988,(R (R Z4796 u22 22) u86 86),Z988,Z988⟩,⟨Z2109,(R (R Z5821 u106 106) u124 124),Z2109,Z2109⟩,⟨Z2874,(R (R Z6755 u4 4) u68 68),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z3985 u22 22) u86 86),Z7759,(R u79 Z328 79)⟩,⟨Z1274,(R Z4988 u76 76),Z1274,Z1274⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R Z6012 u4 4) u68 68),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3097,(R (R Z6851 u4 4) u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4263 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,(R (R Z5204 u22 22) u86 86),Z1503,Z1503⟩,⟨(R Z2502 u104 104),(R Z6302 u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3253 127),Z7125,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4628,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1830 36),(R (R Z5403 u22 22) u86 86),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2666 36),Z6550,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3495,(R Z7400 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R Z7662 u92 92),(R u65 Z71 65)⟩,⟨Z1069,(R Z4857 u124 124),Z1069,Z1069⟩,⟨Z2144,(R Z5839 u106 106),Z2144,Z2144⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z6781 u4 4) u68 68) u92 92),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z4057 u22 22) u76 76) u86 86),(R Z7801 u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5037 u76 76) u106 106),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2344,Z6063,Z2344,Z2344⟩,⟨Z3175,(R (R Z6876 u4 4) u68 68),Z3175,Z3175⟩⟩,⟨⟨Z688,(R (R Z4296 u22 22) u86 86),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5305 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6370 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R Z7156 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4682,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),(R Z5436 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2731 113),Z6658,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3551,(R (R Z7501 u88 88) u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3828,(R Z7687 u92 92),(R u65 Z221 65)⟩,⟨Z1171,(R Z4896 u124 124),Z1171,Z1171⟩,⟨Z2214,(R Z5866 u124 124),Z2214,Z2214⟩,⟨Z2965,(R (R (R Z6805 u4 4) u68 68) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4108 u76 76),Z7836,(R u65 Z450 65)⟩,⟨(R Z1392 u92 92),Z5072,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2374 u38 38),(R Z6122 u92 92),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3210,(R Z6979 u92 92),Z3210,Z3210⟩⟩,⟨⟨Z713,Z4340,Z713,Z713⟩,⟨(R Z1656 u88 88),(R (R Z5344 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2547 49),Z6434,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R Z7229 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z904 90),(R Z4734 u76 76),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1975 102),Z5628,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6713 u4 4) u68 68),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3598,(R Z7520 u88 88),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R Z7559 u88 88),(R u1 Z12 1)⟩,⟨Z967,Z4780,Z967,Z967⟩,⟨Z2039,(R Z5733 u106 106),Z2039,Z2039⟩,⟨(R u127 Z2846 127),(R (R Z6739 u4 4) u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z3875,Z7737,Z284⟩,⟨Z1235,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1235,Z1235⟩,⟨Z2252,(R (R Z5990 u4 4) u68 68),Z2252,Z2252⟩,⟨(R u127 Z3063 127),(R (R Z6835 u4 4) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4186,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R Z5173 u106 106),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6190,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7091 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4484,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R (R Z5372 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),Z6494,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,Z7296,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3721,(R Z7640 u92 92),Z35⟩,⟨(R (R Z1018 u88 88) u92 92),Z4802,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2128,(R Z5826 u124 124),Z2128,Z2128⟩,⟨Z2881,(R (R Z6759 u4 4) u68 68),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z340 79),Z3992,Z7766,(R u79 Z340 79)⟩,⟨(R u90 Z1319 90),(R Z5007 u76 76),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R Z6020 u4 4) u68 68),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3127 63),(R (R (R Z6856 u4 4) u68 68) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4269 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5209,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2509 49),Z6326,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),Z7129,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4638,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 (R Z1843 u4 4) 36),(R (R Z5407 u22 22) u86 86),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6559,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3501,(R Z7431 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R (R Z7672 u92 92) u104 104),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),Z4880,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2148,(R (R Z5845 u106 106) u124 124),Z2148,Z2148⟩,⟨(R u49 Z2930 49),(R (R (R Z6793 u4 4) u68 68) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4072 u76 76),(R Z7818 u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1341,(R (R Z5045 u76 76) u124 124),Z1341,Z1341⟩,⟨Z2349,Z6078,Z2349,Z2349⟩,⟨Z3186,(R (R Z6881 u4 4) u68 68),Z3186,Z3186⟩⟩,⟨⟨Z692,(R (R Z4300 u22 22) u86 86),Z692,Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5315 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6386 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z7162,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4696,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1957 102),Z5461,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2739 113),Z6670,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,(R (R (R Z7505 u88 88) u92 92) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3832,Z7696,(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),Z4900,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2224,Z5870,Z2224,Z2224⟩,⟨(R Z2989 u26 26),(R (R (R Z6819 u4 4) u68 68) u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z460,(R Z4120 u76 76),Z7848,Z460⟩,⟨Z1401,(R (R Z5077 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u102 Z2382 102),Z6134,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3215,(R Z6994 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z717,Z4356,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5350 u22 22) u86 86) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6454 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R Z7236 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z922,(R Z4743 u76 76),Z922,Z922⟩,⟨Z1980,(R Z5635 u106 106),Z1980,Z1980⟩,⟨(R u102 Z2787 102),(R (R (R Z6719 u4 4) u68 68) u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3615,(R Z7526 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7565 u88 88),(R u65 Z20 65)⟩,⟨Z972,(R (R Z4784 u22 22) u86 86),Z972,Z972⟩,⟨(R u36 Z2049 36),Z5747,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2852 127),(R (R Z6746 u4 4) u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3880,Z7747,(R Z294 u86 86)⟩,⟨(R Z1260 u26 26),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2256 36),(R (R Z5996 u4 4) u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3086,(R (R Z6839 u4 4) u68 68),Z3086,Z3086⟩⟩,⟨⟨Z569,(R (R Z4191 u22 22) u86 86),Z569,Z569⟩,⟨Z1482,(R (R Z5193 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2476,(R Z6206 u104 104),Z2476,Z2476⟩,⟨(R u63 Z3239 63),Z7106,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4500,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R (R Z5394 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6519,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R Z7333 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R (R Z7645 u92 92) u104 104),(R u1 Z43 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),Z4833,(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨(R Z2134 u106 106),Z5831,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2885,(R (R Z6763 u4 4) u68 68),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z346 79),Z4020,Z7775,(R u79 Z346 79)⟩,⟨(R u90 Z1323 90),(R (R Z5029 u76 76) u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2313,Z6031,Z2313,Z2313⟩,⟨(R u127 Z3152 127),(R (R (R Z6863 u4 4) u68 68) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4284 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R Z5245 u124 124),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),Z6339,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7133,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z765 15),(R Z4652 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),(R (R Z5411 u22 22) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6583,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3517,(R Z7469 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3810,(R Z7679 u92 92),(R Z139 u68 68)⟩,⟨Z1135,(R Z4884 u106 106),Z1135,Z1135⟩,⟨Z2152,Z5854,Z2152,Z2152⟩,⟨(R u113 Z2946 113),(R (R (R Z6797 u4 4) u68 68) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4090 u76 76),(R Z7825 u104 104),(R u1 Z415 1)⟩,⟨Z1356,(R Z5050 u76 76),Z1356,Z1356⟩,⟨Z2355,Z6091,Z2355,Z2355⟩,⟨Z3196,Z6898,Z3196,Z3196⟩⟩,⟨⟨Z696,(R (R Z4304 u22 22) u86 86),Z696,Z696⟩,⟨Z1606,(R (R Z5321 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R Z6395 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),Z7169,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4702 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1967 102),Z5597,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2750,Z6690,Z2750,Z2750⟩,⟨Z3575,(R (R Z7509 u88 88) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3848,(R Z7716 u104 104),(R u65 Z239 65)⟩,⟨Z1188,(R Z4910 u76 76),Z1188,Z1188⟩,⟨Z2238,Z5931,Z2238,Z2238⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R (R Z6823 u4 4) u68 68) u92 92),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4128 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1411,(R (R Z5083 u22 22) u86 86),Z1411,Z1411⟩,⟨(R u102 Z2389 102),Z6147,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3220,Z7027,Z3220,Z3220⟩⟩,⟨⟨Z721,Z4368,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),(R Z6470 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3397,Z7247,Z3397,Z3397⟩⟩,⟨⟨Z940,(R (R Z4749 u76 76) u124 124),Z940,Z940⟩,⟨Z2015,(R Z5648 u124 124),Z2015,Z2015⟩,⟨(R u102 Z2796 102),(R (R Z6723 u4 4) u68 68),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3619,(R (R Z7539 u88 88) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,Z7596,(R u65 Z24 65)⟩,⟨Z979,(R (R Z4791 u22 22) u86 86),Z979,Z979⟩,⟨Z2084,(R Z5817 u106 106),Z2084,Z2084⟩,⟨Z2863,(R (R Z6751 u4 4) u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u15 Z308 15),Z3884,(R Z7753 u104 104),(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),(R Z4983 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2260 36),(R (R (R Z6003 u4 4) u68 68) u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3093,(R (R Z6846 u4 4) u68 68),Z3093,Z3093⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4255 u22 22) u86 86),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1496,(R (R Z5200 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2492,Z6226,Z2492,Z2492⟩,⟨(R u127 Z3248 127),(R Z7115 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4512,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1823 36),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2655 36),Z6535,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3488,(R Z7341 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,(R Z7649 u92 92),(R u65 Z67 65)⟩,⟨(R Z1046 u22 22),(R Z4852 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2140,(R Z5835 u124 124),Z2140,Z2140⟩,⟨(R Z2907 u88 88),(R (R Z6774 u4 4) u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z375 u4 4),Z4034,Z7788,(R Z375 u4 4)⟩,⟨(R u90 Z1333 90),(R Z5033 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2338,Z6050,Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R (R (R Z6867 u4 4) u68 68) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1539 90),Z5288,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2525 113),(R (R Z6354 u88 88) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z7146,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4668 u106 106) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2706 49),Z6611,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7490 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3817,(R Z7683 u92 92),(R u1 Z201 1)⟩,⟨Z1154,(R Z4888 u106 106),Z1154,Z1154⟩,⟨Z2156,(R Z5858 u124 124),Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R (R (R Z6801 u4 4) u68 68) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4100 u76 76),(R Z7831 u104 104),(R u65 Z437 65)⟩,⟨Z1382,(R (R Z5057 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2364,Z6110,Z2364,Z2364⟩,⟨Z3200,(R Z6954 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z705,(R (R (R Z4308 u22 22) u86 86) u124 124),Z705,Z705⟩,⟨Z1630,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1630,Z1630⟩,⟨(R u49 Z2542 49),Z6410,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R Z7204 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4714 u124 124),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5604,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2774 u38 38),Z6703,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3591,(R (R Z7515 u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z258,Z3860,Z7723,Z258⟩,⟨Z1192,(R Z4926 u76 76),Z1192,Z1192⟩,⟨(R u36 Z2244 36),(R (R Z5959 u4 4) u68 68),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3024 63),(R (R (R Z6827 u4 4) u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4144,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1418 u26 26),(R (R Z5087 u22 22) u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2401,Z6158,Z2401,Z2401⟩,⟨Z3224,Z7049,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z727 15),(R Z4444 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5362 u22 22) u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2575 113),(R Z6476 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,Z7256,Z3418,Z3418⟩⟩,⟨⟨Z950,(R Z4761 u106 106),Z950,Z950⟩,⟨(R Z2025 u104 104),Z5699,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6727 u4 4) u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,(R (R Z7547 u88 88) u104 104),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R Z7556 u88 88),(R u1 Z5 1)⟩,⟨Z964,Z4771,Z964,Z964⟩,⟨(R u36 Z2036 36),Z5729,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2837 127),(R (R (R Z6736 u4 4) u68 68) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,Z3868,Z7732,Z275⟩,⟨(R Z1203 u22 22),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2249,(R (R (R Z5981 u4 4) u68 68) u92 92),Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R (R (R Z6832 u4 4) u68 68) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4170,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,Z5167,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6178 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3229,(R (R Z7088 u88 88) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z735 15),Z4460,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,(R (R Z5369 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2610 49),(R Z6483 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,Z7279,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R Z7637 u92 92),(R u65 Z31 65)⟩,⟨(R Z994 u4 4),(R (R (R Z4797 u22 22) u86 86) u124 124),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨Z2121,(R Z5822 u106 106),Z2121,Z2121⟩,⟨Z2875,(R (R Z6756 u4 4) u68 68),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3986 u22 22) u86 86),Z7760,(R u79 Z331 79)⟩,⟨Z1277,(R (R Z4989 u76 76) u124 124),Z1277,Z1277⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z6015 u4 4) u68 68),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3124,(R (R Z6853 u4 4) u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4264 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,(R (R Z5205 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2503,Z6306,Z2503,Z2503⟩,⟨(R u127 Z3254 127),Z7126,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨(R u36 Z1832 36),(R (R Z5404 u22 22) u86 86),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2667 36),Z6551,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3496,(R (R Z7404 u88 88) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R (R Z7668 u92 92) u104 104),Z88⟩,⟨(R Z1070 u86 86),(R Z4876 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2145,(R (R Z5841 u106 106) u124 124),Z2145,Z2145⟩,⟨Z2912,(R (R Z6782 u4 4) u68 68),Z2912,Z2912⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7802 u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R (R Z5040 u76 76) u106 106) u124 124),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2345,Z6066,Z2345,Z2345⟩,⟨Z3177,(R (R Z6877 u4 4) u68 68),Z3177,Z3177⟩⟩,⟨⟨Z689,(R (R Z4297 u22 22) u86 86),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5307,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6371 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z7157 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4684,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,Z5440,Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z6659,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R (R Z7502 u88 88) u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3829,(R Z7690 u104 104),(R u65 Z225 65)⟩,⟨Z1174,Z4897,Z1174,Z1174⟩,⟨Z2217,Z5867,Z2217,Z2217⟩,⟨Z2966,(R (R (R Z6806 u4 4) u68 68) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),(R Z4110 u76 76),Z7839,(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5073 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u102 Z2376 102),Z6126,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3211,(R Z6985 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z714,(R Z4344 u106 106),Z714,Z714⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R (R Z5345 u22 22) u86 86) u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2548 49),Z6439,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R (R Z7231 u92 92) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z905 90),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5629,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6714 u4 4) u68 68),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3602,(R Z7521 u88 88),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3668,(R Z7560 u88 88),(R u1 Z14 1)⟩,⟨Z969,Z4781,Z969,Z969⟩,⟨Z2040,Z5738,Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R (R Z6740 u4 4) u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3876,Z7740,(R u102 Z286 102)⟩,⟨Z1248,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1248,Z1248⟩,⟨(R u36 Z2253 36),(R (R Z5991 u4 4) u68 68),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3068 u124 124),(R (R Z6836 u4 4) u68 68),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4188,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5178,Z1478,Z1478⟩,⟨Z2454,Z6194,Z2454,Z2454⟩,⟨(R u63 Z3235 63),(R Z7093 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4486 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6506 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3455,(R Z7309 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R Z7641 u92 92),(R u1 Z40 1)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4810,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z2130 u106 106),Z5827,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2882,(R (R Z6760 u4 4) u68 68),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z341 79),Z4000,Z7767,(R u79 Z341 79)⟩,⟨(R u90 Z1320 90),(R Z5008 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2295,(R (R Z6023 u4 4) u68 68),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z6858 u4 4) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4270 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1527 90),Z5211,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2510 49),Z6331,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z7130 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4640,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 (R Z1844 u4 4) 36),(R (R Z5408 u22 22) u86 86),(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R Z2695 u124 124),Z6562,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3503,Z7439,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7674 u92 92),(R u65 Z128 65)⟩,⟨Z1075,(R Z4881 u124 124),Z1075,Z1075⟩,⟨Z2149,(R Z5846 u106 106),Z2149,Z2149⟩,⟨(R u49 Z2932 49),(R (R (R (R Z6794 u4 4) u68 68) u88 88) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,(R Z4074 u76 76),(R Z7822 u104 104),Z406⟩,⟨Z1343,(R Z5047 u76 76),Z1343,Z1343⟩,⟨Z2351,Z6082,Z2351,Z2351⟩,⟨Z3188,(R Z6887 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z693,(R (R Z4301 u22 22) u86 86),Z693,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5316 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6387 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),Z7163,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4697,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1958 102),Z5502,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2743 113),Z6675,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,(R (R Z7506 u88 88) u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3842,(R Z7712 u104 104),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),(R Z4901 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2235,(R Z5872 u124 124),Z2235,Z2235⟩,⟨(R Z2990 u26 26),(R (R (R Z6820 u4 4) u68 68) u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z463,(R (R Z4125 u22 22) u86 86),Z7852,Z463⟩,⟨Z1402,(R (R Z5080 u22 22) u86 86),Z1402,Z1402⟩,⟨(R u102 Z2383 102),Z6138,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3216,(R Z7017 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z718,Z4357,Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5351 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),(R Z6455 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3392,(R Z7237 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z935,(R (R Z4744 u76 76) u106 106),Z935,Z935⟩,⟨Z1989,Z5644,Z1989,Z1989⟩,⟨Z2790,(R (R Z6720 u4 4) u68 68),Z2790,Z2790⟩,⟨Z3616,(R Z7527 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R Z7566 u88 88),(R u65 Z21 65)⟩,⟨Z974,(R (R Z4786 u22 22) u86 86),Z974,Z974⟩,⟨Z2050,(R Z5748 u124 124),Z2050,Z2050⟩,⟨Z2855,(R (R Z6747 u4 4) u68 68),Z2855,Z2855⟩⟩,⟨⟨Z300,Z3881,(R Z7749 u104 104),Z300⟩,⟨(R u90 Z1262 90),(R Z4955 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2257 36),(R (R Z5999 u4 4) u68 68),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3087,(R (R (R Z6841 u4 4) u68 68) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z581,(R (R Z4192 u22 22) u86 86),Z581,Z581⟩,⟨Z1491,(R (R Z5195 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2477,Z6210,Z2477,Z2477⟩,⟨(R u63 Z3241 63),(R Z7108 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4502,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1819 36),(R (R (R Z5395 u22 22) u86 86) u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2635 113),Z6522,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z7334 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7646 u92 92),(R u1 Z44 1)⟩,⟨Z1023,Z4835,Z1023,Z1023⟩,⟨Z2137,Z5832,Z2137,Z2137⟩,⟨Z2886,(R (R (R Z6765 u4 4) u68 68) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z353,(R Z4024 u106 106),(R Z7781 u104 104),Z353⟩,⟨(R u90 Z1324 90),(R Z5030 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R (R (R Z6864 u4 4) u68 68) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4285 u22 22) u86 86) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),Z5263,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),Z6342,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z7136,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4654 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),(R (R Z5412 u22 22) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6587,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3522,Z7478,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z194,Z3813,(R Z7680 u92 92),Z194⟩,⟨Z1141,(R Z4885 u106 106),Z1141,Z1141⟩,⟨Z2153,(R Z5855 u124 124),Z2153,Z2153⟩,⟨(R u113 Z2947 113),(R (R (R Z6798 u4 4) u68 68) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4092 u76 76),(R Z7826 u104 104),(R u1 Z423 1)⟩,⟨Z1364,(R Z5051 u76 76),Z1364,Z1364⟩,⟨Z2358,Z6094,Z2358,Z2358⟩,⟨Z3197,(R (R Z6947 u88 88) u92 92),Z3197,Z3197⟩⟩,⟨⟨Z697,(R (R (R Z4305 u22 22) u86 86) u124 124),Z697,Z697⟩,⟨Z1617,(R (R Z5322 u22 22) u86 86),Z1617,Z1617⟩,⟨(R u113 Z2538 113),(R Z6398 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u124 124),Z7170,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4708,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1968 102),Z5600,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2753,Z6691,Z2753,Z2753⟩,⟨Z3578,(R (R Z7510 u88 88) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z244,Z3849,(R Z7717 u104 104),Z244⟩,⟨Z1189,(R Z4917 u76 76),Z1189,Z1189⟩,⟨Z2240,Z5943,Z2240,Z2240⟩,⟨Z3018,(R (R (R Z6824 u4 4) u68 68) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z484 u26 26),Z4138,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1412,(R (R Z5084 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2390,Z6150,Z2390,Z2390⟩,⟨Z3221,Z7031,Z3221,Z3221⟩⟩,⟨⟨Z722,Z4422,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5359 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6471 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,Z7251,Z3399,Z3399⟩⟩,⟨⟨Z941,Z4751,Z941,Z941⟩,⟨Z2016,(R Z5650 u124 124),Z2016,Z2016⟩,⟨(R Z2801 u86 86),(R (R (R Z6724 u4 4) u68 68) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3620,(R Z7541 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,Z7622,(R u65 Z25 65)⟩,⟨Z981,(R (R (R Z4792 u22 22) u86 86) u106 106),Z981,Z981⟩,⟨Z2104,(R Z5818 u106 106),Z2104,Z2104⟩,⟨Z2870,(R (R (R Z6752 u4 4) u68 68) u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z309 15),Z3885,Z7754,(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),(R (R Z4984 u76 76) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2261,(R (R (R Z6004 u4 4) u68 68) u104 104),Z2261,Z2261⟩,⟨Z3094,(R (R Z6847 u4 4) u68 68),Z3094,Z3094⟩⟩,⟨⟨(R Z590 u4 4),(R (R Z4256 u22 22) u86 86),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1497,(R (R (R Z5201 u22 22) u86 86) u106 106),Z1497,Z1497⟩,⟨Z2493,Z6230,Z2493,Z2493⟩,⟨(R u127 Z3249 127),(R Z7117 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4534,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1824 36),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2661 36),Z6539,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3489,(R Z7342 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7651 u92 92),(R u65 Z68 65)⟩,⟨(R Z1048 u22 22),Z4854,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2141,Z5836,Z2141,Z2141⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6776 u4 4) u68 68),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z378 u4 4),Z4038,Z7790,(R Z378 u4 4)⟩,⟨(R u90 Z1334 90),(R (R Z5034 u76 76) u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2340,(R Z6054 u92 92),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R (R (R Z6868 u4 4) u68 68) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R (R Z4290 u22 22) u86 86),Z671,Z671⟩,⟨Z1542,Z5289,Z1542,Z1542⟩,⟨(R u113 Z2526 113),(R Z6358 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z7152 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4676,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1900 102),(R (R Z5416 u22 22) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2707 49),Z6614,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3545,(R (R Z7494 u88 88) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3823,(R Z7684 u92 92),(R u1 Z206 1)⟩,⟨Z1155,Z4889,Z1155,Z1155⟩,⟨Z2159,Z5859,Z2159,Z2159⟩,⟨(R u113 Z2956 113),(R (R (R Z6802 u4 4) u68 68) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4102 u76 76),(R Z7832 u104 104),(R u65 Z440 65)⟩,⟨(R Z1388 u92 92),(R Z5066 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2367,(R Z6114 u88 88),Z2367,Z2367⟩,⟨Z3201,(R Z6955 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z708,(R (R Z4310 u22 22) u86 86),Z708,Z708⟩,⟨Z1631,(R (R Z5326 u22 22) u86 86),Z1631,Z1631⟩,⟨(R u49 Z2543 49),Z6411,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z7208 u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4720,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5605,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2775 u22 22),Z6705,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3593,(R Z7517 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z3861,Z7727,(R (R Z270 u22 22) u38 38)⟩,⟨Z1199,(R (R Z4935 u76 76) u124 124),Z1199,Z1199⟩,⟨Z2245,(R (R Z5963 u4 4) u68 68),Z2245,Z2245⟩,⟨(R u63 Z3025 63),(R (R (R Z6828 u4 4) u68 68) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,⟨Z1447,Z5115,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6159,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,Z7081,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z730 15),Z4450,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,(R (R Z5365 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2576 113),(R Z6478 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3420,(R Z7273 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z951,Z4763,Z951,Z951⟩,⟨(R Z2027 u104 104),(R Z5725 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6728 u4 4) u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,(R (R Z7548 u88 88) u104 104),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R Z7557 u88 88),(R u1 Z6 1)⟩,⟨Z965,Z4773,Z965,Z965⟩,⟨(R u36 Z2037 36),(R Z5730 u124 124),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2840 127),(R (R Z6737 u4 4) u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3873,Z7735,(R u102 Z277 102)⟩,⟨(R Z1204 u22 22),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u36 Z2250 36),(R (R (R Z5982 u4 4) u68 68) u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3061 127),(R (R Z6833 u4 4) u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4172,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,Z5169,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6182,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7089 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4468,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1808,(R (R Z5370 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2621 113),(R Z6486 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,Z7290,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R Z7638 u92 92),(R u65 Z32 65)⟩,⟨Z1000,(R (R Z4798 u22 22) u86 86),Z1000,Z1000⟩,⟨Z2122,Z5823,Z2122,Z2122⟩,⟨Z2878,(R (R (R Z6757 u4 4) u68 68) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z3987 u22 22) u86 86),Z7762,(R u79 Z334 79)⟩,⟨Z1280,(R Z4997 u76 76),Z1280,Z1280⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R Z6018 u4 4) u68 68),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3125 63),(R (R Z6854 u4 4) u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4266 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R (R Z5206 u22 22) u86 86) u124 124),Z1510,Z1510⟩,⟨(R Z2504 u104 104),Z6310,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3256 127),Z7127,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4634,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1835 36),(R (R Z5405 u22 22) u86 86),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2680,Z6554,Z2680,Z2680⟩,⟨Z3498,Z7412,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R (R Z7669 u92 92) u104 104),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),Z4878,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2146,(R Z5843 u106 106),Z2146,Z2146⟩,⟨(R u49 Z2920 49),(R (R (R Z6786 u4 4) u68 68) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z4059 u22 22) u76 76) u86 86),Z7804,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1339 90),(R Z5042 u76 76),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2347,Z6067,Z2347,Z2347⟩,⟨Z3182,(R (R Z6879 u4 4) u68 68),Z3182,Z3182⟩⟩,⟨⟨Z690,(R (R Z4298 u22 22) u86 86),Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5309,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z7158,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4686 u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1955 102),Z5451,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2733 113),Z6663,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3555,(R (R Z7503 u88 88) u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3830,Z7693,(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z4898,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2218,(R Z5868 u124 124),Z2218,Z2218⟩,⟨Z2976,(R (R Z6817 u4 4) u68 68),Z2976,Z2976⟩⟩,⟨⟨Z455,(R (R Z4114 u76 76) u124 124),Z7845,Z455⟩,⟨Z1399,(R (R Z5075 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2377,Z6130,Z2377,Z2377⟩,⟨Z3212,Z6987,Z3212,Z3212⟩⟩,⟨⟨Z715,Z4350,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5348 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6446,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,(R Z7233 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R Z913 u86 86),(R Z4738 u76 76),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1977,(R Z5630 u124 124),Z1977,Z1977⟩,⟨Z2781,(R (R Z6716 u4 4) u68 68),Z2781,Z2781⟩,⟨Z3613,(R (R Z7524 u88 88) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R Z7562 u88 88),(R u1 Z18 1)⟩,⟨Z970,(R Z4782 u124 124),Z970,Z970⟩,⟨(R u36 Z2047 36),(R Z5745 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2849 127),(R (R (R Z6741 u4 4) u68 68) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3878,Z7742,(R u102 Z288 102)⟩,⟨(R Z1256 u26 26),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2254,(R (R Z5994 u4 4) u68 68),Z2254,Z2254⟩,⟨Z3075,(R (R Z6837 u4 4) u68 68),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4189 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,(R Z5185 u124 124),Z1480,Z1480⟩,⟨Z2465,Z6198,Z2465,Z2465⟩,⟨(R u63 Z3237 63),(R Z7094 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4494,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R (R Z5392 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2632 113),Z6510,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R (R Z7313 u88 88) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R Z7642 u92 92),(R u1 Z41 1)⟩,⟨(R (R Z1020 u68 68) u92 92),Z4827,(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨(R Z2131 u106 106),Z5829,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2883,(R (R Z6761 u4 4) u68 68),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z343 79),Z4004,Z7768,(R u79 Z343 79)⟩,⟨(R u90 Z1321 90),(R Z5009 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2300,(R (R Z6027 u4 4) u68 68),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R (R Z6859 u4 4) u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4271 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1529,Z5219,Z1529,Z1529⟩,⟨(R u49 Z2511 49),Z6334,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),Z7131,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4642 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R Z5409 u22 22) u86 86),Z1871,Z1871⟩,⟨(R Z2696 u100 100),Z6563,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3505,Z7449,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R Z7677 u92 92),(R u65 Z129 65)⟩,⟨Z1129,Z4882,Z1129,Z1129⟩,⟨Z2150,(R Z5847 u106 106),Z2150,Z2150⟩,⟨(R u113 Z2940 113),(R (R (R Z6795 u4 4) u68 68) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4076 u76 76),(R Z7823 u104 104),(R u1 Z411 1)⟩,⟨Z1345,(R Z5048 u76 76),Z1345,Z1345⟩,⟨Z2352,Z6083,Z2352,Z2352⟩,⟨Z3194,(R Z6894 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z694,(R (R Z4302 u22 22) u86 86),Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5319 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6390 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z7166,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4699,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1959 102),Z5587,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2744 113),Z6679,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,(R (R Z7507 u88 88) u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3845,(R Z7714 u104 104),(R u65 Z237 65)⟩,⟨Z1181,Z4902,Z1181,Z1181⟩,⟨Z2236,Z5903,Z2236,Z2236⟩,⟨(R u90 Z2998 90),(R (R (R Z6821 u4 4) u68 68) u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z470,(R (R Z4126 u22 22) u86 86),Z470,Z470⟩,⟨Z1403,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1403,Z1403⟩,⟨Z2384,(R Z6142 u104 104),Z2384,Z2384⟩,⟨Z3217,(R Z7018 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z719,Z4359,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5352 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z6466 u92 92) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3394,(R Z7241 u104 104),Z3394,Z3394⟩⟩,⟨⟨Z937,(R Z4746 u76 76),Z937,Z937⟩,⟨Z2001,(R Z5645 u124 124),Z2001,Z2001⟩,⟨(R u102 Z2791 102),(R (R Z6721 u4 4) u68 68),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3617,(R Z7529 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7573 u92 92),(R u65 Z22 65)⟩,⟨Z975,(R (R Z4787 u22 22) u86 86),Z975,Z975⟩,⟨(R Z2054 u38 38),Z5749,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2859,(R (R Z6748 u4 4) u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z302 15),Z3882,(R Z7750 u104 104),(R u15 Z302 15)⟩,⟨(R u90 Z1264 90),(R Z4963 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2258,(R (R (R Z6001 u4 4) u68 68) u104 104),Z2258,Z2258⟩,⟨Z3091,(R (R Z6843 u4 4) u68 68),Z3091,Z3091⟩⟩,⟨⟨(R Z587 u4 4),(R (R Z4253 u22 22) u86 86),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1494,(R (R Z5196 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2478,Z6218,Z2478,Z2478⟩,⟨(R u63 Z3242 63),(R Z7112 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4504,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1820 36),(R (R Z5396 u22 22) u86 86),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2636 113),Z6526,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R (R Z7336 u92 92) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R Z7647 u92 92),(R u1 Z45 1)⟩,⟨Z1037,(R Z4836 u124 124),Z1037,Z1037⟩,⟨Z2138,(R Z5833 u124 124),Z2138,Z2138⟩,⟨Z2896,(R (R (R Z6767 u4 4) u68 68) u92 92),Z2896,Z2896⟩⟩,⟨⟨Z356,Z4028,Z7782,Z356⟩,⟨(R u90 Z1331 90),(R Z5031 u76 76),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2319,Z6042,Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R (R (R Z6865 u4 4) u68 68) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,Z5265,Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6346,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z7139,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4660 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5413 u22 22) u86 86) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2700,Z6591,Z2700,Z2700⟩,⟨Z3524,Z7485,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3814,(R Z7681 u92 92),(R u1 Z195 1)⟩,⟨Z1142,(R Z4886 u106 106),Z1142,Z1142⟩,⟨Z2154,Z5856,Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R (R (R (R Z6799 u4 4) u68 68) u88 88) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4096 u76 76) u106 106),(R Z7828 u104 104),(R u1 Z426 1)⟩,⟨Z1366,(R (R Z5052 u76 76) u124 124),Z1366,Z1366⟩,⟨Z2360,Z6098,Z2360,Z2360⟩,⟨Z3198,(R Z6948 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z702,(R (R (R Z4306 u22 22) u86 86) u124 124),Z702,Z702⟩,⟨Z1623,(R (R Z5323 u22 22) u86 86),Z1623,Z1623⟩,⟨(R u113 Z2540 113),(R Z6402 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z7181 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4710,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1969 102),(R Z5601 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2755,Z6694,Z2755,Z2755⟩,⟨Z3585,(R (R Z7511 u88 88) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z7721,Z247⟩,⟨Z1190,(R (R (R Z4921 u22 22) u76 76) u86 86),Z1190,Z1190⟩,⟨Z2241,(R (R Z5954 u4 4) u68 68),Z2241,Z2241⟩,⟨(R u63 Z3019 63),(R (R (R Z6825 u4 4) u68 68) u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4140,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1413,(R (R Z5085 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u102 Z2394 102),Z6151,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3222,Z7043,Z3222,Z3222⟩⟩,⟨⟨Z723,Z4428,Z723,Z723⟩,⟨Z1712,(R (R Z5360 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R Z6473 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,Z7253,Z3412,Z3412⟩⟩,⟨⟨Z948,(R (R Z4752 u22 22) u86 86),Z948,Z948⟩,⟨Z2022,(R Z5688 u106 106),Z2022,Z2022⟩,⟨Z2806,(R (R Z6725 u4 4) u68 68),Z2806,Z2806⟩,⟨Z3632,(R Z7543 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,Z7629,(R u65 Z26 65)⟩,⟨Z983,(R (R Z4794 u22 22) u86 86),Z983,Z983⟩,⟨Z2107,(R Z5819 u106 106),Z2107,Z2107⟩,⟨Z2871,(R (R Z6753 u4 4) u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z314 15),Z3886,Z7755,(R u15 Z314 15)⟩,⟨(R u90 Z1271 90),(R Z4986 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u36 Z2262 36),(R (R Z6007 u4 4) u68 68),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3095,(R (R (R Z6849 u4 4) u68 68) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R Z591 u4 4),(R (R Z4261 u22 22) u86 86),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1499,(R (R Z5202 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2496,(R Z6294 u88 88),Z2496,Z2496⟩,⟨(R u127 Z3250 127),(R Z7121 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4622 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1826 36),(R (R (R (R Z5401 u22 22) u86 86) u106 106) u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2664 36),Z6546,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3491,(R Z7380 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R (R Z7653 u92 92) u104 104),(R u65 Z69 65)⟩,⟨Z1063,Z4855,Z1063,Z1063⟩,⟨Z2142,(R Z5837 u124 124),Z2142,Z2142⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6777 u4 4) u68 68),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z379 u4 4),Z4048,Z7793,(R Z379 u4 4)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5035 u76 76),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2342,Z6058,Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R (R Z6874 u4 4) u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z676,(R (R Z4292 u22 22) u86 86),Z676,Z676⟩,⟨(R u90 Z1545 90),(R Z5294 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2527 113),(R Z6359 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z7153 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4678,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2719 49),Z6619,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3546,(R Z7496 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3826,(R Z7685 u92 92),(R u1 Z212 1)⟩,⟨Z1167,Z4890,Z1167,Z1167⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R (R (R Z6803 u4 4) u68 68) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4104 u76 76),Z7833,(R u65 Z441 65)⟩,⟨(R Z1389 u92 92),Z5069,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2369 u38 38),(R Z6115 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3208,(R Z6956 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z710,(R (R Z4312 u22 22) u86 86),Z710,Z710⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5340 u22 22) u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2544 49),Z6426,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z7210 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z887 u22 22),(R Z4722 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5606 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6706,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3595,(R Z7518 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z3863,Z7728,(R (R Z271 u22 22) u38 38)⟩,⟨Z1200,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1200,Z1200⟩,⟨Z2246,(R (R Z5966 u4 4) u68 68),Z2246,Z2246⟩,⟨(R u63 Z3036 63),(R (R Z6829 u4 4) u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4160,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,Z5122,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6162,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,(R (R Z7083 u88 88) u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2577 113),(R Z6479 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3432,(R Z7275 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z952,Z4767,Z952,Z952⟩,⟨(R Z2028 u104 104),Z5726,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z6730 u4 4) u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3641,(R (R Z7549 u88 88) u104 104),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32153 ok32153)
