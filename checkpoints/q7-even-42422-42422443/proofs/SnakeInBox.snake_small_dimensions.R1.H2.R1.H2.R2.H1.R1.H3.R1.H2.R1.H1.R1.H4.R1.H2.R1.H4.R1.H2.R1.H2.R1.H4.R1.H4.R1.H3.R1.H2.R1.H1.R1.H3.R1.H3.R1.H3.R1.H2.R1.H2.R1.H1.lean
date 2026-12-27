import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s19479 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105013293023252) (lf 90119) (lf 90119)) (node (lf 12550856883) (lf 7674692288364302270476) (lf 12550856883) (lf 12550856883)) (lf 16175145191) (lf 3162443)) (node (node (lf 1187857) (lf 105015306289202) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 90163711967268) (lf 16980091067) (lf 16980091067)) (lf 1153054011731837136) (lf 95667175669776)) (node (node (lf 1946378259) (lf 990907373118521426) (lf 1946378259) (lf 1946378259)) (node (lf 892941) (lf 936859778536783920) (lf 892941) (lf 892941)) (lf 8389615675) (lf 136352327729216)) (node (node (lf 10805813393) (lf 114354578456584) (lf 10805813393) (lf 10805813393)) (node (lf 1794139) (lf 8707800062571324244042) (lf 1794139) (lf 1794139)) (lf 8657969217) (lf 6375735304))) (node (node (node (lf 2617319431) (lf 891817740586237988) (lf 2617319431) (lf 2617319431)) (node (lf 16443220117) (lf 8707800028486463782924) (lf 16443220117) (lf 16443220117)) (lf 16846250187) (lf 3539287)) (node (node (lf 5570453523) (lf 134153237332024) (lf 5570453523) (lf 5570453523)) (node (lf 35738222010417) (lf 8560136017098110894116) (lf 35738222010417) (lf 35738222010417)) (lf 9224480056519836713138) (lf 95667712540696)) (node (node (lf 33537050976269) (lf 738667307118723080) (lf 33537050976269) (lf 33537050976269)) (node (lf 8781650092016033906830) (lf 8707809056576439468082) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727329235005) (lf 7084387489496965791790)) (node (node (lf 1324114368627269638) (lf 936859778536783880) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 68725718605853) (lf 8707854110164899299410) (lf 68725718605853) (lf 68725718605853)) (lf 3277077) (lf 114355585286152))) (node (node (node (lf 10403029131) (lf 105014500982822) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974220161190) (lf 1098959680723877908) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1957999) (lf 3457393)) (node (node (lf 10537312403) (lf 936857580520210502) (lf 10537312403) (lf 10537312403)) (node (lf 117661570228358) (lf 9002947946860493013028) (lf 117661570228358) (lf 117661570228358)) (lf 16980549861) (lf 95667980976156)) (node (node (lf 6936696433977169445004) (lf 909808493555515400) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1522266157846519826) (lf 1062963868517138488) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 9445872513900345131196) (lf 9150512907644345892928)) (node (node (lf 1900708) (lf 1099008059235991560) (lf 1900708) (lf 1900708)) (lf 194621209395302) (lf 3227941) (lf 134155384815624))) (node (node (node (lf 85771571798154) (lf 1098983323848310826) (lf 85771571798154) (lf 85771571798154)) (node (lf 103916399583387) (lf 8117459186528457113620) (lf 103916399583387) (lf 103916399583387)) (lf 62129722499121) (lf 3219847)) (node (node (lf 12282175639) (lf 945866978798223434) (lf 12282175639) (lf 12282175639)) (node (lf 119860593516682) (lf 8560199070791429079082) (lf 119860593516682) (lf 119860593516682)) (lf 2039929) (lf 136351119769646)) (node (node (lf 1269911) (lf 1062940778772611080) (lf 1269911) (lf 1269911)) (node (lf 2007189) (lf 8560199086184591867974) (lf 2007189) (lf 2007189)) (lf 2105535) (lf 105012756471820)) (node (node (lf 131403384971431) (lf 76969572433932) (lf 131403384971431) (lf 131403384971431)) (lf 7047274535) (lf 3473719) (lf 936825694683004940)))) (node (node (node (node (lf 1106053) (lf 1004411578487455764) (lf 1106053) (lf 1106053)) (node (lf 16308986035) (lf 8117459182130410602508) (lf 16308986035) (lf 16308986035)) (lf 16712016101) (lf 3440975)) (node (node (lf 44533509398537) (lf 105015977410616) (lf 44533509398537) (lf 44533509398537)) (node (lf 139101174472861) (lf 1062939679261065252) (lf 139101174472861) (lf 139101174472861)) (lf 8255348851) (lf 113259361976336)) (node (node (lf 10537361555) (lf 1044956066809110620) (lf 10537361555) (lf 10537361555)) (node (lf 114912858300615) (lf 990906273405468720) (lf 114912858300615) (lf 114912858300615)) (lf 16980599003) (lf 136353267253326)) (node (node (lf 12953329809) (lf 134148203675656) (lf 12953329809) (lf 12953329809)) (node (lf 138003542139083) (lf 8707809069770579001418) (lf 138003542139083) (lf 138003542139083)) (lf 17249018097) (lf 122607492284424))) (node (node (node (lf 13355835527) (lf 909817291058266148) (lf 13355835527) (lf 13355835527)) (node (lf 134153036513428) (lf 8707854071681992327180) (lf 134153036513428) (lf 134153036513428)) (lf 1941613) (lf 3318163)) (node (node (lf 14161207443) (lf 936852082962071612) (lf 14161207443) (lf 14161207443)) (node (lf 96718788228421268019740704) (lf 7748524313849688014884) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 204517485248629) (lf 131951596797976)) (node (node (lf 85837127663781805736280076) (lf 76969572139016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7583965263) (lf 990895278289027128) (lf 7583965263) (lf 7583965263)) (lf 139105067245805) (lf 8043618185729653817398)) (node (node (lf 15503581351) (lf 1062960569982205960) (lf 15503581351) (lf 15503581351)) (lf 139103053766813) (lf 3522841) (lf 122609640030216))) (node (node (node (lf 13624270987) (lf 105014769352746) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023607) (lf 936830091722686484) (lf 66524816023607) (lf 66524816023607)) (lf 16175194343) (lf 3178869)) (node (node (lf 10268876933) (lf 990900776048754758) (lf 10268876933) (lf 10268876933)) (node (lf 663623) (lf 7674755353052736733222) (lf 663623) (lf 663623)) (lf 8121147447) (lf 7084333436405832597532)) (node (node (lf 8117414155484147122316) (lf 1098959680723648520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14698602707) (lf 7453376421863937851452) (lf 14698602707) (lf 14698602707)) (lf 9445872510601273245884) (lf 138551351017536)) (node (node (lf 102816082649227) (lf 7453151215494289850380) (lf 102816082649227) (lf 102816082649227)) (lf 1925351) (lf 3162407) (lf 738667311078342668))) (node (node (node (lf 5301739535) (lf 108864469516336) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029082) (lf 8117477200926966628372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 111225898279995991730552880) (lf 3506557)) (node (node (lf 12282159239) (lf 1044946171204460618) (lf 12282159239) (lf 12282159239)) (node (lf 7315529803) (lf 8707800044979138199594) (lf 7315529803) (lf 7315529803)) (lf 13872528070710259515448) (lf 1490998)) (node (node (lf 1237135) (lf 3758489608) (lf 1237135) (lf 1237135)) (node (lf 12618104422856248573974) (lf 8707800060372300988486) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023663) (lf 76972189384712)) (node (node (lf 1071961176664227982) (lf 990868890009862156) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16577798375) (lf 3277113) (lf 990868890211549196)))) (node (node (node (node (lf 1204359) (lf 1044957719029415956) (lf 1204359) (lf 1204359)) (node (lf 12685041829) (lf 7748542315054057996300) (lf 12685041829) (lf 12685041829)) (lf 7315742763) (lf 3227987)) (node (node (lf 87970662170764) (lf 111057050353720) (lf 87970662170764) (lf 87970662170764)) (node (lf 516155) (lf 909817289648832548) (lf 516155) (lf 516155)) (lf 16577896691) (lf 138548129792016)) (node (node (lf 12550627475) (lf 1062977068226936936) (lf 12550627475) (lf 12550627475)) (node (lf 114912858267791) (lf 990907372917112880) (lf 114912858267791) (lf 114912858267791)) (lf 16846250203) (lf 1785946)) (node (node (lf 2392101) (lf 945859281344233480) (lf 2392101) (lf 2392101)) (node (lf 9224371956933029675210) (lf 8707908148962381332554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847) (lf 122608163454984))) (node (node (node (lf 891803995751956615) (lf 990896932388569124) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1499191) (lf 7674584206371291693076) (lf 1499191) (lf 1499191)) (lf 139104396091627) (lf 3342691)) (node (node (lf 7748434236364146507923) (lf 1044940129527726140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441922720) (lf 7674755351953225105444) (lf 140750441922720) (lf 140750441922720)) (lf 16980549875) (lf 7084333434206809341976)) (node (node (lf 121506572230797) (lf 945832893064773640) (lf 121506572230797) (lf 121506572230797)) (node (lf 132505178595473) (lf 1062958370958917688) (lf 132505178595473) (lf 132505178595473)) (lf 141304224719085) (lf 119858981978166)) (node (node (lf 100617059360903) (lf 1062963868517138440) (lf 100617059360903) (lf 100617059360903)) (lf 778331) (lf 3522845) (lf 127556167467016))) (node (node (node (lf 7453250302387237781643) (lf 909832139498405930) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405189058262908952) (lf 7305757411287486660628) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 16040943791) (lf 3252619)) (node (node (lf 1286293) (lf 1044957722384859206) (lf 1286293) (lf 1286293)) (node (lf 860241) (lf 7453286339975785627690) (lf 860241) (lf 860241)) (lf 16712130775) (lf 119857237147676)) (node (node (lf 188431) (lf 846766893925957640) (lf 188431) (lf 188431)) (node (lf 14698569875) (lf 8707755018878469062716) (lf 14698569875) (lf 14698569875)) (lf 1007711) (lf 138552290541646)) (node (node (lf 128654538793098) (lf 738667308461096972) (lf 128654538793098) (lf 128654538793098)) (lf 15906709733) (lf 3211569) (lf 105012756086796))) (node (node (node (lf 11745239183) (lf 122609505796144) (lf 11745239183) (lf 11745239183)) (node (lf 35738222026781) (lf 8117504222524730900500) (lf 35738222026781) (lf 35738222026781)) (lf 132507192074449) (lf 3506559)) (node (node (lf 1253401) (lf 1098989367538212938) (lf 1253401) (lf 1253401)) (node (lf 614413) (lf 120952453529648) (lf 614413) (lf 614413)) (lf 16712130793) (lf 105565599039546)) (node (node (lf 1826959) (lf 120952453464072) (lf 1826959) (lf 1826959)) (node (lf 14430036119) (lf 9002956972751445442630) (lf 14430036119) (lf 14430036119)) (lf 1958079) (lf 90166329114632)) (node (node (lf 62125695688721) (lf 7748434228663000907788) (lf 62125695688721) (lf 62125695688721)) (lf 16040911015) (lf 3375425) (lf 1062954524816015372)))) (node (node (node (node (lf 11074117765) (lf 105014366699556) (lf 11074117765) (lf 11074117765)) (node (lf 16443138213) (lf 9002920912068589207564) (lf 16443138213) (lf 16443138213)) (lf 16846266603) (lf 3359063)) (node (node (lf 114359947894924) (lf 120959097602104) (lf 114359947894924) (lf 114359947894924)) (node (lf 1564859) (lf 1098968476816965668) (lf 1564859) (lf 1564859)) (lf 16577880243) (lf 119856431841296)) (node (node (lf 14698373275) (lf 1099005867393450088) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092566125297862) (lf 8707755013380910923826) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727732019261) (lf 136355548954736)) (node (node (lf 1351813) (lf 936857579513495560) (lf 1351813) (lf 1351813)) (node (lf 9224371956382669815962) (lf 8707809073069113884752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449) (lf 111063492804616))) (node (node (node (lf 2885787659) (lf 1098983323445657636) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730988573316399126) (lf 81367618945044) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 131957302051044) (lf 3260781)) (node (node (lf 151734483877909) (lf 909835989198389318) (lf 151734483877909) (lf 151734483877909)) (node (lf 12027736550504854511622) (lf 8707773020082839044132) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16980582645) (lf 113259898847256)) (node (node (lf 121508719763613) (lf 1098955282677071880) (lf 121508719763613) (lf 121508719763613)) (node (lf 131955422773392) (lf 1044946171204288568) (lf 131955422773392) (lf 131955422773392)) (lf 139104664527069) (lf 119859250413626)) (node (node (lf 15570616484) (lf 1098993765584617480) (lf 15570616484) (lf 15570616484)) (lf 1827031) (lf 3490079) (lf 129749620613128))) (node (node (node (lf 86321394720901) (lf 1044940128319766570) (lf 86321394720901) (lf 86321394720901)) (node (lf 94905178124558541550665754) (lf 8560136008302017871892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8855513644349823500462) (lf 3449251)) (node (node (lf 5838675991) (lf 1098987168514957382) (lf 5838675991) (lf 5838675991)) (node (lf 12175328519692063694858) (lf 7674737340853250474026) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 16577781975) (lf 105564793733166)) (node (node (lf 1319063) (lf 945846087204503560) (lf 1319063) (lf 1319063)) (node (lf 2007251) (lf 8707908141265799938108) (lf 2007251) (lf 2007251)) (lf 2105595) (lf 136354072559706)) (node (node (lf 26941189349415) (lf 8707601870102859120652) (lf 26941189349415) (lf 26941189349415)) (lf 15906676901) (lf 3309875) (lf 891817738975625228))) (node (node (node (lf 11745222791) (lf 127550328922160) (lf 11745222791) (lf 11745222791)) (node (lf 1423205656265465914) (lf 8707854076080038838292) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 141303419314385) (lf 7084234350616960499728)) (node (node (lf 10330428900450345598984) (lf 1044949469739343952) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 663565) (lf 1044938474622779440) (lf 663565) (lf 663565)) (lf 17249018089) (lf 113262583201856)) (node (node (lf 2214797329) (lf 945853783786012680) (lf 2214797329) (lf 2214797329)) (node (lf 1761433) (lf 9003074066341757288518) (lf 1761433) (lf 1761433)) (lf 8658067569) (lf 122606686879752)) (node (node (lf 1369155863667154960) (lf 936825693676175372) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 1908841) (lf 3506497) (lf 860277698713649172))))) (node (node (node (node (node (lf 155655) (lf 860290892853379092) (lf 155655) (lf 155655)) (node (lf 12282388627) (lf 8117414146134136815628) (lf 12282388627) (lf 12282388627)) (lf 16712016103) (lf 3244363)) (node (node (lf 26939175837705) (lf 860290894866645042) (lf 26939175837705) (lf 26939175837705)) (node (lf 139100906021021) (lf 891802890870849572) (lf 139100906021021) (lf 139100906021021)) (lf 1153054011731804368) (lf 100065222246416)) (node (node (lf 3959660571) (lf 1044957723190165586) (lf 3959660571) (lf 3959660571)) (node (lf 100949364644900102929465414) (lf 990902974870536240) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8255135803) (lf 138551351017536)) (node (node (lf 12953329821) (lf 120952453529608) (lf 12953329821) (lf 12953329821)) (node (lf 104575551798932480008470554) (lf 9002947967751213940810) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 17249050873) (lf 14965669896))) (node (node (node (lf 2617368583) (lf 891802892548751396) (lf 2617368583) (lf 2617368583)) (node (lf 16443023509) (lf 9002947933666353479692) (lf 16443023509) (lf 16443023509)) (lf 16846250155) (lf 3391835)) (node (node (lf 10403094675) (lf 891817742196850748) (lf 10403094675) (lf 10403094675)) (node (lf 96716463925156082222497824) (lf 9002857874867945439268) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 2007157) (lf 100065759117336)) (node (node (lf 51129237020685) (lf 747674506507681800) (lf 51129237020685) (lf 51129237020685)) (node (lf 1712209) (lf 8707854092572713254962) (lf 1712209) (lf 1712209)) (lf 68726792364093) (lf 9297996778346138517550)) (node (node (lf 1324114369164140550) (lf 945866977925742600) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8389369885) (lf 9003074072938827055186) (lf 8389369885) (lf 8389369885)) (lf 3293461) (lf 122609505796104))) (node (node (node (lf 11476770955) (lf 860290894061338662) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161174) (lf 846758097833099284) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7584210991) (lf 3482023)) (node (node (lf 1220755) (lf 945864779774967878) (lf 1220755) (lf 1220755)) (node (lf 126457663250566) (lf 8707854084876131860516) (lf 126457663250566) (lf 126457663250566)) (lf 2072821) (lf 105563585773596)) (node (node (lf 8117288054694580748428) (lf 936830091722391560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1522279351986053138) (lf 1098992666072973368) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 9445872513900345000124) (lf 9150548936441364922432)) (node (node (lf 1400875) (lf 666609714423037964) (lf 1400875) (lf 1400875)) (lf 1892581) (lf 3260709) (lf 860268902083624972))) (node (node (node (lf 85771370446980) (lf 105015306240048) (lf 85771370446980) (lf 85771370446980)) (node (lf 138001394393259) (lf 8707754996888236507156) (lf 138001394393259) (lf 138001394393259)) (lf 62129454063665) (lf 3375485)) (node (node (lf 14429659287) (lf 990902975072010314) (lf 14429659287) (lf 14429659287)) (node (lf 128656686538890) (lf 9002920928561263624234) (lf 128656686538890) (lf 128656686538890)) (lf 66528440393785) (lf 138550143057966)) (node (node (lf 1269903) (lf 909820588183601160) (lf 1269903) (lf 1269903)) (node (lf 134155184259220) (lf 9002920943954426413126) (lf 134155184259220) (lf 134155184259220)) (lf 2056439) (lf 120959097626716)) (node (node (lf 855780147877691534) (lf 891789696731316236) (lf 855780147877691534) (lf 855780147877691534)) (lf 6912794663) (lf 3522871) (lf 945860934504169484)))) (node (node (node (node (lf 1138821) (lf 909808494965243924) (lf 1138821) (lf 1138821)) (node (lf 102816619585683) (lf 8560181039900245147660) (lf 102816619585683) (lf 102816619585683)) (lf 16712081641) (lf 3490127)) (node (node (lf 82209907429036952849072136) (lf 108864469516344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091037) (lf 7305712384087305895972) (lf 16980091037) (lf 16980091037)) (lf 7852679251) (lf 1179664)) (node (node (lf 10537361547) (lf 1044957723861254236) (lf 10537361547) (lf 10537361547)) (node (lf 131405666967755) (lf 1044949469739221040) (lf 131405666967755) (lf 131405666967755)) (lf 16980598971) (lf 138552290541646)) (node (node (lf 864779649611399312) (lf 891816085010481160) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 121510733373595) (lf 9002956974950468698186) (lf 121510733373595) (lf 121510733373595)) (lf 17249018049) (lf 12818251784))) (node (node (node (lf 11208417415) (lf 936853736860024868) (lf 11208417415) (lf 11208417415)) (node (lf 134152365310100) (lf 9003074034455920082956) (lf 134152365310100) (lf 134152365310100)) (lf 7584194667) (lf 3514795)) (node (node (lf 12013756563) (lf 945860937725395004) (lf 12013756563) (lf 12013756563)) (node (lf 106115624304800) (lf 8117459195324550135844) (lf 106115624304800) (lf 106115624304800)) (lf 139104933028083) (lf 136349643374616)) (node (node (lf 86322065875085) (lf 846753699786227720) (lf 86322065875085) (lf 86322065875085)) (node (lf 925777) (lf 936857579513495608) (lf 925777) (lf 925777)) (lf 139105067180253) (lf 9297996782744185028662)) (node (node (lf 12282290311) (lf 1098989367538040840) (lf 12282290311) (lf 12282290311)) (lf 16980353181) (lf 3375389) (lf 120959097602056))) (node (node (node (lf 11476885643) (lf 860285396771553322) (lf 11476885643) (lf 11476885643)) (node (lf 66524279136281) (lf 990873288056438804) (lf 66524279136281) (lf 66524279136281)) (lf 16175194319) (lf 3277173)) (node (node (lf 10268876933) (lf 1004423676470984774) (lf 10268876933) (lf 10268876933)) (node (lf 860231) (lf 8560199068592405823526) (lf 860231) (lf 860231)) (lf 7986667575) (lf 100066027552796)) (node (node (lf 8117414157133615890572) (lf 765702099425329160) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16309215443) (lf 7674737350748855124028) (lf 16309215443) (lf 16309215443)) (lf 1056891) (lf 117661569302606)) (node (node (lf 129205167055019) (lf 7674512144379207122956) (lf 129205167055019) (lf 129205167055019)) (lf 1990887) (lf 3162411) (lf 860278797688422412))) (node (node (node (lf 5301985295) (lf 111063492804656) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150619963546) (lf 8560199058696801173524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 111225898279994892218925104) (lf 3539325)) (node (node (lf 14429642887) (lf 1044957722653294666) (lf 14429642887) (lf 14429642887)) (node (lf 5436432397) (lf 936846584397054000) (lf 5436432397) (lf 5436432397)) (lf 13872528070710259417144) (lf 131953610063926)) (node (node (lf 1564823) (lf 103358119936008) (lf 1564823) (lf 1564823)) (node (lf 14430134471) (lf 9002947965552190685254) (lf 14430134471) (lf 14430134471)) (lf 2023647) (lf 105013292728328)) (node (node (lf 8781505959233624260750) (lf 1062926485121531916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15638257863) (lf 3359035) (lf 1044940126306500620)))) (node (node (node (node (lf 1204363) (lf 1062930883168428052) (lf 1204363) (lf 1204363)) (node (lf 12685041813) (lf 8117477196528920117260) (lf 12685041813) (lf 12685041813)) (lf 8255266859) (lf 3277139)) (node (node (lf 936836693155233932) (lf 114362027737144) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 516151) (lf 936838887815708708) (lf 516151) (lf 516151)) (lf 16846332147) (lf 105562780467216)) (node (node (lf 14698111123) (lf 1062977062656868447) (lf 14698111123) (lf 14698111123)) (node (lf 131405532717255) (lf 1062970465587003440) (lf 131405532717255) (lf 131405532717255)) (lf 16846250171) (lf 1966192)) (node (node (lf 2392101) (lf 990895278289027080) (lf 2392101) (lf 2392101)) (node (lf 8191345281055680184474) (lf 9003056054142271029322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3285391) (lf 108864469516296))) (node (node (node (lf 1677860873) (lf 1044940127917113380) (lf 1677860873) (lf 1677860873)) (node (lf 31339772796967) (lf 747678905762365460) (lf 31339772796967) (lf 31339772796967)) (lf 139104396091621) (lf 3424615)) (node (node (lf 1220629) (lf 1044938474623066172) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 7748542328248197529636) (lf 1630279) (lf 1630279)) (lf 16980549875) (lf 8855220865286147522584)) (node (node (lf 121508719730843) (lf 990868890009567240) (lf 121508719730843) (lf 121508719730843)) (node (lf 16107839694) (lf 1098987168514752568) (lf 16107839694) (lf 16107839694)) (lf 141304224653533) (lf 131953610063926)) (node (node (lf 1035927981531652230) (lf 1098992666072973320) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 778327) (lf 3359007) (lf 127550328922120))) (node (node (node (lf 1155085) (lf 936853737262678058) (lf 1155085) (lf 1155085)) (node (lf 1405189058732695576) (lf 7453331363877431509012) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 16040911055) (lf 3375481)) (node (node (lf 1220741) (lf 1062958376529264710) (lf 1220741) (lf 1220741)) (node (lf 663561) (lf 909820588183715882) (lf 663561) (lf 663561)) (lf 16712130743) (lf 138548935098396)) (node (node (lf 778263) (lf 891802890870751240) (lf 778263) (lf 778263)) (node (lf 16309182611) (lf 8560199080687033729084) (lf 16309182611) (lf 16309182611)) (lf 974959) (lf 119861129461846)) (node (node (lf 128655344099466) (lf 7305649320498383061004) (lf 128655344099466) (lf 128655344099466)) (lf 16443580645) (lf 3244337) (lf 76972189679628))) (node (node (node (lf 13892722831) (lf 115461539381296) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311931) (lf 8707800032884510294036) (lf 68723839311931) (lf 68723839311931)) (lf 141303419347177) (lf 3539327)) (node (node (lf 18143619751945) (lf 945870277333106768) (lf 18143619751945) (lf 18143619751945)) (node (lf 7315480589) (lf 127550328602672) (lf 7315480589) (lf 7315480589)) (lf 141303956283625) (lf 113262180548666)) (node (node (lf 8191210140627507527822) (lf 127550328537096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16577650839) (lf 8707854103567829532742) (lf 16577650839) (lf 16577650839)) (lf 9445859000902036996286) (lf 122606552645640)) (node (node (lf 62126769446929) (lf 846753699786588172) (lf 62126769446929) (lf 62126769446929)) (lf 16577781959) (lf 3408193) (lf 1062926485121916940)))) (node (node (node (node (lf 90169886736517) (lf 860285396368900132) (lf 90169886736517) (lf 90169886736517)) (node (lf 16443138197) (lf 7748569336651822268428) (lf 16443138197) (lf 16443138197)) (lf 15906726091) (lf 3408215)) (node (node (lf 1204243) (lf 127556167467064) (lf 1204243) (lf 1204243)) (node (lf 1564855) (lf 7305757420083579682852) (lf 1564855) (lf 1564855)) (lf 16846315731) (lf 131951059927056)) (node (node (lf 8043618171440365453450) (lf 1099008064269221996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8191291231262545068174) (lf 8707773027779420438578) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 70926889558109) (lf 138554572243056)) (node (node (lf 1876133) (lf 1044943972181000200) (lf 1876133) (lf 1876133)) (node (lf 1810525) (lf 8707854109065387671632) (lf 1810525) (lf 1810525)) (lf 3490065) (lf 111057050353672))) (node (node (node (lf 2885804043) (lf 860280998456541222) (lf 2885804043) (lf 2885804043)) (node (lf 135801968418983) (lf 846758097833033748) (lf 135801968418983) (lf 135801968418983)) (lf 138554573168874) (lf 3285391)) (node (node (lf 10268876947) (lf 909835982755938374) (lf 10268876947) (lf 10268876947)) (node (lf 127008023109831) (lf 9002920925262728740900) (lf 127008023109831) (lf 127008023109831)) (lf 16980582645) (lf 119856968712216)) (node (node (lf 103914386137229) (lf 738671705165299720) (lf 103914386137229) (lf 103914386137229)) (node (lf 16107839632) (lf 1062960569982206008) (lf 16107839632) (lf 16107839632)) (lf 139104664527037) (lf 8855419042361449857082)) (node (node (lf 15570616484) (lf 1062970465587003400) (lf 15570616484) (lf 15570616484)) (lf 1827023) (lf 3522847) (lf 129757338238984))) (node (node (node (lf 702640716170477700) (lf 1044928579018416170) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 94905178124558541550600218) (lf 8707709960891962720276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1974385) (lf 3506553)) (node (node (lf 5838921751) (lf 1099000917913403462) (lf 5838921751) (lf 5838921751)) (node (lf 129207314800843) (lf 7674755355251759988778) (lf 129207314800843) (lf 129207314800843)) (lf 16577781943) (lf 119858445107246)) (node (node (lf 1319055) (lf 990882084149297160) (lf 1319055) (lf 1319055)) (node (lf 1728661) (lf 7674755370644922777670) (lf 1728661) (lf 1728661)) (lf 2105591) (lf 138553095848026)) (node (node (lf 61026184060967) (lf 7305658327697637818380) (lf 61026184060967) (lf 61026184060967)) (lf 16443547813) (lf 3326259) (lf 891789698409218060))) (node (node (node (lf 13892706439) (lf 129755190755376) (lf 13892706439) (lf 13892706439)) (node (lf 1423205656265465884) (lf 9003056024455457079316) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 9445818464107210014928) (lf 83572547584016)) (node (node (lf 10268893333) (lf 1062963868517138495) (lf 10268893333) (lf 10268893333)) (node (lf 7315529741) (lf 936857579513495600) (lf 7315529741) (lf 7315529741)) (lf 1153058410315284712) (lf 119859653066816)) (node (node (lf 4362346521) (lf 1062947375842476040) (lf 4362346521) (lf 4362346521)) (node (lf 16711868569) (lf 7748569370736682729546) (lf 16711868569) (lf 16711868569)) (lf 8658067521) (lf 105014769303560)) (node (node (lf 1466419) (lf 990868890009927692) (lf 1466419) (lf 1466419)) (lf 8121098345) (lf 3522881) (lf 860278798225293332))))) (node (node (node (node (node (lf 155659) (lf 891817739512496148) (lf 155659) (lf 155659)) (node (lf 16308953267) (lf 7674737324360576057356) (lf 16308953267) (lf 16308953267)) (lf 136905372803301) (lf 3260747)) (node (node (lf 44531361882121) (lf 909824987639660594) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953559197) (lf 936838887815643172) (lf 12953559197) (lf 12953559197)) (lf 1153054011597586640) (lf 102264245534736)) (node (node (lf 6107144219) (lf 1062964968028889170) (lf 6107144219) (lf 6107144219)) (node (lf 100949364644900102929465358) (lf 1062960569982206000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980599027) (lf 1687630)) (node (node (lf 10805780625) (lf 127550328602632) (lf 10805780625) (lf 10805780625)) (node (lf 104576584825608357357895706) (lf 8117513259410799607882) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249050865) (lf 105015306240008))) (node (node (node (lf 4765048839) (lf 1004411579561197604) (lf 4765048839) (lf 4765048839)) (node (lf 103366039732372) (lf 8117513225325939146764) (lf 103366039732372) (lf 103366039732372)) (lf 15772246187) (lf 3490139)) (node (node (lf 12013707411) (lf 891816086688284732) (lf 12013707411) (lf 12013707411)) (node (lf 96718788228421268288241696) (lf 7453376408669798318116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 204517216788594) (lf 105563317338136)) (node (node (lf 51131384569877) (lf 76969035268104) (lf 51131384569877) (lf 51131384569877)) (node (lf 663631) (lf 891816085010481208) (lf 663631) (lf 663631)) (lf 114852675792889672658419772) (lf 9298023799943902789678)) (node (node (lf 12282355879) (lf 990902974870536200) (lf 12282355879) (lf 12282355879)) (node (lf 16980353243) (lf 9003074078436385194076) (lf 16980353243) (lf 16980353243)) (lf 3326229) (lf 115461539381256))) (node (node (node (lf 13624254603) (lf 909818390569893926) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220062870) (lf 891794094777892884) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7449731119) (lf 3506545)) (node (node (lf 10537345173) (lf 1004418178912763974) (lf 10537345173) (lf 10537345173)) (node (lf 126458200121478) (lf 7453250308979743342630) (lf 126458200121478) (lf 126458200121478)) (lf 2007269) (lf 1277980)) (node (node (lf 8117414157133615939732) (lf 990873288056143880) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1522279352254488594) (lf 990907372917112888) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 9445872513899808129212) (lf 119859653066816)) (node (node (lf 1342130966965370923) (lf 6936642381429482881036) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 1925349) (lf 3309861) (lf 666609717040283660))) (node (node (node (lf 85771571798148) (lf 12818251824) (lf 85771571798148) (lf 85771571798148)) (node (lf 138001260109995) (lf 9002902902068126203924) (lf 138001260109995) (lf 138001260109995)) (lf 111225898279995991999184976) (lf 3391869)) (node (node (lf 12282159251) (lf 1044946171204288575) (lf 12282159251) (lf 12282159251)) (node (lf 128657491845258) (lf 8117504234619358806058) (lf 128657491845258) (lf 128657491845258)) (lf 66528306077753) (lf 102266795671606)) (node (node (lf 1564827) (lf 936842186350477320) (lf 1564827) (lf 1564827)) (node (lf 1761367) (lf 8117504250012521594950) (lf 1761367) (lf 1761367)) (lf 2056431) (lf 129755190755423)) (node (node (lf 1071961176664260774) (lf 909804095509233676) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 108203214782563847118569510) (lf 3178809) (lf 945832893937762316)))) (node (node (node (node (lf 1204357) (lf 990873288258060308) (lf 1204357) (lf 1204357)) (node (lf 133603213598867) (lf 9002902897670079692812) (lf 133603213598867) (lf 133603213598867)) (lf 1117024664621465828) (lf 3162451)) (node (node (lf 114908697059469) (lf 122608834625592) (lf 114908697059469) (lf 114908697059469)) (node (lf 1135012671898730652) (lf 846766893926121508) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7852679219) (lf 131951059927056)) (node (node (lf 12550643867) (lf 1062970465587003455) (lf 12550643867) (lf 12550643867)) (node (lf 114912858300559) (lf 1062963868517138480) (lf 114912858300559) (lf 114912858300559)) (lf 16846315739) (lf 1753174)) (node (node (lf 1351717) (lf 909830483788398600) (lf 1351717) (lf 1351717)) (node (lf 138003407855819) (lf 8560280153176907939914) (lf 138003407855819) (lf 138003407855819)) (lf 17248952513) (lf 14965735432))) (node (node (node (lf 13355901063) (lf 936838888822538276) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675118133396) (lf 7305649324896429572116) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 8389533805) (lf 3162467)) (node (node (lf 14161240211) (lf 990896933999181884) (lf 14161240211) (lf 14161240211)) (node (lf 140750441922748) (lf 8707755005684329529380) (lf 140750441922748) (lf 140750441922748)) (lf 16712114419) (lf 138548666662936)) (node (node (lf 121506572230805) (lf 891789696731021320) (lf 121506572230805) (lf 121506572230805)) (node (lf 663569) (lf 990900775847247928) (lf 663569) (lf 663569)) (lf 139105067180221) (lf 9298023804341949300790)) (node (node (lf 15503646887) (lf 990906273405468680) (lf 15503646887) (lf 15503646887)) (lf 138553297944732) (lf 3391773) (lf 120952655151112))) (node (node (node (lf 13624369291) (lf 105014769418282) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023577) (lf 1044916484390191124) (lf 66524816023577) (lf 66524816023577)) (lf 16175194287) (lf 3309941)) (node (node (lf 1253525) (lf 1044943978019749958) (lf 1253525) (lf 1253525)) (node (lf 581641) (lf 8117504232420335550502) (lf 581641) (lf 581641)) (lf 16712130803) (lf 102265050841116)) (node (node (lf 270359) (lf 90163174998024) (lf 270359) (lf 270359)) (node (lf 14430134419) (lf 7748524327043827548220) (lf 14430134419) (lf 14430134419)) (lf 1056879) (lf 119860592590926)) (node (node (lf 102266259726474) (lf 8707529812508821061644) (lf 102266259726474) (lf 102266259726474)) (lf 1990891) (lf 3359023) (lf 860280996711710732))) (node (node (node (lf 9731956875) (lf 114362027737136) (lf 9731956875) (lf 9731956875)) (node (lf 9224227823600260169882) (lf 8707773011286746021908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 132507192107241) (lf 3359103)) (node (node (lf 14429905047) (lf 1062960569982378058) (lf 14429905047) (lf 14429905047)) (node (lf 761931) (lf 108856349229104) (lf 761931) (lf 761931)) (lf 136905775554793) (lf 136351656640566)) (node (node (lf 1826967) (lf 108856349163528) (lf 1826967) (lf 1826967)) (node (lf 16577650899) (lf 8117513257211776352326) (lf 16577650899) (lf 16577650899)) (lf 2023615) (lf 81370235961352)) (node (node (lf 35737416622097) (lf 7305712370893166362636) (lf 35737416622097) (lf 35737416622097)) (lf 15638257831) (lf 3277117) (lf 1044912086343999500)))) (node (node (node (node (lf 80273610948740) (lf 1098983322371915796) (lf 80273610948740) (lf 80273610948740)) (node (lf 16443220147) (lf 8560199054298754662412) (lf 16443220147) (lf 16443220147)) (lf 7181262891) (lf 3293523)) (node (node (lf 114358941237388) (lf 114355585286200) (lf 114358941237388) (lf 114358941237388)) (node (lf 516143) (lf 1044925280483213348) (lf 516143) (lf 516143)) (lf 16443662515) (lf 113259361976336)) (node (node (lf 12550627467) (lf 1062977070374420584) (lf 12550627467) (lf 12550627467)) (node (lf 113813078204559) (lf 891810587452309554) (lf 113813078204559) (lf 113813078204559)) (lf 16846119099) (lf 2031736)) (node (node (lf 2392101) (lf 1044938474622779400) (lf 2392101) (lf 2392101)) (node (lf 9224371956933029675162) (lf 9003074068540780544074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211) (lf 108858027065352))) (node (node (node (lf 1188963496839159814) (lf 1062954526426628132) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 93696104730989123407855638) (lf 765693304271880212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1135039063399416036) (lf 3260777)) (node (node (lf 151734215417874) (lf 1062954528037240892) (lf 151734215417874) (lf 151734215417874)) (node (lf 5839118407) (lf 8117477209723059650596) (lf 5839118407) (lf 5839118407)) (lf 2007283) (lf 105563317338136)) (node (node (lf 121506840682645) (lf 1044912086343319560) (lf 121506840682645) (lf 121506840682645)) (node (lf 14027440272) (lf 936859778536783928) (lf 14027440272) (lf 14027440272)) (lf 141304224653501) (lf 138550679928886)) (node (node (lf 15637733541) (lf 990907372917112840) (lf 15637733541) (lf 15637733541)) (lf 778319) (lf 3408159) (lf 127558314950664))) (node (node (node (lf 1946296333) (lf 945860936517435434) (lf 1946296333) (lf 1946296333)) (node (lf 1531963) (lf 7674692292762348781588) (lf 1531963) (lf 1531963)) (lf 16040911023) (lf 3408249)) (node (node (lf 1237015) (lf 1062958370959122502) (lf 1237015) (lf 1237015)) (node (lf 860169) (lf 7453331375972059414570) (lf 860169) (lf 860169)) (lf 16577880279) (lf 100067235512366)) (node (node (lf 86441664369572614215221262) (lf 909817289648668680) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1089990970954113170) (lf 8117504244514963456060) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 974943) (lf 131955757547606)) (node (node (lf 1053944579064422538) (lf 7453223273088327909388) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 15638241445) (lf 3326257) (lf 105012756152332))) (node (node (node (lf 11745222795) (lf 120959097602096) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860061) (lf 9002947938064399990804) (lf 68723570860061) (lf 68723570860061)) (lf 132507057856721) (lf 83572547584016)) (node (node (lf 31337759285257) (lf 990906280049344592) (lf 31337759285257) (lf 31337759285257)) (node (lf 761937) (lf 129749620293680) (lf 761937) (lf 761937)) (lf 17249018101) (lf 1523770)) (node (node (lf 2214830105) (lf 129749620228104) (lf 2214830105) (lf 2214830105)) (node (lf 9076798001593970114710) (lf 8707908146763358076998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105473) (lf 105014500835336)) (node (node (lf 1369129474381430800) (lf 891789696731381772) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 16577781927) (lf 3440961) (lf 1062972117002059788)))) (node (node (node (node (lf 1105927) (lf 105014366765092) (lf 1105927) (lf 1105927)) (node (lf 12684927125) (lf 8117504218126684389388) (lf 12684927125) (lf 12684927125)) (lf 15906726059) (lf 3424599)) (node (node (lf 3422724115) (lf 127550328922168) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 7453331372673524531236) (lf 1564847) (lf 1564847)) (lf 16846315699) (lf 138548129792016)) (node (node (lf 1286173) (lf 1099008059235991647) (lf 1286173) (lf 1286173)) (node (lf 8781650092566125297806) (lf 8117504239017405317170) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727329366109) (lf 138555109113976)) (node (node (lf 1368103) (lf 1062958370958917640) (lf 1368103) (lf 1368103)) (node (lf 8389369947) (lf 8707908152260916215888) (lf 8389369947) (lf 8389369947)) (lf 3522833) (lf 122609103093768))) (node (node (node (lf 5033517067) (lf 105014500917286) (lf 5033517067) (lf 5033517067)) (node (lf 135801968320663) (lf 936830091722620948) (lf 135801968320663) (lf 135801968320663)) (lf 138554371817700) (lf 3375473)) (node (node (lf 10268876947) (lf 1004413780866187334) (lf 10268876947) (lf 10268876947)) (node (lf 118211393151111) (lf 8117504231320823922724) (lf 118211393151111) (lf 118211393151111)) (lf 16712114405) (lf 131951596797976)) (node (node (lf 121506572181645) (lf 81367618715656) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728595) (lf 990906273405468728) (lf 1728595) (lf 1728595)) (lf 139104127525053) (lf 131953878499386)) (node (node (lf 15570616484) (lf 1062977062656868360) (lf 15570616484) (lf 15570616484)) (lf 876647) (lf 3178789) (lf 134153237331976))) (node (node (node (lf 702640716170477700) (lf 1062954526829281322) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648939) (lf 7453376399873705295892) (lf 103916399648939) (lf 103916399648939)) (lf 62129722695761) (lf 3539321)) (node (node (lf 10268893331) (lf 936859779543466058) (lf 10268893331) (lf 10268893331)) (node (lf 129206509461643) (lf 7748542331546732412970) (lf 129206509461643) (lf 129206509461643)) (lf 16577650871) (lf 1425454)) (node (node (lf 1564833) (lf 1062939679260966920) (lf 1564833) (lf 1564833)) (node (lf 2007261) (lf 7748542346939895201862) (lf 2007261) (lf 2007261)) (lf 2105583) (lf 138555109113976)) (node (node (lf 91277957943850287122137102) (lf 7674593209172499939340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1892455) (lf 3359031) (lf 909804096918732812))) (node (node (node (lf 13892968591) (lf 134153237332016) (lf 13892968591) (lf 13892968591)) (node (lf 12953559227) (lf 9003074038853966594068) (lf 12953559227) (lf 12953559227)) (lf 1153054011731837160) (lf 8855121781696298680336)) (node (node (lf 10805780629) (lf 1062963868517261392) (lf 10805780629) (lf 10805780629)) (node (lf 893021) (lf 1044943972181000240) (lf 893021) (lf 893021)) (lf 2056315) (lf 1572928)) (node (node (lf 4362346513) (lf 103358120001544) (lf 4362346513) (lf 4362346513)) (node (lf 2039961) (lf 8117504252211544850506) (lf 2039961) (lf 2039961)) (lf 8658034801) (lf 93464864047112)) (node (node (lf 1378164161762451474) (lf 1062926485121597452) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 1621361844068098150) (lf 3547567) (lf 860280997248581652))))) (node (node (node (node (node (lf 141838208024582) (lf 891794096455729172) (lf 141838208024582) (lf 141838208024582)) (node (lf 12550824083) (lf 7748524300655548481548) (lf 12550824083) (lf 12550824083)) (lf 16175145189) (lf 3408207)) (node (node (lf 44533509398541) (lf 1044940128856637490) (lf 44533509398541) (lf 44533509398541)) (node (lf 16980123837) (lf 990882084149395492) (lf 16980123837) (lf 16980123837)) (lf 1990771) (lf 105562780467216)) (node (node (lf 6107389979) (lf 1098993770618060882) (lf 6107389979) (lf 6107389979)) (node (lf 100949364644900102929432590) (lf 945870276460675120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980599019) (lf 131955220676686)) (node (node (lf 12953329817) (lf 129749620293640) (lf 12953329817) (lf 12953329817)) (node (lf 104576584825607806998102042) (lf 8560235117180634153034) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249050817) (lf 97862910623752))) (node (node (node (lf 11208351879) (lf 909832139095752740) (lf 11208351879) (lf 11208351879)) (node (lf 134153036513444) (lf 8707809035685718540300) (lf 134153036513444) (lf 134153036513444)) (lf 9224444023324234301610) (lf 3539291)) (node (node (lf 12013723795) (lf 909830485197799484) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288176160) (lf 7674737337554715590692) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 204517485224050) (lf 1245208)) (node (node (lf 51131384569869) (lf 801717702841434120) (lf 51131384569869) (lf 51131384569869)) (node (lf 5436465169) (lf 936852081955274808) (lf 5436465169) (lf 5436465169)) (lf 114852675792889672121417788) (lf 113261375242286)) (node (node (lf 11745419399) (lf 1044946171204288520) (lf 11745419399) (lf 11745419399)) (lf 14832853149) (lf 3490073) (lf 115455096930312))) (node (node (node (lf 11476787339) (lf 1098983323579875366) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558553) (lf 909808493555810324) (lf 35737953558553) (lf 35737953558553)) (lf 16175194347) (lf 3539313)) (node (node (lf 10537345173) (lf 990900782491205702) (lf 10537345173) (lf 10537345173)) (node (lf 1035945575865442438) (lf 936839987327270950) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121147479) (lf 131951865233436)) (node (node (lf 8117414157133615939724) (lf 1062930883167813640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12470512453668972421138) (lf 1062970465587003448) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 9335178535360133824700) (lf 131954281152576)) (node (node (lf 1342130966160039946) (lf 7305577262904345001996) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 1990885) (lf 3326245) (lf 860277698176778252))) (node (node (node (lf 3154255887) (lf 105015977410608) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029098) (lf 7674755343157132083220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 111225344864161882050265136) (lf 3416479)) (node (node (lf 14429642899) (lf 1044946177043005514) (lf 14429642899) (lf 14429642899)) (node (lf 663627) (lf 8560226092389193351210) (lf 663627) (lf 663627)) (lf 113643749955258445950943288) (lf 105565330604086)) (node (node (lf 1826971) (lf 1062942977795899400) (lf 1826971) (lf 1826971)) (node (lf 12618104422856248672278) (lf 8560226107782356140102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056383) (lf 105012755791880)) (node (node (lf 1071961176664260750) (lf 936825693676109836) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16040927463) (lf 3211577) (lf 990896930777956364)))) (node (node (node (node (lf 1138823) (lf 1044916484390510612) (lf 1138823) (lf 1138823)) (node (lf 1089973376620322962) (lf 7674755338759085572108) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1925227) (lf 3195219)) (node (node (lf 114909770817677) (lf 111063492804664) (lf 114909770817677) (lf 114909770817677)) (node (lf 532543) (lf 891802890870915108) (lf 532543) (lf 532543)) (lf 7718199347) (lf 136349106503696)) (node (node (lf 14698127515) (lf 1062970465587028060) (lf 14698127515) (lf 14698127515)) (node (lf 131405666967751) (lf 1098992666072973360) (lf 131405666967751) (lf 131405666967751)) (lf 16846315707) (lf 136353804124246)) (node (node (lf 2392101) (lf 936852081955274760) (lf 2392101) (lf 2392101)) (node (lf 138003407855771) (lf 8707854105766852788298) (lf 138003407855771) (lf 138003407855771)) (lf 3162371) (lf 105015977410568))) (node (node (node (lf 13356032135) (lf 945860936114782244) (lf 13356032135) (lf 13356032135)) (node (lf 134153036398740) (lf 7453223277486374420500) (lf 134153036398740) (lf 134153036398740)) (lf 1639378441600868458) (lf 3260771)) (node (node (lf 14161436819) (lf 990895278490615868) (lf 14161436819) (lf 14161436819)) (node (lf 1153027620231151776) (lf 9002902910864219226148) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16712114419) (lf 6715398552731947221016)) (node (node (lf 103914386186381) (lf 936825693675814920) (lf 103914386186381) (lf 103914386186381)) (node (lf 7583965201) (lf 1044943972181000248) (lf 7583965201) (lf 7583965201)) (lf 139105067049149) (lf 113261912113206)) (node (node (lf 15503515783) (lf 1044949469739221000) (lf 15503515783) (lf 15503515783)) (lf 1826911) (lf 3490077) (lf 122610311200776))) (node (node (node (lf 13624500363) (lf 860290894329774122) (lf 13624500363) (lf 13624500363)) (node (lf 1405158271937331224) (lf 1062930883168108564) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 16040943823) (lf 3342709)) (node (node (lf 10537312389) (lf 1044943972181205062) (lf 10537312389) (lf 10537312389)) (node (lf 7047012361) (lf 909820588183650346) (lf 7047012361) (lf 7047012361)) (lf 16712130791) (lf 105563585773596)) (node (node (lf 778273) (lf 90163711868936) (lf 778273) (lf 778273)) (node (lf 16309248211) (lf 8560181066288524214332) (lf 16309248211) (lf 16309248211)) (lf 1056863) (lf 136353267253326)) (node (node (lf 128655344124075) (lf 9002677717688710758412) (lf 128655344124075) (lf 128655344124075)) (lf 133056612319460) (lf 3506479) (lf 765688908842614796))) (node (node (node (lf 9731956871) (lf 114355585286192) (lf 9731956871) (lf 9731956871)) (node (lf 1548349) (lf 9002920916466635718676) (lf 1548349) (lf 1548349)) (lf 132507192107217) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 1062972121162809418) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 893003) (lf 114354578456624) (lf 893003) (lf 893003)) (lf 16712130805) (lf 138550679928886)) (node (node (lf 1564815) (lf 114354578391048) (lf 1564815) (lf 1564815)) (node (lf 16577650887) (lf 8707809067571555745862) (lf 16577650887) (lf 16577650887)) (lf 1958111) (lf 105014366601224)) (node (node (lf 62126769446959) (lf 7674647252368028483596) (lf 62126769446959) (lf 62126769446959)) (lf 16040911047) (lf 3350935) (lf 1044957718492545036)))) (node (node (node (node (lf 10000375941) (lf 860280998322323492) (lf 10000375941) (lf 10000375941)) (node (lf 12013838485) (lf 8707773006888699510796) (lf 12013838485) (lf 12013838485)) (lf 16040960235) (lf 3342675)) (node (node (lf 114359947894926) (lf 115461539381304) (lf 114359947894926) (lf 114359947894926)) (node (lf 1581247) (lf 1062939679261130788) (lf 1581247) (lf 1581247)) (lf 16577880275) (lf 117657408552976)) (node (node (lf 14698111115) (lf 1099005860212703327) (lf 14698111115) (lf 14698111115)) (node (lf 131405532717199) (lf 7748524321546269409330) (lf 131405532717199) (lf 131405532717199)) (lf 2072701) (lf 2064508)) (node (node (lf 2392101) (lf 1062952873400696840) (lf 2392101) (lf 2392101)) (node (lf 9224371956933029609626) (lf 8117513262709334491216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529) (lf 122608834625544))) (node (node (node (lf 1138699) (lf 1062939679261450276) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 7453250299084138692628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1135039063399416036) (lf 3244397)) (node (node (lf 151734483853330) (lf 1098983325056270396) (lf 151734483853330) (lf 151734483853330)) (node (lf 6912925767) (lf 8560199067492894195748) (lf 6912925767) (lf 6912925767)) (lf 139104933028069) (lf 8855301930079440338968)) (node (node (lf 121506840682637) (lf 1062926485121237000) (lf 121506840682637) (lf 121506840682637)) (node (lf 131955422773392) (lf 990902974870536248) (lf 131955422773392) (lf 131955422773392)) (lf 141304224522429) (lf 105565599039546)) (node (node (lf 1360036) (lf 1062964968028782600) (lf 1360036) (lf 1360036)) (lf 1827035) (lf 3440927) (lf 129755190755336))) (node (node (node (lf 86321394720907) (lf 990896932791222314) (lf 86321394720907) (lf 86321394720907)) (node (lf 33539064487979) (lf 8117414150532183326740) (lf 33539064487979) (lf 33539064487979)) (lf 16040714415) (lf 3424633)) (node (node (lf 3691192343) (lf 1098987173548294214) (lf 3691192343) (lf 3691192343)) (node (lf 6107553867) (lf 7453376411968333201450) (lf 6107553867) (lf 6107553867)) (lf 16577880247) (lf 102266258800686)) (node (node (lf 1319067) (lf 936838887815544840) (lf 1319067) (lf 1319067)) (node (lf 1810643) (lf 8560226102284798001212) (lf 1810643) (lf 1810643)) (lf 115457138689183988937637950) (lf 131956025983066)) (node (node (lf 1433647) (lf 7674584201973245181964) (lf 1433647) (lf 1433647)) (lf 16443613413) (lf 3162419) (lf 860290892316508172))) (node (node (node (lf 13892706443) (lf 127556167467056) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311901) (lf 8117513229723985657876) (lf 68723839311901) (lf 68723839311901)) (lf 141303419347153) (lf 6420151563962208682000)) (node (node (lf 10330428900450345598996) (lf 990906273606893648) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 893009) (lf 936852081955274800) (lf 893009) (lf 893009)) (lf 16712114409) (lf 131953878499386)) (node (node (lf 4362346525) (lf 97860293378056) (lf 4362346525) (lf 4362346525)) (node (lf 2040023) (lf 9003056051943247773766) (lf 2040023) (lf 2040023)) (lf 8658067577) (lf 91265840758792)) (node (node (lf 1369155863667154990) (lf 909804095509299212) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 15503777959) (lf 3473729) (lf 1098983321835044876)))) (node (node (node (node (lf 1006706695) (lf 860290893927120932) (lf 1006706695) (lf 1006706695)) (node (lf 16443220133) (lf 8560226075896518934540) (lf 16443220133) (lf 16443220133)) (lf 16040943819) (lf 3490135)) (node (node (lf 5570207763) (lf 129755190755384) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 8117414159328276348964) (lf 1581121) (lf 1581121)) (lf 16309182643) (lf 85772107743256)) (node (node (lf 33537051025429) (lf 666609712007053320) (lf 33537051025429) (lf 33537051025429)) (node (lf 8781650092566125265038) (lf 8707800049377184710706) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727329366077) (lf 7084369475098456277038)) (node (node (lf 56628540203047) (lf 1098987168514752520) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241869853) (lf 9003074071839315427408) (lf 6241869853) (lf 6241869853)) (lf 3178773) (lf 114362027737096))) (node (node (node (lf 9597722763) (lf 860285396503117862) (lf 9597722763) (lf 9597722763)) (node (lf 855784546461073558) (lf 990873288056373268) (lf 855784546461073558) (lf 855784546461073558)) (lf 138554573168868) (lf 3441009)) (node (node (lf 10537312403) (lf 936857586962661446) (lf 10537312403) (lf 10537312403)) (node (lf 126458200178887) (lf 8707800041680603316260) (lf 126458200178887) (lf 126458200178887)) (lf 16980549861) (lf 138548666662936)) (node (node (lf 121508719730829) (lf 846758097832804360) (lf 121508719730829) (lf 121508719730829)) (node (lf 1522279352254513235) (lf 1044949469739221048) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 9445872513900345131228) (lf 138550948364346)) (node (node (lf 1900710) (lf 1099005860212703240) (lf 1900710) (lf 1900710)) (lf 942183) (lf 3195173) (lf 134148203995144))) (node (node (node (lf 79174300680324) (lf 1062942977796333610) (lf 79174300680324) (lf 79174300680324)) (node (lf 103916399648923) (lf 7674737328758622568468) (lf 103916399648923) (lf 103916399648923)) (lf 62129722695729) (lf 3187075)) (node (node (lf 10268893319) (lf 1004417079669555274) (lf 10268893319) (lf 10268893319)) (node (lf 128657491869899) (lf 8117477213021594533930) (lf 128657491869899) (lf 128657491869899)) (lf 9150697582724241866934) (lf 131953073193006)) (node (node (lf 1826977) (lf 1098968476816801800) (lf 1826977) (lf 1826977)) (node (lf 1810581) (lf 8117477228414757322822) (lf 1810581) (lf 1810581)) (lf 2105567) (lf 12818571272)) (node (node (lf 91277957943849737030778894) (lf 7453250294686092181516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 7047274567) (lf 3424567) (lf 936853735249412108))) (node (node (node (lf 7600842263877932630150) (lf 134148203995184) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685107357) (lf 7453250307880231714852) (lf 12685107357) (lf 12685107357)) (lf 1085498367919587536) (lf 85771570872336)) (node (node (lf 87971199107220) (lf 1098992666073096272) (lf 87971199107220) (lf 87971199107220)) (node (lf 761869) (lf 1062958370958917680) (lf 761869) (lf 761869)) (lf 8389615723) (lf 131954281152576)) (node (node (lf 10805813401) (lf 108856349229064) (lf 10805813401) (lf 10805813401)) (node (lf 16644751512) (lf 8560226109981379395658) (lf 16644751512) (lf 16644751512)) (lf 8658034753) (lf 12818186248)) (node (node (lf 1378164162030886930) (lf 7305757406889440149516) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 136905372803303) (lf 3211591) (lf 105013292957716))))))
set_option maxRecDepth 524288 in
private def p19479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30da060c10901820512644c4d50ae50c1616b84450609321e2878269093312642b94c85830616341574c838a2609aa640c10304e204a212dc50104b531fe20e81ce8b930ee42e44c7d8b1a120a63dc61d06d131e6019808a86a315642ae8397072a30d41a88c7798a6079a63ac1e303d211440e94c73830a319c638c16901fd0e1628182d7070931be152867101f131b6035830698d714541cc4c69856a132c06d836898cf06140484c3181c2090a335c01700b908362878111041a09b22d8c5270b6219aa60fc073012d305e070824497ff043c1cb454d87ee0b12235c1190a2a0e5a233c46b0a9a119a5fbc1770b020a9a5fac59b0bf12fb603881e6979701c43374bc78c7611a25d9c2f913d119ce02280628ce3169c2fc466f889a079a336c45703cd199e0c18c008ccb061c600464782aa18ba2cec59d0c8d1986225831e8cbf17ac12c4659853a30c2328c24b178d192e5fb8bf48c87141c5f641dd852a0772320c28f183d18ae20a8c168c530ec45ff462582ba2f2a154c28f055117f60be8bb2846f0a4c11b4239852608e20efc29503bd0a9614782a485470a3c151438387620e0a1c2c3b107090c161da83048b6f17f42db45fb8bfa17ea2f1c5fd0bc516a62fe85a88b3b17f42ce41558c5605522d7c62b0b5d182e315860a8bdf18ac312459b8c56166a2d3c62b0b4d001e2f780068bab17bc2ea45c78bde171a2edc5ef0bb5185631486148c77190c32043e58cb20f9230ec6590c3918ce33386648c47199c311462d8cde18b22cac66f0b29186633786188bd719bc2f545dd8cde1772318c63b0c9517b631d85ec8bd318ec2f446038ca2180a2e9c6510ba5179e33085e68ba319842e845bb8cbe16ea2c7c65f0b1d183632f860c8aaf19cc2ab462f8ce2155a316c66d0aad0f9631983e4878318bc1e045bb8c5a0f022dcc631078105562dc81548b6f16ec0aa45b38b6e05522cac5b302a9001e2ca80068b1f163c00342598522096212dc29104b50e1e1d8838686cf0ecc1b3436987660da2181c3b506050c1e1da830697870edc5e14c3b853230ea60ac49f18292fc61488bf097f70edc5fd4bc9853a2f225dac3a91769079614e81e483d70a740f5432187760c821c8c3b707210c6e1dd831a86330eec18c431f87760c7a120c29b0481091614d824484db0a6413642678532099a1bac3b906e908fe14d823e84870a6c12142ad852e0ab2155c29705550e661db8398872b0edc1ca4393876e0e4a1cbc3b7072d0a260c1828897bb0a6c5ee4c65889a120a2dac5b502a9187e315861e8bbf19642ef4c63804e05ca630c44d08f9317e0c2809698bb168c3264c5b87ea0fb427d4c59886210cc1e74bc3822e2f0a62bc02f07ee0b1a62ac50b0a0a083a629c07900ea0052628c29d00e22f222d8c5fd0b61313e0c280fe989b112422383ce98970a6c070823e8caf196432b4a1985de0c0450c4c49884a0f3a134c29904d1311e0ab816101fd31160af816d01fd310e61e817f02c20512620c20f002a072408a826a987f0fd41f88572987b05fc07f4c3b8a1609a25f6c58517d91666314859898730fac16141dd80ce0772135c29904d530de14c850b04d530d6212804f03a507a614e81e898670a5c0c182aa98630794617c45508a20f3a615cc2b185e0bbc5144c2f85da30aa616c243036530ae50b82fd142530a66148969010a2782614c087011224a2613c09f184b065c309c5a10169168e31485a2832b184c31d85c3032916962f785a498470bf417f893685130a24610c587055d307e2bd82a4983b104401c8197038e172c2de4c1b8bae167a60ccc0f0b0615ca60bc03d038d175e32f85d6813310b438b40958132056c04a4c15815e0d5211ac2930469304e02282e098230ee40738015021205ca2e6c66f0b9916b633385ac981f141c032c505079d0186030800b00c9303602282e298172c341778b0085630a5c2c582b09813302417882ef144130265c08301141d301e21082df0a1a0f3a602c9b118070bbc4d04c01852e0ac25ffc10507090c761dd807d06392ff602282e497f714341a7839497f326c4180892e97ef0bf417f8a2097eb28741808b9a97e70f4420d843897e3140c083825897df0a642898bed888e15ca0a5c071031202420a4c14902ae052a5f5c09d016d165e2df86610b2d2fa6285857297cf04fc0314be58b0a14fa5f1c53d08752f8628e84a68c6f194431b4bdf8a3e129a5eec4dd01da090a5edc47308da15ca5ecc09f016d2f5e2458bd5813e0d122d0c5c309e718ec2d044ed89da13cc2b94bd381f22f462758bcf8b4e18ac32d4bcd889612025e5c15b02b207a42b48244979311340f44bc78526035c264823709d62f162ee866f0ca52f0e28483949783010c02d4bbf881a121627884f90ae511fe23f855d09092ef6212804f05c50c7622b831c83cf0a740f345498776115c19045478a8e15642a44bbb81c203fa300c3bb063917fe32f86008b97197c2e545c981c605ca2c9c5930c2516462c885fe83c70a740f1443f8cbe1722073c0e701d6005221dc43f078a10ea5dcc0e901ca00525dbc0df01ba0052157c297055d2ed6284810f07292ece03381ed01152ec62f5866f0cc50a9e14782a6975f26c417e89ac975b0bc41808b3a828f056c0b18146975715842ac810d04d12ea619683250d292e9e013802b02e5) (ReplayFast.packedGroup 6 0x1e3e04f848b0b3e168c306864d068a1294253838109ca145c67a88590876214423a82e710a51abe251822105320a7414b86af111221940ec86d90dae0d8c13982710dc60eac36046af9172200c455848b013e219c401822102d6057414d829d03b203fc3c780f519e2339435748b98f4a1ffc439848b013e1ffc0b5815d053603fc3bf80f519e2339435147a584420a7414b87a49147088414e82971072246c1088ceb116e228443e87a510c121a6009800d00bd211e007805e9037064c2e285a3016e047403048058026018a3ecc3cd078e14f421e47bd87a234423dbc02101ea00d23d8c48b17bd1eae0ec82a103e91e960ec82a10db11e7e423864e8e3f088415081d9019a1c7a3c9c299053a34123b7c76f04411e2e1108785833a1dd60c681b68edf06740db476789ca1292358c1f103e61ac2291c2470d0509ee12386d484431dd43d8878b0ece12540da8cfb0ede33ec1108869059a1dfa110c1930b82174c2e185ed0b8a166414d829d07da06cc007801d001233ec11087850fb2206c09e811d02760b3416988c71146235c45f82a104f613dc1e98523081a11d4469422184421e161b087bc844333ec11082cd11ad08861f68cfb07a60b3401984f7081a088422d88a3054207e224ac767092a1e2a3b5c4f70819125614d829d07da06cc008800f003a002467d87a5092a20143b54495832617142d185990f2602d405c809d013e047424a881b0f091e4e07a87930f7a0b241e984f70f3e103423a87b705fa0d743d5449585320a6c41e820f092a241a40dc7d9006a020402e47a5836a33ec3b74799813a027c40d883d105d1d9e3c5829b053a0fb40d9800f003a00240da8cfb0f321dbc0c985c30c621d9c3d280f5100b0b3440247a582d6057407f856d11720dd43d2837f0916138425248b9894620f41154767832617142cc85a30ece020401a876b016a027404f8785107a1e923b3c1930b8a16642d188b90ed602e43b3811d00b922e63ec82cd00ba201408e80b88f3333ec1af8799059a0b4c46388bf05da0bf445c8d1511a51e663c987ab05920bb417e879f0f321edc68ac41b1a270f4423a8438904303c401a47678f261d9c16483010f3e1edc23a833a8edf2084166876e8fb300d4166886901061f623c5ccfb0f160b344454d1188ea1032687c24b049a1b9a686c40f087133de14c829b053a073c67b81cc9a170f2421a47b18f621dd2684c3c3079210e2683c29905360296052820e9a03106c60648cd879210f23d8cd01119a1ec2682c04303a9233667d82cd1199340e004805e9a030b5467d82cb0f2533fe212804f03a933f61da806b02a933ee14d829d19f30fdc01781b299ef0f2400781b299eb106c5fe4cf3801e0172423c5c70325210e09f828c908314ec146471f85360a7414b871f04961ac241fc0f519e120f614c829b015f02bc24f820e9077106c21a47758eea06da3fdc637085d1f2e19880968eeb0a6414b87cb19de20ec41e87750ff6085c10e883f1086095c378483d907a210415088430422087410f883f0ff6339c4234cf1852e1a923bac0b3108205ac0ae82970eea03fc07a86a499df0a6414e8ce08f971f2c6778cf1043a1fec10f8847042220fc673884099e30874420816b02ba0a6c14b87010dce092c07f86a499df1f2c10e87fb042220fc04e821f108e123442084e1094a19342d180b501ea1dd23e5c8430f9621040b7815d052e20f43ba80910542020c3434ced8e02091c3764ceb85320a7463f4ce98a3e1c6a673c48d013a33940fe85d90bae168c32480b5049a1292672c249048e338e05a8c5d0949338602181cc8b4316840c94cdf86d633761f582c499b7123c050834299b3064c25286310b85335e24684a48cc30cc43304291852214043164cd58bba17c2669c58d0cc912762c4840b08f9126624e84988a4f14042934cd188860cbc0f88468999f163c2cf80b4999b156c2b4847c9997131c06c83689993046428a8394998f01b4037801497eb2fd41544cb383120ac20a5c18900e2052c659436781b2131c1b34cc58746165257ec2cd15f9165613a859499872ee400a82030485330613e8c74997f010c031409981321c4a0a5c18918020aac14b814b0b1a0a14038855d03d206a413e855f0ab2010c0e983c500c600645df81c0997b00640e04cbb8496035c264823699731a9c38986e907f619425c7c0ed06e902b661582f106022e3a054c0ad015205ca65bc34906fd32d619083329967079c2ae8c0099630a1c6104caf8012003c0314cad821a09fc0a04cab853204340b94ca9821a09aa646c033191907ae0d281ea994f115c03e831e98f7036c63d4ca58086322e20e81d081970a0c64540bd817a032c00a41a38042068a64ec4571939328e01980f89943108c0e945578bc6155a64fcc5303d1327603e81e898f7132c11a431d863a30d4336460998f6182264dc1630c01326660085b18ab6157464a4595820614042d8812884b30a442f5859504b203540fd8242992f058c1cb4c93834a07940f18569192532560d281e9192705a4122466d80fa19b2648c19d07f206fa643c299190d30460b180968b5f00b41b883f30589082e15381290b5e17e20d8c1b10416005212dc0591821042e081825a821304240858014991f06740df425b84ea096a646c0d701f130860c48c208c0f188c3034c8b821a)) (q (ReplayFast.packedGroup 6 0x2a340f881ef0d0d2a3636c81f30d01274609f80608ddf02a41aa46ad8aba323467e82ad0aca066c35686ff0dde0a8454a83d30a8233a454c46ef8aba0ab437f8aa1151a0f4c2048719049a1aa4066822e8d5b157415683c50aca1ab437783d30a8210b438181ef05421b8c22b830105de27446068a908e3b069412246ef8d5a15741568565152a0a8421684c10e051ab62ae82ad0aca15a45508a8d07a6150454f8703081207bc38e86e30492093437786ad1547069460b4a9f87a62a8c28e8a9f06be08ba688c3c5078615c462b8091116e01c422c4aaf859a2aba683c4c909d52ad617782fd1569341622b833299fb066c4ae82d3059a2afc556830f066533ee0c08cf18666025a672c07103c51b7e0f686de991b0fe4640c19b038131d60388181012d31ce18082ef13a93176021805e98af055c0b18090988b2e541788a2a987709ac654811500c507fe246809d03fd306e0388be98302024241ac09d10692f1e0bc8c8c91af0f9c46b479385321e4a5dac29519f90c160358304870b041c1c248cd8b1a3002074c0e91199228e26e88a28cc301cc3304b8f876e2ed25b3c2cb1309266e01c8411038d266663a81cc92370f9c1f4857292170e9c4854235899208d248cc1b707aa06fa48ac043007e079a485c349120f043c1ca49038ad215942508c4c91d700b416048d7882e0f441e748d387de0b0a468c02902e51a6e196832b0d3523360d58244918f06040378172917322e416982d5059a2d9a45cc8b9135e0b2c4cc48b985a20b244cd48b7877601cc0b940f782f603da455c3f7181d228e1ac8b8e912f109402783a905c9222e22783ce8b2f064c2cb803490e7010c0e9485d8aba159429f48558b161992421c17f18e6016402b8bb701fd20f60bb8c80907307cc3454835891a07f2419c6190ca50f86145806087bf0f841ef877985aa1de2418c3b907760afa3bcc3b907761e5c62b8778905f0f341e3843c8c6b010c0e843fd894a18d41fe482781a2018240fc48b0949206619988de8f3b1e743da4817883a074a3fec2cb0f691e7616a879c8f6b1ff43da47f989161fe45ec47b58f6a03c42af83b90ad613ec1bf4811823a205a3e6c48d094d1ed63e688eb05de1ed43fec7cd11d60d74176890a8f6b2064485835f122a2464408881912160ee41dd87b50ffa0b3428b88d1057e20761e188cc90331f3417688ea902f145c1d6480385161502400c65709d51ff61ab8903013e122c05a87f998ba129a3fbc243048a08143f7c1ad079d1afe34f86bb07421afa3eac0cd18891f361db83bb18261f0c3f7830112291f1e5e385f68c6b18c431a47c3876e0eec3dec41b05bd1eae1b482cf09d51536017854c8f330a0461d47938b0a2fa23c7c50907211e2e20e843c8ef7107421c472588360b8a390c42505c916962d280b4898313042a0471f89ba2e3a364c00f05c51abe0ff8beb04ea129a317c65309d516862eb85bc841705dc10540b78b4202da2eaccfd0c5d0f0620d843c807717ec32e402383fe176c2dc40078076008c003409b813a02d460d81fc80bb0efc0fe40058f161abc3e380051072086c10a881d103e33bc40b805d1032088414c829d052e076415087210d9209d4261872480bb05740b2835d028900163c586af0f8e00146778816800b1e2c41e86af105e122c3e380051a0e1fe414c829b041e003404d80130782175441a8cf507020d1430b85a500b917563c5883d0d5e20bc24587c7000a341c3fc82990536083c006809b002617542538517052e1ec45f087c2878320bc24585d5094a138425381c30442159c2b88165104e0e6420a877b07821c7c1ee83e1084e0b9c41987bd10551dee28b84f30b2602dc1a2811d07420eb4418471f84420f041ee83e105de0f3c41983d11069175632685a300bb02dc08e8062800b20f4417848b079a1e4c40b878f106a001402e84a70c9218341a2838117fa209c01e84150ef501761e683c70a2e10f2002c78f106a20f400287990ff2084c40e881f079a1e4c40b882f09160174252871f1031017632785d50c92005c3c988170442159c0b2877b082a209c0228cf5072a04f402e80810f5620623bdc5cb0f26205c3bd82208f1f0f343c98817107a20bc245822108221e3c00287990ff2084c40f851f094e19242e5877b8ef6071a3c7c3cd107a20bc245878f0c9a129c28b87cc8f1f122c3c747cd85320a5c28f851d0f87207c42188308f1f18541a2838105de2ff4413477b83b22062357c6af042e20f411082110ef61e3c40088970faa2224245809f19de1ec44268649082218342dd834307ba0f8c1b2888b05ee0bbc15f88930612223a3c7c77b04221abc10c8217107a1e3c3e1880319de1ff43d287fe8f1f158421485670a821e3c3e6809f091605740b287d702821ec4324864d0c1a168c1a28bd9070204941d687e68f9b0a5c67787cd109e21243f8c51f05421c0a3e6c09f0916088414e82970f9a219c0ec87e319ca1b623f1c29b053a1b523e6c09f0f621e9432685a3016a03d43bf478f8fc622ac67788730f4a21523bdc21104321fdc45b88a119de1dec43046af84321e2c35788a28ef71e9443e46af8d5e1fc444f8211116a33bc42e87a510f51abe357877b0fa9068621f81a08ef708443eb8ceb0f9a1e943e846af99d620f410b82110d5e1ff442a884d013e1e3c05a80f50ef5) (ReplayFast.packedGroup 6 0x346a07bcbcf0b020ddc38680d902f6115422883cf08ae1c142b4862f0dd2091c2658cfd095a18842f185fb0b5231ec15280f703f609bc0598228979f11340388457179e346c3534bcf8e2a113422a840d15ce03c42c08c8f19712f1e2b28569069612d42504bad87f6138a317c1a50c5d2b9e0d281be8c5f081412045a78aba15a4317449f9a1e33b2194c49f079d01a6228845508ae00042ae84410ad2199431287050dd20f3c19485a719660ac4345815902b60ab40348bad15ce2ebe1a583748b4f1a9c37487150d420fec2be8d070cb6169c5e3814b0d15189664c81a50c492eb6161800f034e33025cec28705592dd6098806296d30814121462f895e13ea30cc4c70c3218ba574c4c709d52b9e06d870c95331a3c0f686e092cb2594345495792ae11fa03fc07f02e52a462ae86648c0f011c0e84305870a181c182430780d6036e06d82b509960c1a4cdc99b06fd2a3631a81d1008e024252fc3250e09267613b86c4929f15a44a781b300560dd24cdc3490e3d259637e81ed0db9255e2258334800300042038c8091f708045ee47fb86ae0e6236fc28519091a8638a824b0dd10006000868d87b20f440e04689943e13945114651925e0b5450f463f8aba15a427d46098d1607c436e43078c120c1a31ec3ab0a85138e1248d0686d303641b4448984021e62232c0d704690da615a84c706d10c0e1fd830288b30ccc45c4413951a1a3436f86fe87cb1a9435081ef0d5108e611c89b087c7132412584ea8617132406b8bd283772eb44fe82ef13ed000638980011a0a15740dd8a9f03eb1bf401ac1ef0db900060dd8081061606341e283c30aba15a404a83e3153e070420481f508b218d4039809718be056400089b1006a0c4c6014001831a07042048d110afa06dc0ce83d307f211040c985bd000223f447d8b41173e2ba423282cd09c618fc31e83e50c5a104c24485ba800306340e084090ad200041898d110c1618ac36c824d0d4118ae0f786fc8c170bbc59a4001831a06dc56c8411000207bc35282cd165603d41bf8a5f06b60dd20fac18d036e157454f83e3010215a40eb845700e2069c5ba809718be234c0ac80350002104411c40359a322eba000c1930b7a17142e085cb0b32174c0e381f5000200d4692824d1a2d0f8e194870508ae01cc36e809703de062437e42b987c60ae20e2c1c505aa18aa0e2c99d059626f207cc0f9179e13a20ddc30b038a06ec389442b81da09120ddc33b032617042e985bd085615740dd8665031a182c22b868b08c2255c5fc460b8b96118414f83c5078611640eb81f50c16266c041896503c22462305c92f036e069c16688d3140910ae19d81930b82174c0dd829f06560f141e189b1152207d416681d716d211641898c08866f06340e043038afa19420d0c1a10b7906ee546845703ae0f1469581930b7a172c0dd8337085630245de82e3006e01d40e38b7503c506ee0dd8409153215f41fc8a8d08ae34ac344844108ca19143058337144226c417882cd060506ee54684571a56075c0c681bb03c21fec22f8337143e307457347fb88ae06340dd81a711a60cdc4d88b9d059e2da2344c6f903e61a220e2c7fb03892dd622b81e1034e234c56c47fb8aba19ae33380608c570b345ba45e18ff6170211cc2cd16d107163898a8d08ae0cdc54684571a56075c185818d088207040db83f907a610240ce81e1034a069c54c8d291a46234c2be84c90ca22b64674818d078e06442de85cb0c5619ac07f822b01aa03740fd8239041e178412a863b038a1044232466b818a19aa695c32f06521a22694ca8d031a07040db83f90812069454c857d1a461944674817f00c1349e4c08d25859a2caa315c62b006e01140e3841117012b6656c82cd12c9348e37381f30d0534862ae8a9e8ba317442df81929a3f0ccc04a44c18aca15742604d1d858601e40f14d1986fe0d5c1ba4cf384ba08aa66ac57f17a131be119848d01352f460bd8c6e80b7010402d4ac1808a017a4ecc9d905e22ae255ac2f705f22762557cab515720bb45614a9789922f445e349bf8afe05ec66a499f933e0b2c4df4a93805a0dc4162430b86161c4a323c4c901ae191a547c00919e528c6305865a80b704bc02d495783e200cc350494f861e00bc16146ad808204bc031430b83361ab42ae830b050e300454f818703820f4c68c8461129e1a9c230833b12ae2b0407a8a3106be2af428e8716929f253c5498a8f06710c2e356819b046e07041858a970ad234645578a8d1a221bf40f782490d421b540c280e11862084c07f4aa585de2a92557c1b708ae069c61c8d1c92bf2abc4af4d1d88c20ccc553c957059a2a9a68dc18519e10c2e0e08a971a32118411b83c5078606dc68b824d04961b9c0d2845901e2346c187830b06fe1c7c1ab8ab49a3703c44ab80f506fe28c41098bdc9a2334443804d19836e257416682d3155a2afc187802f18712a5e68c8a9699ab32ec66a82a49a33253c0db846115260f141e18d1908b22a3e1878a8e9a33115c0d38c39151f0b345474d178e0207bc12386e1034a1bb2351c2490d4534460f786e0846f15742b484bd081213ea0a6c6530cba17742fd8237029a0a92400c2a5100217d267ec2b506d133a635281f30ce932361d58060954334440b48090953f06246004a998e022a560f9868e9523288404189b0951b))) (q (q (ReplayFast.packedGroup 6 0x234c65781c30129077e1ab837f089a15a468c871f0c7a2a440e1c471037d04161668afa8127041431185650aba0a4425d8b6b0c4215041fc826f0aba2a7c0e18c6700e6024a0e1c185038618f419180010dfa11040ef86c487372bb4166896885472bfc16689748523041422a8105030a0a4430c861b1542246414585de8523131c0c28569037e17ac148867d0386315c4c44105820a115c22886231a3e3034199800114be302a105c32b02530c9438341058aba2a7c3118565020a12ec5b586210a8214fc1fc826f050200041cd84410dfa1b1432f861d0d8a1bd40818569012a18f40298129107a082c0fd85ad0b02090c2f986bd0545187634f861c8a9732bc62b410581aa188c2a581048d57127c352454b898e15942ae856906fe0ccc261830f0a7e34641ab80ed129e246444541058c4602542a580530c7a00042ae8a9f0aca15a408284c30486150429f81fb04de0e6c09486fc820b025402980010aba2a7c31185650986152c2a0853f04de0e6c1d286fd0e2a041436240938666024a32fc32303bf077c38941298d3e1b1437a81030251077e2c087c717ed024e0c280930e7e077a0bbc1770cf116ae0cc80148a9715942ae828109861502094c20b0252152c2c085ab0cbe1cf2351c49f0d461aaa175c9fd05d62cea082c1770afe0a9c10585f5020a040c3948657175a1cea363c6f70d8d2ed61fd84689763066c21c4b8f8b020aa2394c10502061ca2311cb8f05ae188c06ac28b0aca157406a4623971e11b45b5843308de112c0e0863d012a0664031800f11a6188a5d7c3d108711cce64084388d7b1ccc12386bc971f105c5bac68d08712dae2ae856916d1282e1668a0a8fdf1fbc3624b69897613ea37bc2710ded1fbe13886f48f5703b42158b690fdd1cfe0ac81690125177e35881c381fe177c0e1469f82f605dc34f46cd8e7e09cc13b86cc8e7f1cfc13886d2869b0d341bf461b8aca157430d87ab0a812a661788b34937b0e9429f40ad98560bfc05641f593f2020c4c0410b83ea042a4d9c39d060926be57281d9159917ae07085ea931315c42b78a9118c606ca3a4c2cd13111ade5b582cd13651ace2da83748d630384548467d818a30f233cc4c90492200215cc02505710af615e80308cef19f4358867903de19da33ec6b70cfa07b4359473787ae10d22a2c35d0a890a962bf82a48d9f1b3c39b82750e91118e4d7846308be26c24d7c9af08c226f23a3c57f0e8d20062bf8800952300ac281490381d2330a3d5c3d30c311d761f782be8c8300bc46946238c460dfa31ec1591531188e2b48baf1899187635a81750d9d186e1e886188bf315ec3ae45eb81be17aa281c5710aca15bc2ae85028be3107c17145ef80e60cca2f5c4c7179d177e2b8856f0b9b010401f81728b6b00a416145b380822dd22d3c04b02e5140e61f81b2833f2edc0cf801488ab01c422a44ff842209b2263c3e707e206fa1c3c0c9018a018a1c2c0c518850b5e0c2838501c20b5a1c2c185089211341b38471038206fc0cc81b3001e037c07f838500de319a1c2c5710ade02340b9812b8256018a1c1c15718210406126810083eb2ec4293410780da018a06dc44d0bc5008e10881c08003000401181f5088e112420585a7079d01a619483748047008c0fa837900d2041c06d847106cf317c0b4818505af033407f40db830a112422582bf088215a414886dd0dd21c14386806b11720c8c06d4107820e01a44b241f583ea1c4a148c0e1186203fc10b81c083bf03fc05d80c9198d070e0648062833f02ec07f4183818a05fc5dd41079522008a080c0d9098e05ec2bf82770c822f442fa861d0cae1eaa011c6a70e2a060c0fa8069000215942ae80230e261bf436e844b0afe09340bd8c4d0e0a040436283ab0962150c1378283054a1bd42fc85f10bde17ac0838711069e2e3a083c2d7020e140c5f8819f070d0406225870500d631340bd824d0afe0a3c2b2855d0966040437480d70386150c1378281054a1bd42fc81031769070e2258705076a0e6c1d28711020a0b5c2da85b30c46177c1c18235033f0cf40fd890282033134259844b0e0a15a41028b69178e240c0b0870d067a0d3c3cc83670e221bd430d839f0c460e1206ac4c30c79008e0c181f500d2000422085690e261bf438b844b0afe09340bd8c4d0e0a0ed40118c030dea09cc15285f10522132426386e90e1a03b45b44023876a121c37e817b049a15fc14787170dba11043628277054a17d42fc85f10bbe173406a86e901ae13244df8235176a0a44316819f020213fc01140d580d615942208569040a2da412080d502c206745da81df0206070c13686f49807043413f8c02953305a404b41839a4201a40c189648bab2a6438042af83da1b020c1c71503ea01a4000855d088215a4389868b0dba1a9c2258179052a313438283b518020ab40ac81830d8a0abc14386f50e2e040c2bb850116d21ba406b84c90ba90abe2ae827d1806055c1574c038aca09a41048c4c979f06cc0df488b8c3206fa2d4c40d038107d603485a903e917662cc85d89073105c21b4803821a09fc10082688c4315942ae88028c330f9c20645a99a4216a22f1c417087116a603486088997114c4454069889a01a438944ad841209a21b4c10d0f3103de30c836880d3000403486fd107212b407b86a6895b01c4226845588ae) (ReplayFast.packedGroup 6 0xcf41d884f50eb10c5e25a833c86270c641cc860085771d8418f42a9867a0d745fa833d07620c8c1548313062e0aec25a841517890c5e19e84b505520ec418b832309961d8c18f431798120cf2189c33d096a2a5c26582a907620c8c3c742a997ea0c8c154839306d61a5a154cbf50552058c18b847b0ac60db41ca42a997ea0cf419184530552158c2b28493067a10543b242a997ea0ebc1918349072a05840b283130ae60dbc18f418f831e0274309403b855200ec273447b80e605bc0b483af064615cc60882bb067a0c8c28683d707a611ec34d4c1186ea0e3418c4c0389ee300a606c2f5181903e612580f88ecb0ebc17a87650ae60e24606c2f7121d1d9617b876498130f4c601445388a60aec18f4c0385a2300a5e2c32b179a1d5a20ac3d708292a5e19e83d705ee0b9c4764113822600521ccc163062a0e62480c24b152d1e3e300876380e60cb434c476182d20dd23a8c16307311a5e18c831b0aca325a1c9c3910726159464d4465823231aa19ec33d076a0ecc23287610d2e1d2c3a8875f86920e943c746978d2e0ddc1918bc3067a1d843af833d05a22f0c1d7855d0aca15c42258a0f0ec51d8619e82d117860ed41d883af07660c8c3a9874d06f20ddc35d87590ec218042ae85650ae2112c0008a0f10f1119619e82d117860ed41d883230d2e24043a6837906ee1aec3ac876106360dac232476187620ed43a6815b00e61a6419780330eae1d8412688cd0e8911961d883b50e9a153c18d860106de159422784cb0f56128439881fb07c70f8c5e2846492031a5c48082d106920cf45e1832304162ea43b184010a1a0e0c1cc490186462f0c19e86970ebe2f0c19e86970a2e0b441d7855d0aca15c42258377141e23a441c82ef12251a5e1d98323067a0ed43a589010c0201cc196869692030ecc1da874b089630323b1c2e711d11d7e18c860106d60aec0b183990a1b143428883ce8eab112c300433d979e0bd419e43718a42130219ec37105ee0be448787e9008a1d5419e8363002e2e9a3aaccf508360dc43b1875517860ebc480836d071a2f6c21c47558ebe0ec41d9875305b60dc41688bc306461d54196869718120f3c1f582f5121130261c18bfa8ebf0ecc1da874a86e30dc43af8755876a0ecc3a5832b065a1d54330869698070b24467475f86e20ed41d98c0307121d2c18a875f18123036195875498130b441d9832d0d2e0ebc19182f705a61ee43d98bdb18be13c41bf4c0386e22ae61d883b30ea51866195875686e318646018ab906e22f4e02682e4957318641d8815b076a1d34191815906ae0c4c18f82d306de300c1688bc306f20ddc35d87590ec2092c3d587308ec315540a781530a9e2f4a189c56906260dd21b8c61918062ff4172804905f20ebc3b0817306e20b243ed475f85a61d7a30ccbcf180630341bc8377074a18641c482f705920b4c3ca875f06de0ebc5ed87b88c330b445e18323086a186417b89128c33103430c8c0907d62ae2606cbc305a2300c1c483af181a0bdc17c87f30fda1d846048bdb074a10d2604c3e918112ae655c8d18981313541e74c0397ee0b6c1da870497ef0ec438846158832106c1c8441588360f3a16cc6150c9900f61da83b1007a105416c4bf587661c3209dc01702752fc61d883b309160cfa5e1cbc3179f0b4c16887b297870f4416982f70f712ed601f80450c012eb61d883b3013e0d025d3c0d100c504ee09d867283fb123c0fe4b9d8b0e0ab25bbc51f085d2dae14d84d30ae51c860278720966700bc59945478516151a5abc4d109f52cfe5d381b296670fdc16149d5889a2f244ea81e4893729e41768a6c892f126c24b857295ff13542b9849b06e92bf603a8afb84c63282579c07503cd275603a81d28ba330e41f585b5005e2f220fbc5d103ed19ae2c6866a8923124c24885728aa702fc0678c5289d727542a984ea8bfb0f4420644cd899e13341e7459d865e16042fe859d19a12bb62c48c59099a12ac27d408b82fa022a55cc169063d022e5fa808a9547134c5514aa182f2328a338c671171d2a4613f8ca8951b0afc3ae8a1787e615ca507c91b08191d263a48b3293c315340f484570eb927562be8bb492e706dc1f6840c92db04141f5840c929f0f2c2da49358786342a014c2c500521802496c5650ab211f2469c5650ab2201423e483d8aca15642404405880a0ffc60748058802101c60747ef88161f1e2c484828d9f23340ad8bc88d9b1b3436747478afa1d1a39fc587173918be26b862e88cb092c232473d888a31b2215c4dd08550bee18788d285d30bec17489f68e772bd418089e08def302417b86f68e531ca417b830113f11ca65a082f913f91c1e20f82de8def0be41738a168d8f0bb4507469f93ae0b9c4ea465f80e20242320c185012201c454646238fde1bf2310caf305aa25a230dc92d059624d22f9c2d5059a2dda2f5c6c70dfd177e5e187248b5b0b9c17b8ab8898f003440244c18916129a082c10505a60b244b64105820a25ba259c0e1189d1146228845592de0b54585445185a20b4c4b944418c7a0e0c04b88b70b690b5e16b8973059625b216bc2d515f90a462b2855d0a8213042598c4c83bf260416a8b3e8387070c4ca82d1131d070e16a80d585a62d5a049c09303860b5c06a41c388162daa06ac0930896188c2b2855d0986035429f81df0c82)) (q (ReplayFast.packedGroup 6 0xcf4166888c82e30ad40b888190faa0ee42b5833d0f2e1e8c1bf8b690f3905c615a838d062e05c41af833d059a20220b8c0f5056a06d40b8856f03d21f0c3ea83b906fe1f5440c856b16d2236c33b87fc856b20643da82b509ca237a15ac7f50f6a0f7c40c819b0f821e0c15a8789091a1d9c1fe864908b6117c2dd8d0d0f750ad647787830f6a1de440c856b0abe13ec3e183b9077608443c882a10e820ad43a148ef903215ac2af84fb0f861f540b6819d048a0a7a46fc2d50f81236e0b8815f077633c2256c4ad079d22f600981d290e304fc1d648318f820b3446d4819871a0d7418b41fd846607f23fec3bb06721ff23d1c2c9059a1e8a3fecba910e11fd616a87b48f87157c0af8c00876f0f341e38438871b0e3417683b68f3b0eec199438d8f860e321dbc3b707760bd440c43b785da0eec1db87f505be1e7417683bb076e1fd416f82fd11de0bd423a88de8feb0bb43fa841b0ffa0bd446f47fd8fea106c1e482ed10621ff445e48478012211a3fec7f508ea1ff23fac38d05fa0bb4477438d876e0eec60982fd05fe1fd21c4c389071912f60bd88a90cf2067457444af897a12bc1e7430b82f615fc1854c03852e163424b45a781ea169a468c09f068500b601688d095f7013c21281d08b43043414185a095e705fc6238140942f01ec00a49bf82fe05840a0810f80ae01645db40c7874e043c06349bd800602d2095c017025505362bf84e3049213240a6412b808204aa383c3cf0c8610321f7c3ef142d18ce5de86330e0e2bca47fc48d19b1059e2b2848282cb05940b3439386460e4a1dec5091379039607283bc90df010c57d46b9889e1ae201dc03b10dd1e8601d87a091f300ec47c48f7807623da44ac03b112920b601d882c8fc300ec3f048fd807623f246ec03b11b923ce01d88f2918300ec47f464780762302149c2930c8d26261268cd487e30fc44c448a9848e26fa271c57f09c5051601d88a8818f05fc063814495d30fe40de41a1804a0682419c36b0a991f2e03987ca89eb2ba44198cca89df13bc27a8572960711bc23b849096032c0417a82e716052c0658082ed16112fd65008b55024629525e7c0ed09ba34624f2c9e506022c1221ac3d108692f1616682cb13292d9e2458cd892ff2d9c4bf4b2f859a0b545974b698b12102c27d45e78b062da22dfc5e70b7d2f0e2b285429757134c1224b5b8ac6150a515c0930901286650c8c448afb15f45154a9981261aaa54bc09308f926865ad82cd13412a5603885fa94570fec480457b86660cec0398320811715ec045416782ce15ca4fbc48d03fa176c32784a4868f0ecc1d8834693b3024c5f649118b160ab2465c2cd1409200e1778b7c8fd705840ac81448f5f112c18c454980fa15221d7c3c307960ffc1d7479f99e608ba3c7cc7313b11df6299852b0ae5042e13a810a8ecb14b440e476392220c043f541d58846098c0ea438d871a0d8a3b0c417083215ca03fc5cd00fd1d6661783cf083a079a3abc417083a2fb235cc0770d7112de25584b7079d1c663808a950e31053e2c4814e8e4f10743934753850a30ca171c07300da0b8a3a7c47f000210f42c284828e97245403147458ab615a4241473983b21cbe12b86d68e4f205c0e7804703d11ae616e86008d5701c40f446a380e6112c19886008d2f107443946958b0a318233dc00108f919760c38bba8caf10841c482e48cab0c2459946338e4219b4170461987960f1c206461386120b0a2fdc1a503d117d61dc8c888bbb126410745d1878e10d22e5c3d90381169e245809f19c516860c0814489d715f42fa85f70cae18ec275458f8b1a0ab2256c50f0959161e2c68a9e8aab14b446942ab84fa0aaa2a8c1cd008e169a274c4e914560bdc51141fd814207f22a7c0a10b4207f2292c2f905e22ac2274c2f906022e7a273c41b05c9124e2018409079d11ee2b1837488bb11744fc82e713ed117617c8a9887270bdc1c9429f853e1aaa229c2f906022afa1dec203047d0ebe626847c8043008407a8cce853f0a7c35143938c960be417a8a2882fb05ec0be867a860f111418340398072163a1a2c47508750cf61dc83bb02250c5e3d783b907760b5416687b50226232a154c79f09810a962458344838f00e40d0c193034216f41de85cb038d06860d0819282a7163423e414f989a120a089c3eb057d03e608b8112807703e45e183b3076a00ec3a5833d06460dac1ae837906ee1ae45e783b507621d346648b3307d61434206839507220e0c2e886950e4e33fc019877d0eee07643c040f9876a00ec07c83b306f21d2a07cc03b076a0ecc3a5833d094615540a781530a9e1ae4152874f11460b4c07c872e854b300c19e403b867a0aa401d83170aba1564191835906ba0c4c1ca8c0d05b6058c1eb8bf508a60f3a01dc3b105520e4c01d83b30ea60cf41bc86bb049a092c3a287310b1a2f743ab8215065e1a6411ac189055500ee1c982a907620ebc11a875b0b0e16143a2803b0ead08d61c9845d0cba17ec32985dd055215641d8814f02a611ec3a28235054911ee15483b10b1a18621d7c39308ba0aa419e84a30aa20ec40a9854f0c3216142c6875b075e1d1222ec33d094615542a784e8875f156432986550bba18cc292823584de09dc13986d10e722eac40181fb046a1cc201dc33d094615540a7854f08ba118401d43938552) (q (ReplayFast.packedGroup 6 0x330a303cc1b0c0d045600c86ad08fe1eac4968c8901be2edc02b8a9702291e364518bcf10b901a6200840709ba2f74034878d040232623c6c18100b22c0a020c587008101a62c283df0f1a2514034455f8b0a28aa011c81d179606fc0d980230abe326a60cc52d07763062635c5850126120a3b2c19d044206cc3b2888c93c70614633806f00da067e0cc819e924b278c16689249833306462c4afd880211b423a83d115fa0f3a622c36f06312bf620d8601175113fe27f828c82bf0a5c0af849106c5079614e81e903ca2bf42424c3f988e2eec4374b1986f2137c506c491188903fe0ae816b01fd143e4bd82cd163105b60b6836284db09b42878a0c94c7011419049f581f616ea437c3ed0add144e064819e898f1bbc21c438f81ea309a18bca63059a251a130c50f0a26124a12ec9f5130d04be14c8173062e31aa020c1b7033a088465784c7080e1004205825d02ae05841c180410f9611e45998643079e04bc5f681b309ba1c7c1c78317023504be0b08157025e098464b84c3077909760ce8221195e09745f681b301da3224240858511f6326212ec19d044232bc437804300c6005c12e8585090205cc5468c8884bb326412e88fb045606cc25a8c3e9807300c1c1863d0f2e0064220818118722ed403144278ac6109a598c987059a2cc266ac56d053205ac1ba835b015e0d641154cab8b0a32ac0b94115822a3262668c2e71425316e62d84fb09a606ca131c42304c5109e21384d6999f02bc1b14ccb98c605ca08ac21104da045408885aa8b7716ec0314cc3888e2f12660c04304fe0732655c3ef058a135462c426384c6073a101c20311712a5e2c28a96994705740b780909937326440e8c6d04d932662c3828c82cf15640b3402d805a0b1264bcc890b76046a536c3bb0add14be2978a6c9913023c046817097d32cfc056460799ee315c5f481810c0e0f242b74c8788621614219852d190b135c0b94a0b895e13ea30dc61b05aa282a63dc28d08cb0eb41ab846498e713741bf4c7186c60d3400a4c6d883231ae28783ce89b317d426c83ce98c70d8c1b6837e97831a5c13f8bc0988b125c1b14a0d8a260f3a49cca0d059a24e2621c01918b929b629b817294c30bc453649c9939a0bbc4e4412f84c204bc146494587de0b0a26dca61059a251226bc4db09ae0f3a210c42102e530fe0e583ce987b0d340584c33879a137a618c4af083213ba615c72703c9307620e83ce983317d41bf4a8d86e60dfa29ac52d0a6a05ca4c5ca8d05a60b244c54c1187b21d5c21e4437886e17f2592cbdd06fd27d61698b408ef3056c0b4877901fd25f64be82cd164910de4638436925324a416689f4981b2c9c169897c98170f2420c8c09890a17f2601c15d02de025a5f7c4c3069a030c1b14bdb88560dfa3d5c5610ae211f2101c19b19f21534599802f17ba13743d5844f176a080c2d5406580ca10f25e2c589095e2efe26684fa96d703ec07e8170941f2f1450746898d1227e25b3c6ef0cee10f25a8c26b0a26117a5a7cbbd0ded1c965a78a00809b0134392463f8c7e12725a7c0870106263a0a0c16302b6154c0a0491b8b0a19ea21bc91b086d2ba623b819d044206cc1e4881d07762ba462a822896970674110849904761bbc1e74b3f875a14343fd47618ec22d62581c4dd01da16ec66148df87b2237a256c1cb08bf066c256436986ee15320d8c5630ab213ea086c137026205c2077c071053a0164086836908be06c43b980e7176e03ba57fc491093208b240dc09f10352ba61eb87410879283e5a782d5131520c60bf85c88e8310cc2c287410a5220c20f0c29d03c20fb45074a8d96960b344c74a0f881a246e26683b891df14c424848df8eae10e2156c58f055a162c20648db87da0f44599854d06de1a8c19e850d19e9231e20c82b4918b12bc31f488d877606ca41dc5bb00bd20c61dd83ce904b04240b848198d0e1a0c124868e9013024c1dc47fd80a200523fac50d07211f562ad8569090103be05380ee8f872eac12283e908191f061bb83750ab6158c2b4856d090217320d0c1d903410e3e1c781648f770334114472d85421cb23dac50d072d1ea608a87a3822200523cec3d110751e5e2af8cae8f27066c21e479198160bdc1738b048f1b0cc45e6478982b631c23c1c589081631823bec3eb15251de605d80c918a51d4616d85110ea20c823b9c02b004e05c23b3c48b11a11d864cb82cf16a11d0e025817082bf057c601402d82be00b21f7c15f07dd1c1e0af87068e83057c58144ef82be13ba03fc15f00fd1bbe0af87608cef057c3be448582be12122a8c15f0aa117760af85dc8c87057c57f45cd82be283a2ddc15f0b99125e0af84968923057c248457382be2a322b7c15f167d15ae0af8b6a8abf057c46344ed82be246a272c15f0f2512660af849888bf057c65540a982be02a21fec15f190d0f7e0af86428777057c61f43b982be30621c6c15f09d90cf60af8bda862f057c5f742b582be2efa0b9c15f0ae505c60af817282db057c24b86ee82bf0e3418b835d071a0c5c1af82b502e21f041c6831702da0ee40af80ff06fe0d5c2708b670f510ad60b8838d062e05b42af83b902be15ac40c835f06ae03fc1bf84e109f60cf44188cd909160b34462417182e21dcc16a87b5067a0b344124171903205c43ea878d0abe0ee42b5837f09f6) (ReplayFast.packedGroup 6 0x2e9a198c33105ee182a198cb3b05ce2d02183c2fd16110bee0118b7d05e22872011c2f500450b4616889eb05ee279a168c2f906022c3212dcb2d059a260a101cbd1131217e20d7c2ef166d02ae055817082f721ec0aec3010fa104562c484fa821f0c044c340ef978e3132064c3cd084621bc0b940418ff60eb2011c2f919a1002602080090b0e1bf437482490e2a03dc011404181920102011c0ef0082162420581bf0382008c0bd849d0c7e31843588223189d002602080090dd203260c28bbb01c20a6c42180c9017616ec6638c66801301040c287cb0e0a161c37e815d0e2a00241fc84e30cb6187c63483790e1903be1b38040801301040c281bf03821f2c599810f0736000448d83db086610c40048bcb0c82006407740098b0a010412d852d008207040cc81bf040610c40ce82210e8210cc2c28185001206bc4f1819f128a004c07d8ae8821f01040e081850f9606fc1018b3307360bec4f1801908ee15640ce82210b0e25140878bb70086045416886cd141d0bee0008041037e07040c2867b07b2304421e881d0832096c5dd8b4b044608743dd425b837e06741108185111a29b40078c47070e315a101c041030a317c31e86e100da144a0aec40b0b1201040c281bf0382057455181ab1776088c62d415d808207040df80f70b1206140ae8023095e05ee0df819d044207040c2881d182206cc2b789bf0a95057663284830dc2140a020c587040601a412d8203008216140bd829b02ba11c4639880502e505ee101825b07f201042c3815d08ea1a9c37e880502f60bec13787150cf21ba217dc5850a890576020855f0082096c23682030802057452f8893060d057612d846d0406100402087cb06fe0574121425b840601042c3825b053e31ac1d78a9684b7080c020858504b60cc41d78ccd08fa03a417d878d06fd0ebe23783db037d0cc6635804084b7080c020858504b60a742268c5118c206a4183c24306fd096e0208585037e33e4376804118d611bc0df819d0442080c67c837f04860fd433b84e5035e16142c38c1912fa2fbc57480d10c45090e219858518b2303c2fa4203808203de20584cf0b0a1eac66683af0c7e0f7c25b4041808231442c3820301ee069414f40f7808231440d2804101ee080c628844d1796161c0da81a706fe090c25e40f7808231440d2820300822f2c07b8331177a0dfc62881a7089a2f2c0e08243182206643a581ba848701c414e81810c0e245412d40f7808203dc23f4203881601042c4844d08fa03de3ab85cb087903b659983eb08560afa020c587060e0104034c2030d4d01062c386fd00820cc40348b3304861a9c191830701da0fe45e786dd0e2a1c5c38280f70e1a23ec4cd86f513661c42034c243060e2f6a020c24305360c1c076806915de0dfc000842b07da02544c081b5059a2cac599844111b62ed40c0804104ba018c17e8017167a0a3e1ae822e80d3090c14d80ed0b0e297c330863d012a0e0c14787cb0f2e15340c08407078215642398069192e3032121c30701da0fe42c3829f0d4e090c19183310dfa111438a86e9059a0c2a222cbcf0dba1c5437487051a0e28c439e424381da11141f68242888b0c1c2c3829f01da0a3c52f8aef0802000404a8981036e300c692428f81da19841f5844b012a300c0db42438d5a1a8c0d940ed860e161c35380ed04071bf4126871481db080c183833109a20a3c0df8b330382333438b81c506fe228c076824318750a3e2688307040606fc1988b33033a161c35386fd051e2f3c36e87150e2e1ba438281c5099222a465d83b5088a14642ab44d1860e080c0df847708de207426881c107b22d2c59244d18b0e0c1c0df881d033a06cc0e0800f0f26322c20c86a70dfa1c5438b86e9115209bc4ce827315d9080e0df81c104060252183c40b095e1c243878331103a1624191819d04421d140e087930dde1344183470f88fe20bc0a74709881606fa004c19d044206cc2b78c0f0012315c2d9854287b716140ce822107b5136626c81728ddb19ec16b46e1833a08841c18772864b1bb43708709064a1c3a2a2c54510b912f625e86a6860b0c1437844bd8dfa1c5437484bd192f267437e4c8580ae016400a4c7586fe0d6c38f4c3b92fa147c3a44c1b96ce20bc43746a3995e02521e0c6a307822f324dfc0c5137e19f24cec99d0e2d2f3e2bf85f895db32a437a45e78a5210f22f0c5e10325133e57684cf0bcd2316223844911890eee11083ba860f1b74374870d060e1c12505c3ef00590e5e28a83968e8b134c3778a0a829f16243a2814f07ae13ea192c325060d1a7e17f82f911e90e5e3fd83968a4b149434f498593ce0bfc58442d1803230ea0efc1df05a60b444c24b03827e19ca564c2ef159128ae465892e92eb108c0e742eb884605ca174c2e905d512be2c483af199a11f427d8447095d15ce0d88b570ae525ae16a8974928b19f42dd42438422090a437c3e909bd144e0c28513189d03be34b841d194a010c21e874b01de31421edc1ad07b521762c2854090870314421476595ee0b4c4b546ad87060674110818118ea21ba1edc4310866303c64240238b12102c0df819d04420f6c1ec846f0d5a05cc2b584cd0eae008a356c52d083210f2011c40b037e067411085890eca0024007802b035e322c57680230d5a315a1edc589081612741d7863f07b6))))) (q (q (q (ReplayFast.packedGroup 6 0xc2407685191432121c24b8177894e19342d180b9016a015404e809f13e105b60048475066a11f4184812f85460c044924117851a04bc1368afb022e2c62018c00900a2016c23c84750be206dc1ea84710802066419a8031098605b2018c0ff0cc20f3c3c48c4717d20c2416e8bb702ee00c42c3417786f219ea076c17306de0e4c625820101d905b66078540821f016c23a80090be2043a02dc051019a016c20081b707aa014466983f90012311c3c480ff02da05dc0bf818302862bcc1458831005a04140008819065a28ac0418bf908e6306a0bbc1b70802016c0288789179203fc62383d519a605dc1088c4b03b600040fa847304b60a343c5826c83eb20f4240858504ee13fa0edc051036e05dc1088c4b0802016c3c48bc901fe311c1ea8cd3020a076c236847303ea0a3412dc5350a7a2c620fac26d025e2bec1b7802883b7084410f83d50faa20f40ed85850e0e2f34240825b0941076e41e8009051a13fc57d8755175211944c2417787f206dc200805b02da01443c48bc901fe311c1ea8cd3001207d40ed8177182e19e43ea417790320a4415086c30e0609d40bb86f085231c940438089125509de57d86f683b7100402880ff03ea06dc02d87891792311c66981db0ec907d62c281f508da198462c41f58b0a0a4424041db8d9a10040bbcb5108be2bec20e86f682db01443c48bc919a6002444a81f502da05fc0c18cad15e60a2c137865b0d021a1c34786830d0a1a4414a857f0992138c0a685010ca6076c316416d83ea01446238cd3001205b4137821118961a1c347867f02ee1a0a0b6c1f50012196c00086870cfe303413b82710d221a142c28b5108be1074240405b836e006420083d500a2334c004831b08da11cc5608325043a087c108805b178227441f0878901fe05b2192c1b700120c6c1ea80510d5a1a8a18dc1b7003212c4200805119a600243ea8c170d8e087402d878901fe2f242f8867d198220c45db8a93008a0c6c5d48105064a08e456c8ac903b21b2636c82490da91b1e02886c7018a17c2363c051036e0064258840119a600243c48bc90be219f45db8a931886011418d810514be262c11c8ad905422b240ec86d8896306dc00c840107aa01446698009096211b42398ac10d8e311c3c480ff0d46087c1088bc113a20f840b6c26d0f6a0a340bf883102d91b1e00480510d5b031403046a388e611b42008009188e1e2407f8661079e01843778183106221ba33dc0ff0cc2181a023c0470e8519d6248879e8aaf0cb434543fd87fa155a164c2c905a6254a213c427123d186e0e283010c3519ae15f82c107921b22320cb2f12fd148e4028be480a301440df42698c0209a403d82c4897f12fc33a42478d4e1bf412386e8897f148c3434427924e248c498848f0466026a028c40b00a10af620f8bfc81d703ac15e425b86d61d72028c1bf04b6014425f837e84c700fc53140ed885603b416283110612003c0748999084d01460288475119a055c48c86df00121cfc335867881df25840ec896680a30dfc31c88cd02b605640ab81b71232163c10e86df0d9e163414b840100121cfc108821f187a03bc2408335057a16ac131805106120b7432183ce84c70a5c57d8263022e332a31cc6df0be1096e0df825b08ea18e40fa80090d1518e612d846d08ea00240db84010032017c0078bb505862ea4693425b84b606fa217c92906022cc215ec07b0579096e217825b0012043e19a868b03761cec18489290106043a217c72904b7002422d81b712321004320821d043e08441bf89d106c60dac1a583cf081e2cc412d87490a3a10bc31c8631094e123458a82cd12ed196e33d89688c8306dc00c891908020024258847908e20dfc215806110d2310c02f80d10c82011432d85dd035e0d7411442eb99de0bac43944b1836e0024258467b85a62bba33cc43d0832106c0208022809301240b8466189321244114464b8c960bfc1808b468c9727f417e89fa839b1b0c02a8686822f192c1d68465022e0732325c46512ea01020d7c64b05fa06ba32dc89f05de223a325cb4705da2cea320c12f0ac632a2147c35f051d12fe215829e89631ca419880191581044e25884bf079d029611380a5045d00a601481128c7f0bcc59a45bf98920ff461a425384a616fc0c9462385da2c1230fc13d00c10fce59983f28c17002419a4607879e21bc20f402d87d600b2064c0c9039d07d661481f515dd17e627683ce8beb135c12243f388560afc47583f304891746162800f0ba117c600480608ba3002468182c48b0f039400a455799060f3a1f7c27d0b1d0e4e0b983ef09bd029e053820e84d3132c18c426784ce09a40e487a285f70e4c32540238046155c17d455f8d8a040c37a4453956a114a2abc2ff0d8d02ae09c813302e1029e05380aa8a97002421d43f587ea10ea2a2c56d0ac213ea28cc9c90602298216fc41f05bd144e20f82e48a07140c17e82ff13d5140e589830113d111f623e89e488a7114c4eb44d18b0613ea210c3ed0d55107e20f8420889f17c422744cf8a761cda263c583177d12f62c18542896f04243fe44af96aa28740908a7088fb0bbc17889ea889f301c0b944458cda30d42a44441869e1fd21fac3d70a62131a1efc3af079d0f061e685d08617002446f424d849a0c2a1ddc44f0ea10ebe0ce83ba870f002467d43678032) (ReplayFast.packedGroup 6 0x46414085be80ff211c03f806089eb01942a1843c80cb106403240fd81fa1d9a279c401038104ae4b184f515aa13cc562812b14fe150410b8ad315a208cc16a82cd15c22b5c1f58a93159e08d411f82a10dcd15065698a3701ea13d42798acf19ca08d41e144f589e62b140958a7f0102087c108821d15a62b8c5688a3704661edc2ec883489e704ac53f81b505aa2b82095c12b15ae0b344b1412b92c61e14562812b13be20cc56e8ad3071e28dc17f835f15bd04ae3c28ac510a2258c27982cd15ae0fdc4198a9315ba2b4c644812b071e28da279c96305a62b6a254c3d30ed5129629084a881fb122c04f84f30c62130405a84a50aee03d427a401781fa005a268c4d309a114fe4e8853d0a95139636485d489670c0445a44af86de282a24dc4af0935125629f84950a0e14142494495836214fa1f9c3f30e3d09962c68c6084130a7c3204207814a089c10382651881078e1d18716822316141e98529086211b447785f881b70f6408880db185504460cc83d903c61074088844d087104461ec81e3083a327c08884b30f321e4a021c3d90032139424a8697083a010c285828104122a6402f4209834e06a410483ce89cb00641ec84e5122a10ec004805e89cb113441c449580320f644ec886901b631da157c43108660aba13dc29d0b0a05cc2728c0f035227520f7c49503de09ea21ac839118e10d224ac02d00121af223dc6a10d4d10be17e8802866b00244ab422587d6184a024c319063e05a4024402188da11cc0068491002308840ce8020801b100423a841508f612c420083d708e610542368009036e03441128c1d066a12545a585dd001a0044434828f085d12c60da80dc88f70024030835d00450e7603c85488667182c19942038dd21bf406b8202860b1d3c22840df8d1612c406f8305073a1c5a1fec5490642058c0ad816908f629b2116c22d15fe083c1fe8c37103914c630a825a806b1bf401a87128a23289c1788b8886570cac38944ff89b20dfa259c013040e205a1f2c6e30e0607bc38d40eb805a00240758332878700b400483e484e307bc36082710dad0df62ae85650a810dd611989f6838b27041668b78802f005c4fa40c78c82283c16b80c70fe2071213ac19d04422eec623856e833f03bc1ba418580f20952016c843019a12cc0668c4f0c7a14440668caf06fa0de40048333188e03fc627818504ea066c0cf8043008a19b401686b1111509d662380ff030a13fc1e1402d801209d4016807d037d0f0e0048185066607040db83ed07861034336844507a61e7a289cccf045114460c284d78012135c04a44ff805a15340de44eb8e6a1b2c1d08730864b0c943884391999230d40e985110721139e1fd84ea89af17bc048417d82fa135c0bc869289c70e9c0a444d782fa1ad225bc2f7126d0c1625886dd03da0c12258c6fb03da1b6a257c2fd05de29a2256c061026e20ea253c0010bf6104a250c00108260a740b944658d3e1f9c17a87de83eb07d419043af875e06ca12dc2790da60e7436840878d320e7434e408584b6021c042445f9326020c501442f8292051c05f84b685930b2455344278ab62c621f0c5450ae5053e0a7847e878703fc61f439780122bf20afc58d02bd0e4e14d8cd4871312b45a8426780120f82104c20904cd0cd66368ca8841b02240938125138507ae38e816903d5048e10684ae8113290c594812313e5021e044808712650c961cf86c4863721a403080cb041d0b7602d817281db1a2c38981f30df90126076804909cd0b060d2842a81df156c07742af89ae1fda14accf9037909e61d18278852305bc2b8860080ab056c02a427f8066167213bc16d09961802106c27717e902164b8808513d107360b6831e81d703ac1bf407d99f219b40e6407993c201e403e82c083c7196410681e2839b073459983c31a3909e61cf875a84ef049409389ca84eb023465a42738a5214c42e641e398a6078a136c9cb05e2299a12dcb09143a020c4d642558cda1c842a441f580f606ca0e6c66d166619644a781e282ef05dc5d98b0882ef0bfc17a89e682db01dc50b416b8aba2f0a0b0c55b16b504d62ef87bc825b04d40968170825f156c2b1856909b1045e4e282f114a5043e12a827881df158c2b4856d09b103b620d8bd281c70bc41808b9081bf1c2c37c82730de501fe09b813100fd037601081be819323143e340c78be6267a02dc42304ca22f42ee40218816008202ac16302de282a028c119072d008601081be80631a2c02a86c4804300c4028805b19a611d42388479001219f40c180c502d205ac06e80df01c62f24063827f019217740878407080206dc2d580371032038c0b5817f02c200b40b480f1066a0c840768607092e04bc0108427060203bc4bd896104661b52010c083059a276c4e389ed013a0082087c40100b611c402880310cfa038c0c1816b02d211e40048475018a031c0bf8161005a0cd4190842f01db27440228b19141a144c0b9860707a60e22063c67d01c605ac0bf8161005a03140b4818315e6198419a886f0642031c15e403180620334028403180a2002402d847908ea334c0878789179217c40db80310422312c10f83d501fe311c2388819080205b419a81170a2e303c0b98be501da0734078837906ae21bc2438176839b073402a82ae82ef24e4213817703b70b344e340ed81e2)) (q (ReplayFast.packedGroup 6 0x1fe4324864d0c9e047c30685a317ae1d9c05a862906ca0364313854d030a16dc5658635000e04aa040c2fd171a0d7c55b81930b8a168c4d3808114d62ce407a89bd0b2d02160ca8bd680ff0bdc217405b8ab2016a03ecc5d001f00240074065899609a202dc56500b501562698902809b120c00584808053127420588c4801f10ec007830b001e10740e081b707a20782007c43b005210740e8800f175e1dec68483d9036606f201bc20d011227ec0908a4a805310740e8804b091231fa009c0ef0025009e0058c7c8047009c0118a74804f009c53e82ef14de252402482cd14c9009e01b83d1148200040138029102a0ba402683ed036d013660782b4806f009c0dc802914f629040008815059629942a6883306de10ec33b8362804f009c5208029102a2ec40008c0a805300dc4e78029060229f2024c309066500de4a4802914fa002416982ef14ea29bc16a82cd14f6299442382248053002c013ca7b05aa2522011c2d3129100861848d00802f2074417843d183a106c03e866d03e900460ce8221151e009c015810c801b002c0088585086210cc182846f0a7a00340df4013899a0dfa008c0110a5a10cc218801708de142c2948c0f0042004c00580dd07b60fdc28980cd041100462618023086610c42c2801708de002c2a1821d002206fa011c00b0381008600b846f086210cc0098585052e19942c7855509fd005e218843300160c12009c4cd09722da2006c19d04420d7c0064011833a088429e852d141a0f7a006c52b0cc20f7a005c00900160034646800b06ba003425880090c3e1dbc4e8840b08020f44236847508e62d9c030886900ca10f4417813702620e9c20e8c83095e071c024807f18560694116400d80160d7c258846d08e600440098aff002612c4006822e8027002c258835d045611cc205800b09620f4429e846d00220d7400b8475001210041e78065083600842928b670046047409c84af0632199c0c8845d0b8a168c014849f10320a040094029801611cc23683d1096200445b38025847606da011c00b0a7a11cc00b840107a212c41ae83cf08362cfc010c157026608ac12f8c010519005e3ec800a802702e4136400b80420f44007840108ea013400b800b079e1ae461c841b05da2682005c04d07a2100403280210962003c01b846d08ea11cc417800b1872004c1108ceb105621b445f81a110a5004e4178009092e04d401480228017004c007800b176a00940e6404d80120f4420080650042002c009800f08da11d45d48085176a0734417802588ca32aa010c40107a211b423a8473001200840328025079a20bc089804d05ca048c5d481650c021ebc0778054824711d41928016809b11cc1e88401004a0f344178113096200842368475069e3324026815e804b0024010806107a21004032840b08ea11cc1e78c590836021400b825b004a1b1465b846b06b6048c332828c810b0e5c0b7818280430344200808507a212c4032840b08ea1dbc19e818303da05fc01041ed87a21004032808509621dbc0c1833d081611b423a81ed00430dfc26e802083db2eec21341c786e62a345dd886e83070cf4004840107a20f3c20d847508e60e5c5d4816302b612bc3d7408587a2100423983cd105e0a2c089404d86b614340268395010a058c077831f0a9a06da0b2c46d08ea14d4172829082bf057c42083628227044c27a415987a20192014c8271419008600b84b1080211b43f783d108e60fe4004868b06fe00a4010836101a2009426a808502b21cfc121829f1125056638a86bf09d611ec38b89010a362d0a042c50d02ca2fea012c40107a20f3c62c85308043002423983d1080212c423687ef06fe00a43458363004a008429d863904de0a7c3538033040500a61a5836b06da0f3c1c986ee804b10041b184b5082a008a00bc01703062c2447a83d108da11cc00487ef08020214566842b02b212641e78c1d00c212c420d8ae5143a2af401481d9038e00945b241598856312c1bf408587a22d2c0d58bdd135a0b141668b64802f060c59e8b0911ea0f44236847300121fbc2008017053e3004345837f02b2056c1f7808518fe15144d786dc810b30ac18e87591666190a00bc40108da1fbc0c18b3d11ea0f4423980090cca206422081ed09ca06d43bc80850eb219bc00b867489cb036c0db41ed9612206447a83d109ca07b43738545159a08cc0ec8b1d15ca126460e444180122c2423687ef08e6199440c8401088231fc2728ae503b22b342a2c1b3151e0212220c779010a1a5c337418391ea11040c18b3d11ea11b427883e90ea60a7c06284268307151427884dd03060dfa2a2c8f508830f4419e840100c901361e58bfb009a1102279c66f09e606ca2a0c9bb059a2dca290c2fd0c4510d6016806084e70d7c3b7843519de014c00282730442159c14c8561053a08742a1854110ca2284444884d110214840ec82570e451506677822105320a6c2a0887d10c62124433823304ae1484395454199de088414d82970a8208cc3f181d910c2213c290872c8a83220c3d2884a886b33bc42b8875043a22643d288ac873b0044193cc8f044109ce111876e82230f5c088827285d30f4449a843485030c9c382427b8a9a0372138c2710bd504be1748b410c7e27e208cc29d086210cc237827b025e01e423b866d193a06141ce84450352) (q (ReplayFast.packedGroup 6 0xbbc3ee814500921f6c1668768828b0a7412e8145105a065414d4145853a02ac3f0802711fa09741ab88f300322fc430682ef0c9223743d8804517ce051214ec02711fa0bf447b40ab8156009c18088fc85370d5c47940ab860202aa14cc8c9059a1eb20cac19517e10a5e1da83b3057102ae01380ab11aa0bc4134c04911d902ae01382cd0f71009e13482f104d202ac01387c505da0d7c3f4429188ee14cc21d426984d2237409888e905aa1e6a055c269004e0974148829705320a6c16588bb015603be17f88e2815702cc05580ef02420ec438884e30d8902ae199831117c614f4004881d152602ac018429b84ba009c13482f105330a443ee82990b86181401e87cf083a1f4c0e6819707b21f2214cc3b10b262f5c3f282ed06ae1fa214bc291052e04c43f6429785e223a4098c47507a2344c68485e3083204c2148c7e105e22372140c8e9007a216a134c26904da106c0058bae84d30a043c0841b1a2609a2140c41b039a0f6468981c0839b00041d98439087a11dc5fb8509039a1c3213ac2d50f5909ce3f082ff11ed00ee1b580e4804f009c01d841b17e61cca136c8f905aa1e8201dc02708760ec41d9870d0ebe1c42013c02704da009c004825f066619b403086df12c9009e01d825f00120ed400087050cda009c4b2426d88ea1e04134c2d510f1097e34b800f00c20ec41d9870d0e221454485425d9182097448e87bf04d211d412f42699182097448e887f04d20cec21d800117da32c401a4269801e0cea12fc2d5122d097612e88c104be0bbc478425f876a0c24382425d91b20b343df42098e3e082212bc23d01b90956211811484872ff41e48bfd186607ba11dc27501b908b6000804c844b15e466242218002079c20940a78e021a9437f857d0dcd001600280a6841b00141744111800a0442023c005008d082600283fc8407001425641fb800a321a0fac00505b904b6002812c83df001415e410d800a043202dc00500b502ae00280aa83db001422741e1800a107a0eac00505bd074600283f4839b001426c41b9800a32220d6c00516d506860028caa83070014536417b800a2d9a0bcc00509dd05ce00286ee82e3001433b416f800a15420b2c0050bb9058e002849682bf0014248415d800a22da0abc0050b91055600284ec82a7001424c40a9800a02a209cc005185904d600283b8826700141c64131800a0ad2095c00502e504a60028170824707ec114411f82d21aca08bc17918f104560028484822700146188114820f095419940ff800a05fc41240e5861219aa05ac65505ad023603f8b8105da2e6a044c93f0112023452d82f714a90226044808d14b60bbc0248a52811b24fc04683d91476000416a82cd14b229441f580b5000a11d421b406f8b1e01bc21d408d811a271408b82f9059a29540248a50811b023405ac2d314a902360468a5705da294c20d80211a2629441678a58811b28ec046833b08ea02d2046c00500020024684843b038214ac604406f8a7a2e72036c1790ce22a82031c01900da018c0b4821101ca06d411f83d50032331c07f81630162087c037807300e2023466f81071a4e0014038808d020a0f0c000806d005a0a7c0f784f10806121435b82390db220240ea82610e062b64146851d03b204fc5664107820a0f0c08381ef0df9041e082800904ba118409440e5837e0394038808d19f222e2072c2110032331c0378073011a03940d68bdd058e22e207fc019198e02fc08340638ea6018a002c00507f20c9a002c0ff0246219c458800519461f5c09984b2800b219c02980050ede220c08f81131111048e110819d053215c40958727026204d400281230edd04d602982f105f2328c099886b1a2a21b2099c29d052e002c2094131853215c4110819d02561c9c43b88590f4a226a095c22105320a74095805319c200143b7812310ee216439c88868247088414c829b0262048c4244131823e04c44258113109904c61108299053a1e940ec872f110104ae0bd87631946047c3b7412390c6095c43282330dc903fe07f876e823f0a7414b84b1082503fe19380ff09620a5c14e803482270a5c14e83c304420a6c11981ef0dcd03fe08983270ffe047c002876f10c6087c43e80ff10ca339c41f877e823f014c17c817b10da11d40914113864e09cc08987d1023e21ec005812385fe0bc443a886b0a7a1e7208fc11304e60572089c2731946159c2b0856d052e0e74250400381ea000a081c1031375042e000815282072c4c0418a2881df051402488a68073006465f401f8206149c2ca810b0cd200e400f815481c7027424686ae81b325041668a5c816b0b5452c4089859a2942040cc230a820c044994003984a000c2cb400785de10a400380e31429001e17e8b8d000e02041ae8b92800f10d4003806105fa02245c9835d1719022617e8b8d010304fc5a9811d06be0204535400785fa2e341af8a6b000e047409f8b5306ba2e4c040c51f0ff20d5c5c3400785ee2dfc4d3808f05fa2e341af8a6b059a0ccc5b0830f06ba2e4c0408357170e122c00385590112160c29b837f16a60d943d882d911a1022600c85b30081001e5c68357170e0d745c98007075a0e045eb860d0c921ec45a98c0118f5001e00c8b93171a239c1d280070b5e16ea003c517013e2e3447388e511d214bc0b98b53184213f428387b10c3a) (ReplayFast.packedGroup 6 0xe041d38341151e0512044c63105660fe42458bdf01fa272c5338089027204fc1c08a8f067e05161b28cdc827b0d5c5bd813d1435050e5cc89b114e603f45cf408d832217042e982f705a60cb44a389b7138202340fc41418802047c5498133045a16142c68001001620f42588009028605042d641438802047c5498133045a16142c68001001620f42588009157e0bbc558814186ae114c09ec139074e2a3c61c8cdd06f204f209cc045075a0b8418a810c811b0234613411f881604cc000800b0faa0d5c1af813909620b24099822d0b0a002c1ab835f0012116c5d4814503ae07dc08f883d1a4e0a844c58789028219bc09f8b4e823f102c00587d508020dfc08f814282831e240a04145826608b42c6800912c9050e005866f179200ac5a74141988e19bc5de8040826704cc082413985760c7c3c4837e8267002c3ea835d026616141de8bcd03aa1e42099c401001604e413d8a9302821e4418a8132828300241ab883d1526112c5e6858d06f20eb409ec3a706260e640c5838b025104e6200800b1526002461c85b502662a3c1684133821a0b42080c1970b8a168c2de860d05522f5c1d08bd8811b065c2e186310b8a168c2de860d013e122c154834317b2040440f402b8962101c205800b0802002459983330faa08b42c6837f175202343e083f3023e00ac2798bbd053e0cc2046c357196e304c046412f936e0b345b7412d859a0e3c5b64127819a334c3c484790002002c2008009007a0d7405684250cde259208ccaad059a2572066c0cd0012209c205800b06be192c1af80ad05f6195463a847a81ff2bc417e8af481d3153c0c8402797322afc5a08a73071e26c200fc027003d036e013829281a3009c12c404d89860132065c21f070903060608b0d05ea2c4a060c2f7060d01361d580d1009a0a2c117404d8a8e0a2c06880db009a032c060816b0292006411480e90b0a21a40b240db81a2013406082890a8e0f6406d841300020f6c21881fb0fd617d2065c0cb050632940a440db8a8e0344060828b02c21fac12282af036a0cec22840cf82fe311c0a140bf8b061252026c04d0516151c0b580bf0336010c06d81470352079c60785430b0a1dea05fc04d051605ac0b08c95045e089c2a980bf019e31540f481e7097a150c0d481a7040e16141e385a8809b0304026828b01fd0136145804d02320df420b8001175e114208cc11905160a24093822f025a04f406285830a6616c414f812e825b08bc1138553019e04b40a981e903ce00ac0d28206824f0464060804d0516049c0cd86f702821dec0f3404d8b0a11340264127803221a40218c4318a60df40f341198752225c336863281ff0cec199811911a62172074c07d076e0c6a070c0e101fd03061d5828b01a21684092818101823214261816101d2144a092c18109ad039e073818482431024278813481df00b435340c982e610f2042c0ef010a13dc06440ef88de02141eb81790832179a055c263066502160558475010a0702055c0c908da04541ff81588143043454740858b12002402184b109f606c42698847075e06fa01ec3d302be0f3a013c0ab024a00f401383d307d613dc206800901de049c042850d120e0182042c125007a009c1e983eb09ee1034005800907622ae41bc86bb0d3200cc042403d8142009c01e835d119100f605081250c8e048401e41258142049409988ce824b09b409280ab0266242417688e90caa06f2099c2d50f4202843ca80ab0f5a03bc04282ed00421e6a092c13305aa04cc0778027043e028446788f9116622740e6880f01ea02ac484812505fa02e4489859f0042097c2ff8280826703bc0508027191e1e543d0877707ee00bc2a6865515260dbc3cd82ef0f72010c10c8138822304cc46b8110826724d40a24111822214a4099414591ae0f4c2fe8145079d0286050812786b2009a050c0a1059a1e9a050c027024e2eb405082cd0eda086c3c341278c1e164414b82cd0c2e171c01382cb0f661ddc1e984f707da103425881930ee1048601384f708ea044410640ef832a0bfc07781fd07620ed4090874d0612009c1ae829881df02ac0774121815604840fe819505fe09a413a84751211048614d86c504e604840ca802705fe03bc13488af05b6133a090c25d032a0484093880c853702ac14d8268822f166c08b429b84ba02ac0a4802707ae14ec21e841b01df065417880ee84e70ccc0fe4269832a0c0417f890e84bb0d8401341fd804e0d7413941cd8446009a050c48f01420d1a0cac0ab0fd20bf43f98027032a1f7420d83d70fc207343e94195804e0bb41ae87e8828b106409940ab86ba009a01ec2fd11a9009e055803d028a0b3401382ef05fa238c02488c8804f0514013890f11aa0bb413440ab807a009c042c7ad05fa1ee201ec35f0156051401e8049010a1db41668806810b09741d88357032a0b2c16687b30f4e2f5c042860f0ee2164414b81b50eed06560a28049004e09741d888d5032a2f5c042860d1046192400c87b11606229201ec0ab04ba0ec401e82ef0f36202c16a88e906ae23845eb80850c2e183441485db0c9206d43d888451122229c0fe8211110900f60a28333004e09741d8881311da1ee416682d511aa244c18883eb152604341ab890517ae185c30885c70c06065c01e88370072217a0cac357118502ae05580270fe6)))) (q (q (ReplayFast.packedGroup 6 0x29ca008c08714920234527808908ea00444e182f117e6291a008c01103820234527808702622922008c021011a293c29f8a43010e292400c83d9008601f451c85b300020a440378a3502f6158c1358011146606fc06e81d9068a1b6402682708023158c2d98011011e06e411e81828023158c00882030826095c1d7408d927a0bbc523808714920b340248a44804300844e182ff1495022652682d5127900865258087149202241768a4700422914166893c8113292c17e8a4e804b009421d408785a624f2040c3eb007b002c25440298dbe00a4034403b896a131462640298052002c1e383cd07962f12014c03b0052013440e403b801600a40a7846f0226134c02681c107b20ccc00b81be8057002c23f4027880a0452007c00f17d9008e12a8492803f2bbc4b78a3d071e2c1a00ec55d0ad205cc5d74013810a00a2005c40b00161004009801d003e037428182fb015a192c0008479024e00f40f08c7308f5007e00f800b0962008c0098ac301ba0bd45578abf0caa0462011c01f01ba004c258800b05fa256c17b8aaf157a1954040401f810e0bf40438053003e021c06e8023002612c400582f505da00ac4198b33004e0c240d789a9071e2e22015c08705da0bd401d800101ba0074005840104722cc423c803d06b204bc1c78c27013e26a407880b700560e8c1cf82db09861d6a043c02301ba004c005808714f226ec5a3838f174220cc2a040878046037400982ef05ee021c26d8a710caa29a2043c023003a004c06e82ef06b2021c004881a810f2e1453b89b5168a0b4c5cb8655025900ee06e8023003a004c258800b0076021c4b88a3f15e20e3c1ac8b10810f004c00582fd0182148432a82a28077021c543401d802612c4005801d0076022417e82f5155e2ab40248abe81130acc00584b1003a00ec17e8118810f0bf4544403b89620074009895b007602061668aaa807712c400e801300162b0c17b8aaf00922af200ec013001600240c885c50b460074177802305fa0c0417b808701e2020401d8a69009229c201dcc2701122874509803b1449022605c8c27023a2a3c66f8c39170a0c245cb40818322171418082fd0b46136c04080b9023a17c2043c02300260d8c00e82f705fa004c2058087135a0b341bf836b16c9021e00e82fd05de004c203840b080211e42388163079e0dfc1b5836d03c226941668b5e810328241668080803b002c009801d010e008c53c4087803a0bfc00fc2f50046004c203800b0802273424d831714e60114072830908f2021a00ec1910b8618c42e285a30026002c00e801f05ea0bb40468089173d023617682f50202023458d8b1f164200ec287408d97d60e8c3e6401f8322170c31885c50b4616f42eb89bb121a2e9459180e317d623fc3e6883503fe02740c781750aee035c00f4089838a01245ca408786de07b200ec0b30026101c200836306520074009840b001603c41bf836b0a820bd417680f100160024009852308160dfc65b8c6306d6021c11c803308f207844d4401d802602cc1b181910b8a168c0058523017200741b5834904f2150200ec1910b8a168c05c811d002602cc1b1859900160024291840b03c615044dd801d19be2a3c0814025809a0182011c4b1019a06da009c00b06be008c009802500920c5c044830103b6247a044c00900460094199830d08e211e420580450cae04ac030804506be0e9c086813705ca0f340e3402580160d7c0098025011a1462012c0d905de0c5a009c35d0016004c0128a19011a07141778b63059a26aa012c00b06ae0d74011802506be0ccc0c88013011216f4306847108f2101c205840108b6012418681c5060224e402286570256026c1c082db17aa121c1e7409b808a0b9420783cd0bc2145c1d6810d026e071a044c9b917460b341778b7106122e2a009c02500160d5c01181910b8a168c2de860d066611c423c8407080202240098309011a144417783011421023601183330622100454980090119004e0c885bd0c1a17142d180890026026c16689a305de26da04dcb6f05de2d72009c1910b7a18342e285a30112170431b845b01360b345b78301140e011432b812b01420b6c1e7801302a603c40c78b1681432ff420785e116ee145c4388b4c813706442de860d0b8a168c04485c10c6e116c4db83011262011432b812b0136103c1dd85e116ee145c438899081370f3c009815301e2063c4bc408989162f541548bd907022042012c02309620d7c0448049004a28b4166893a804b002c20584b1004611e4044804906ba0d5c4af802515520b344ac40258092028404f848b054a1d9c1c083650e420dfc07881190602009416682b7129610442d285b8804b274c0f782430462009404d8a8a81430124004860d0c92257c08c87b10602028454d89d113a5028600482cd124227444a840898046002c258878f06ba0d5c1af840100120284177895515662aec51780fd01120b34552408981120cca07ec00906ca1d9c30686490f62274454e40a180460ccc00584b10f1e1004004811915260c44046c10d00c1022654983110142337200eccdd06fe007441040238802047c54982b3026608b42c2858d0002002c41e835d06ae0d7c004845b07f205040c885bd0b861834046814305de0c0409e802301123014497894302720e045eb402389d22e0c0118139013e) (ReplayFast.packedGroup 6 0x114029844b064205a4020881d00b2015c03d807708ea015408983d907ae346400d405f808a010440e80570896005c029832100f6152406e81b30d1a31d4269805480b3015c022804108ee112c00b8053064211d4042837f01ba08241a68cbd02d9015e022844b002e014c190807700f602f43c4405388361a3421e40458666010600b800b1171005e020800b037e01c41ec854d06de112c022805507b210f400b86b900a5015623b80c880a7066448140458866010422580dd005e22ac0d0404196660372007c00f005a025402080090069010654f8559196606246588235005a002431e8383008a025c0ae87530876018c0db81c11666028411c82e3008201fa016c05300aa00b402b861d00121c4c191802d00d202ac007803480a7017c02940578e7e014e02b823504de2a7c2ad857503120aac0a582b100aa00b400487130d8a157c37a86dd0d4e1c5c38a8501088605d4029870500d6036c37480d10cc61c5c04c81e30a4d014e0c480730122014c056405780ca02cc02a8c9700ae00b430e86fd001210ec1918581054e17dc31d896b08cd015e004809880ab021c3a9802d024a091c02b8059177206e40848055035603aa043c753009a01940438009009a026457a405f819606fc25d809300bd032e04984bb0196017e02f81148197160c04984bb01962d5c199854d00e60c8420d85cb098d032e1bb854d009a024c00481c10af60664339861a818716043a38700816f03a450d40a5821e0292059c0090e2502ae37e8b8f09ce1c5204fc0c5019d020605081ce807b13dc0598009015608d405b803d07ce0f4c04f802d06ba0fb41f48081036e086412084c3053e03fc38983e5085a2cc2055c4f7015502ce27b80c3015702ac10f80b28187030c005833a8187030c1ae800b016e018417d40c389ee02841ae808107a60d843f58359033e0e141bf40ab807a0fb406e408f846e30ba02fc5070a0a124c0d840438d36023a01fc3eb004d00ee25b8bf88053085466740138012018425880c10052002400c805f007e211c084803b008605fc0ab801307961744055401380320024423805f007e03840bf810902ae12c4009892d18ba2a444348ac1104e083c0618229027e2ffc1aa836281870d740654013809a010c0098019001211dc40e882f0f26211c02f8173021200fc061817f02ae038426f40c3818212c4014c0290c41030600480190be200ec62e886918ee1d4c4b24015802a069c64f404380120184258847f008632941ec81670076006400488271522120c2c2800908fe2b0463e8869103a20bc13b8a5f003e03040148b3505da2cf409f8b27074e037a060c17f047500ee004803b0182111c22488270452030c0cd832906c5030e0cd8009003217c409b85b3104e00ec0608229089a12c4626820507e206fa060c0c1088e099c3c940c189620cd200dc01b18e100e601c800f0785022e100823e80db0cbc019808b02a201b2056c42d044902a620980d3000202a420e8b74810f002404340a9818631da04dc339013502761998a5f003d026e5d4801e811f0cec00f407180160702032c00900e200d202ec05d0d0500e667486a8801f01c400086ab0352003c0908064801f01c4026802d1962000435581a9034e2fb454a800f0382035c14f864103be0b0c1848039037501c6038806581de000403286ab033a002438983030e2901c600086ab034e2fb4047865f122a02740e08019013601c400a80a9021204a41c380e7074e0e4204dc08f0002197c04d8bec811f32cc00086ab17da003c0c080c1011e03340e4804f051a035c0da828f015903360008bed019a035e6598001152a00b41bb8079048e1902066c00100de328408a40c1830200045f680950137026c04ec4f900de13c4175409b80720702032c001152a1ba202ec6e703e61baa022c0090646307c105401f803e0d5c04e8045147a0194585800b036a2b1c577809b00b902e60e0800b09ee02ce1e98972813b1154060810507a20272022c35b003f115400f80b3161d007e00f80b903222a1200fc4a300ca2c2c00f8a3d06be2c040bb804506cd02e62e1863109462c1c22a801f147a0d7c584817716020dc409d8af68167020408240af906606da04ec3eb007a2c3c542807d09c206dc0c988330b862c1c318881e81370f54082809b07aa0fac01e8051003e085c51e405186d6305419480af057e0b6c028409b820a1df43e1406587f2114200fcb0712de2c3c03280b3003e2a14082808d87aa0fac03e406589c2169c577405d95d602740ce8233037e25bc48c800b01ea01742f2825109c225b2013c3d100f900762958533011a002400e853d184214e404d80b9004e033403283e111710336049800f013602e4299852b011a002421c841b0af633e40df40b9812605c42958533011a00b400480b918e5026e1ec853d051d023600483d10bc6026a013c02d053d0076299852b003a009c1e8808c804f009c0ef4065876e34242f1843902e2106c6228064804f003419d809302e20cec016801d06fe0dbc320401d803a14cc29c8b570c8215340df401d8a5600742368026803b007408a40b98876134c0e884d0816f044430c84ab078102861e483c500f9027e210807c81370454046c15500f9022608a807c810f013421d407d80161032037c2610229017621f85d700ba068a010c9cb0602)) (q (ReplayFast.packedGroup 6 0x8e02a8022801300240224003808e0b34001402380461b72016c02d0db9001e00386dc8017002c36e405d85821b7202dc1e50db9016657386dc80af075c02c40558c5e1b72028c6250db9013e64986dc809b01d436e400380062532024c0031501011e0018a828077079c36e403388ae1b72014c1a50db9009e00280268007010c0c68003017208aa013c0330039008e04784d3004607aa010c03d008d000e0c681c1007a0634023804300061dd419b800d00d600041f6819d00b20694020840909e201bc09a828d027e00040ce8059034a010403780288007009401d8049001a0b4c00780270042020c001403b801e00ea01cc0570071012e015801d002a006c00c83fb049900e601c802a8093003c3944047808608ba022c02b007e1a9c38b806d0df9010e012805f06be010a019c0330091010e00782fa808300ac00d80150606007201cc053015500de0a98022806307c422185cf0c8a07746488468805f02341cd402d8cda0272005c00b008100ae0058712803f002c031401d8016007200dc00b00b90066005802c802f002c02a40158016010a009c00b1971003e005800e801b007c005c0130056002c03d8019003600bc01c80dd00e200ac226800b002a005c0068031037500be006802f006e11f201cc005053d00de00b800b06120b5a015c0370056003423e403781ba00ac00b800b016900ae005802b00b1004e00980708063195432083ed07aa0222004c0f7065612ec01280bf009a00240078030806b116c061402b801a042a00ec0050071006e2d8800d005500660068782802b0034496400780f21112002c005037e011c0008035000a07040cc801d008a006c00681bf0352069c060877903ce012c00c8007002a2edc6238c8100561a5466986c503820664573804f00b60e2401b86cd06a2014412d845e80b7084414680b103960d4c1e7404f86ae0d740588211018d006633e809f15260e9c0834007806a00043bc81e7009e072400281bf03820114060800d0d2a334c366828d0032001c1678047001a1d844ff82f31691011600281bf008a011e1bc854c808b001403b401d806a0014000801d06f601140df837b0a9a116201ac05919a600d2002c001000a011c3bc81e6808f002c01ac0650e25001601a818705560012022c07900e5001601a81870002001406980fb008e05bc05d8014800b00d442a8001000a06d43c481e90101001601a865d007a08ac01a8855030e1e240058619000900d600583f9000200d4022806100aa07a402e819d036a069c01e804b0456016c08a822f008609bc0a686fc8097034c06281ad0096028c07c87a902350116005877900690096022800d009a0cac0078025006300c4013407b801a099203bc00f117101ce0078ca6807700ec17c8bf8805b029c016406b850a0092004c00919190106004804080cb00243044063801203b202ec00900b90186004822080bf002441340598012259202bc00902f9015600484a680a700242ab4031801200c2028c0091031012600484be8087002438c403f80121a2a016c0090d0d00960048060803f0024021401d801a127200cc019125600740168301132e003419d4019803e070400e802500320bbc4c64019803200740168ac0804b00944cb401f8016003c00ec98f003a0bdc4cb401d8386263c00682f505ce264c4c6879d003a1a6a007c02d06750026004800f005a0cac00f4007807e001c024403f96b20034024803f0675012606a8994807f003c57c4007800e01245074025801a00b4012402f8666005a013c92f004e0b540058a1e804f27e401f802f13ae014c0c985c30bd201440138a1f0d120b2c1288a0504620a5201fc92f005e275c02981930b8618c41668a05007e02bc02b403f805e014c51182cd140a01642708249007e288402a806313950156017805513ad0166497802f13ae014c51181930b8617a4013824f046201441668a0519f2277411989ef04a61a2427085ed0c3200fc51080591402084c4e58055871e015202cc26f0a3e0292028ca2b00a20ddc03c4053807a1942028ca2b005e275c0c985bd0c1a01e41b2836b0ca2286c017803d007e288c02c876719b6272c10989ee805f194401e8a2300a224bc02f8a1b059a28140178cde80a3014401e8a2280a30f54028892f059a28141f5877d175601f2028c9dd125e009c4fc8053139631bc4f783d500be286c1668a0507d6014202fc9f900a6272c2d384e100bd014e0da80dd125e0f541668a0507d6007c04a8053043a0ab4054405386be0bea013c02700a61384497865100bf023446540278172014c4fc8a230d12275c0c985c30c6216f421f824b09c224bc07a89cb00be27741f68063004e2882031c9d708520164109835b016e27ba02fca2303460f741df802714422f841af8a1c80b32884500851f13ae065c2e186310982015650d835705f5014e497805313f203d44e580550ca1015e511881f143501564eb803d1446064c2e1863100aa335c4f7405593ae00f451181930b8618c41098a0106be129450e405380a624bc4fc80f51396194451189f906b6286c0da89dd06ea085c4f74053925e27e407a822313950116006843a8083327404d402b8016318200dc00d08fd005e015800d801a011402084770896005c0298549064201ec02b881d0036158c06e81b30ad631ca00dc05f002e) (q (ReplayFast.packedGroup 3 0xa1c38b802b0af2000c0068715036e0674009400d80560dfc02e81f10019000e05c80090562056c004802b008608ac2c581c1036e0da4001800103e200dc01d400980120016002800c8013002400f800f0046007400a802b006a010c008803d07f2028400b801b0096006426483e301e60094400401780ae005c014804f02d2013404581d2804700bc024401f80d2003e00f800909f213c401e804307f202740078023005a002c01981f5036a08aa007c02b0d4e1bf413f803e801306fc0228059033a003c004804100710026007801f001100961378122801f011402c802500560034013800f08c50116015862b0019) (ReplayFast.packedGroup 2 0x3f000a002439f871700120034028802b00021c54353857d0dd10006004873f0e2e00240018911001a001c0da800b0002016a003c0091222087c13e858b037e2d5c1b48006801b00343534007800e0ccc45c400d8056014c2bc81f10062019c08b4003800600840e040038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19479 : (runProg 6 (evenMask 217) (s19479,get4 s19479 0) p19479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h48 h68 h84 h86 h88 h90 h92 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4297 u22 22) u48 48) u86 86) u112 112)
  have u81 := (R (R (R (R Z4298 u22 22) u48 48) u86 86) u112 112)
  have u33 := (R (R (R (R Z4299 u22 22) u48 48) u86 86) u112 112)
  have u97 := (R (R (R (R Z4300 u22 22) u48 48) u86 86) u112 112)
  have u38 := (R (R (R (R (R Z5386 u22 22) u48 48) u86 86) u102 102) u112 112)
  have u42 := (R u38 (R u36 (R u34 Z1723 34) 36) 38)
  have u50 := (R u38 (R u36 (R u34 Z1724 34) 36) 38)
  have u2 := (R u38 (R u36 (R u34 Z1725 34) 36) 38)
  have u106 := (R (R (R (R (R Z5399 u22 22) u42 42) u48 48) u86 86) u112 112)
  have good : Claims4 f s19479 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6122 u92 92),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1262 90),Z6985,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u84 Z2680 84),Z3661⟩,⟨⟨Z353,(R Z6402 u92 92),Z353,Z353⟩,⟨(R u90 Z1533 90),(R (R Z7203 u88 88) u92 92),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R Z2909 u88 88),(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R u15 Z619 15),Z6659,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z7539 u88 88),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,(R u63 Z3128 63),(R (R Z5371 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R Z6822 u68 68) u92 92),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2295,Z7801,Z2295,Z2295⟩,(R u63 Z3273 63),(R (R Z5975 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6198,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1333 90),Z7020,(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u113 Z2743 113),Z3724⟩,⟨⟨(R u1 Z426 1),(R Z6490 u92 92),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1617,Z7245,Z1617,Z1617⟩,Z2961,(R (R Z4937 u22 22) u86 86)⟩,⟨⟨Z688,(R Z6714 u68 68),Z688,Z688⟩,⟨Z2029,Z7621,Z2029,Z2029⟩,Z3196,Z5443⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6856 u68 68),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2358,Z7838,Z2358,Z2358⟩,Z3417,(R Z6003 u68 68)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6246 u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1389 u92 92),(R Z7094 u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2806,Z3829⟩,⟨⟨(R u106 Z492 106),Z6575,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7277,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u90 Z3009 90),(R (R Z5073 u22 22) u86 86)⟩,⟨⟨Z718,(R Z6740 u68 68),Z718,Z718⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z7671 u92 92),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,Z3225,Z5730⟩,⟨⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R Z6883 u68 68),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92)⟩,(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),Z3491,(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),Z6346,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1481,Z7141,Z1481,Z1481⟩,Z2875,Z3868⟩,⟨⟨(R u79 Z544 79),Z6607,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z7465,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z3071,(R (R Z5325 u22 22) u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z6777 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7773,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3252 127),Z5879⟩,⟨⟨Z1168,(R (R Z6947 u88 88) u92 92),Z1168,Z1168⟩,(R u49 Z2598 49),Z3577,Z6075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6136,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1268 90),Z7005,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u84 Z2688 84),Z3683⟩,⟨⟨Z372,(R Z6450 u92 92),Z372,Z372⟩,⟨Z1542,(R Z7213 u88 88),Z1542,Z1542⟩,(R u49 Z2917 49),(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u79 Z645 79),Z6691,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2004,(R Z7548 u88 88),Z2004,Z2004⟩,(R u127 Z3153 127),(R (R Z5395 u22 22) u86 86)⟩,⟨⟨(R u79 Z792 79),(R (R Z6828 u68 68) u92 92),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2329,Z7806,Z2329,Z2329⟩,(R u127 Z3295 127),(R Z5980 u68 68)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6203,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z7032,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,Z2753,Z3756⟩,⟨⟨(R u65 Z447 65),Z6507,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1631,Z7259,Z1631,Z1631⟩,(R (R (R Z2991 u26 26) u42 42) u50 50),(R (R Z4949 u22 22) u86 86)⟩,⟨⟨Z695,(R (R Z6719 u68 68) u92 92),Z695,Z695⟩,⟨(R u36 Z2036 36),(R Z7639 u92 92),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3208,Z5593⟩,⟨⟨(R u84 Z950 84),(R Z6861 u68 68),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2384,Z3439,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6294 u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1401,(R Z7111 u92 92),Z1401,Z1401⟩,(R u127 Z2837 127),Z3842⟩,⟨⟨(R u90 Z499 90),Z6587,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u36 (R u34 Z1819 34) 36),Z7370,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,(R u63 Z3025 63),Z5091⟩,⟨⟨Z722,(R Z6747 u68 68),Z722,Z722⟩,⟨(R u106 Z2110 106),Z7697,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3229,(R (R Z5749 u48 48) u112 112)⟩,⟨⟨Z1063,Z6893,Z1063,Z1063⟩,(R u113 Z2530 113),Z3498,Z6035⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z6366 u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1496,Z7148,Z1496,Z1496⟩,Z2884,Z3878⟩,⟨⟨(R u79 Z555 79),Z6619,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 Z1927 38),Z7472,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R Z3094 u44 44),(R (R (R (R Z5348 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6794 u68 68) u88 88) u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2214 u44 44),Z7780,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3257 127),(R Z5955 u68 68)⟩,⟨⟨(R Z1180 u88 88),(R Z6955 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2622 113),Z3585,Z6087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6160,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1319 90),Z7010,(R u90 Z1319 90),(R u90 Z1319 90)⟩,(R u49 Z2707 49),Z3701⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z6463 u92 92),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7230 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2940 113),(R (R Z4798 u22 22) u86 86)⟩,⟨⟨(R u79 Z656 79),Z6702,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2010,(R Z7553 u88 88),Z2010,Z2010⟩,(R u127 Z3164 127),(R (R (R (R Z5408 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26) u50 50),(R Z6833 u68 68),(R (R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26) u50 50),(R (R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26) u50 50)⟩,⟨Z2342,Z7815,Z2342,Z2342⟩,Z3320,(R Z5988 u68 68)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z6218,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1341,Z7046,Z1341,Z1341⟩,Z2781,Z3774⟩,⟨⟨Z455,Z6522,Z455,Z455⟩,⟨(R (R Z1657 u88 88) u92 92),Z7265,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u106 Z2997 106),Z4955⟩,⟨⟨Z706,(R Z6725 u68 68),Z706,Z706⟩,⟨Z2066,(R Z7658 u92 92),Z2066,Z2066⟩,Z3214,(R (R Z5643 u48 48) u112 112)⟩,⟨⟨Z960,(R Z6867 u68 68),Z960,Z960⟩,(R u63 (R u15 Z2417 15) 63),Z3458,(R Z6018 u68 68)⟩⟩,⟨⟨⟨Z244,Z6318,Z244,Z244⟩,⟨(R (R Z1418 u20 20) u26 26),Z7119,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,(R u127 Z2847 127),Z3854⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z6592,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u36 (R u34 Z1830 34) 36),Z7415,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,(R u127 Z3050 127),(R (R Z5183 u48 48) u112 112)⟩,⟨⟨(R u15 Z735 15),(R Z6753 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z2116 106),Z7703,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3239 63),(R (R Z5834 u48 48) u112 112)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6905 u92 92),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u113 Z2568 113),Z3546,(R Z6046 u88 88)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z6376 u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1503,Z7154,Z1503,Z1503⟩,Z2891,Z3885⟩,⟨⟨Z565,Z6627,Z565,Z565⟩,⟨(R u38 (R u34 Z1931 34) 38),(R (R Z7508 u88 88) u92 92),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,(R u108 Z3105 108),(R (R Z5352 u22 22) u86 86)⟩,⟨⟨(R u79 Z755 79),(R (R Z6802 u68 68) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 Z2224 108),Z7786,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3261 127),(R Z5963 u68 68)⟩,⟨⟨Z1192,Z6965,Z1192,Z1192⟩,(R u113 Z2633 113),Z3614,Z6094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6178 u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1323 90),Z7015,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u113 Z2731 113),Z3716⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z6478 u92 92),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7237 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2953 113),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R u79 Z660 79),Z6708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2024,Z7603,Z2024,Z2024⟩,Z3186,(R (R Z5415 u22 22) u86 86)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R Z6849 u68 68),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2347,Z7821,Z2347,Z2347⟩,Z3357,(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6230,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1367,(R (R Z7083 u88 88) u92 92),Z1367,Z1367⟩,(R (R Z2802 u86 86) u102 102),Z3814⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),Z6570,(R (R (R Z485 u2 2) u26 26) u42 42),(R (R (R Z485 u2 2) u26 26) u42 42)⟩,⟨(R Z1791 u33 33),Z7270,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u106 Z3003 106),(R (R Z5032 u48 48) u112 112)⟩,⟨⟨Z713,(R Z6730 u68 68),Z713,Z713⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7664 u92 92),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3220,(R (R Z5698 u48 48) u112 112)⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R Z6873 u68 68),(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,(R u127 (R u79 Z2446 79) 127),Z3465,(R Z6023 u68 68)⟩⟩,⟨⟨⟨Z284,Z6338,Z284,Z284⟩,⟨Z1470,Z7125,Z1470,Z1470⟩,Z2855,Z3861⟩,⟨⟨(R u15 Z519 15),Z6599,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1897 u33 33),Z7454,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u127 Z3061 127),(R (R Z5316 u22 22) u86 86)⟩,⟨⟨(R u79 Z743 79),(R Z6758 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7730,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u127 Z3248 127),(R (R Z5864 u48 48) u112 112)⟩,⟨⟨Z1130,Z6915,Z1130,Z1130⟩,(R u113 Z2574 113),Z3560,Z6066⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z6391 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z7168,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,Z2902,Z4740⟩,⟨⟨(R Z590 u44 44),Z6643,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z7519 u88 88),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,(R u108 Z3114 108),(R (R Z5365 u22 22) u86 86)⟩,⟨⟨(R u15 Z763 15),(R Z6812 u68 68),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z7796,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3266 63),(R Z5968 u68 68)⟩,⟨⟨(R (R Z1208 u20 20) u22 22),(R Z6975 u92 92),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,Z2647,Z3618,Z6102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6126,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1264 90),Z6988,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u84 Z2682 84),Z3665⟩,⟨⟨Z365,Z6406,Z365,Z365⟩,⟨Z1536,(R Z7206 u88 88),Z1536,Z1536⟩,(R Z2910 u88 88),(R (R Z4786 u22 22) u86 86)⟩,⟨⟨(R u15 Z621 15),Z6664,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1998,(R Z7542 u88 88),Z1998,Z1998⟩,(R u63 Z3140 63),(R (R Z5372 u22 22) u86 86)⟩,⟨⟨(R u79 Z787 79),(R (R Z6825 u68 68) u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2317,Z7802,Z2317,Z2317⟩,(R u127 Z3291 127),(R (R Z5976 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6199,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1334 90),Z7021,(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u113 Z2744 113),Z3735⟩,⟨⟨(R u65 Z437 65),Z6498,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1627,Z7247,Z1627,Z1627⟩,Z2965,(R (R Z4939 u22 22) u86 86)⟩,⟨⟨Z689,(R Z6715 u68 68),Z689,Z689⟩,⟨Z2030,Z7628,Z2030,Z2030⟩,Z3197,Z5453⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6857 u68 68),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u38 Z2368 38),Z7842,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3418,(R Z6004 u68 68)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6250,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1390 u92 92),(R Z7107 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u63 Z2815 63),Z3830⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z6579,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7288,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u106 (R u90 Z3010 90) 106),(R (R Z5077 u22 22) u86 86)⟩,⟨⟨Z719,(R Z6741 u68 68),Z719,Z719⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z7672 u92 92),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z3226,Z5741⟩,⟨⟨Z1023,(R Z6889 u92 92),Z1023,Z1023⟩,(R u113 Z2525 113),Z3493,Z6030⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z6350 u88 88),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1482,Z7143,Z1482,Z1482⟩,Z2878,Z3873⟩,⟨⟨(R u79 Z545 79),Z6615,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7467,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z3075,(R (R Z5326 u22 22) u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z6785 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z7775,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,(R u127 Z3253 127),Z5939⟩,⟨⟨(R Z1176 u88 88),(R Z6950 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2610 49),Z3579,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6139,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1273,Z7006,Z1273,Z1273⟩,(R u84 Z2691 84),Z3686⟩,⟨⟨Z378,(R Z6458 u92 92),Z378,Z378⟩,⟨(R u90 Z1545 90),Z7218,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u49 Z2920 49),(R (R (R (R Z4795 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u79 Z646 79),Z6692,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2006,(R Z7549 u88 88),Z2006,Z2006⟩,(R u127 Z3154 127),(R (R Z5396 u22 22) u86 86)⟩,⟨⟨(R Z810 u112 112),(R Z6830 u68 68),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2330,Z7807,Z2330,Z2330⟩,(R u127 Z3297 127),(R (R Z5982 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6206,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z7036,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R u38 Z2756 38),Z3763⟩,⟨⟨(R u65 Z449 65),Z6510,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1653 u88 88) u92 92),Z7261,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,Z2992,(R (R Z4950 u22 22) u86 86)⟩,⟨⟨Z702,(R Z6720 u68 68),Z702,Z702⟩,⟨(R u38 (R u36 Z2042 36) 38),(R Z7653 u92 92),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,Z3211,Z5597⟩,⟨⟨(R u84 Z951 84),(R Z6862 u68 68),(R u84 Z951 84),(R u84 Z951 84)⟩,(R u106 Z2393 106),Z3451,(R Z6014 u68 68)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6298,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1404,(R Z7114 u92 92),Z1404,Z1404⟩,(R u127 Z2840 127),Z3847⟩,⟨⟨(R u106 Z500 106),Z6588,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z7374,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,(R u63 Z3037 63),(R (R Z5123 u48 48) u112 112)⟩,⟨⟨Z723,(R Z6749 u68 68),Z723,Z723⟩,⟨(R u106 Z2112 106),Z7698,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3232 63),(R (R Z5824 u48 48) u112 112)⟩,⟨⟨Z1064,Z6894,Z1064,Z1064⟩,(R u113 Z2531 113),Z3517,Z6038⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6370 u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1497,Z7149,Z1497,Z1497⟩,Z2885,Z3879⟩,⟨⟨(R u79 Z556 79),Z6620,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1928 38),(R Z7494 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3096 u44 44),(R (R Z5349 u22 22) u86 86)⟩,⟨⟨(R u79 Z752 79),(R (R Z6795 u68 68) u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 Z2217 108),Z7781,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3258 127),(R Z5958 u68 68)⟩,⟨⟨Z1181,(R Z6957 u88 88),Z1181,Z1181⟩,(R u113 Z2623 113),Z3589,Z6090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6163,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1320 90),Z7012,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u49 Z2718 49),Z3703⟩,⟨⟨(R Z401 u68 68),(R Z6466 u92 92),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7231 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2943 113),(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R u79 Z657 79),Z6703,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2015,(R Z7562 u88 88),Z2015,Z2015⟩,(R u127 Z3165 127),(R (R (R (R Z5412 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R (R (R (R Z887 u2 2) u17 17) u20 20) u22 22) u50 50),(R Z6835 u68 68),(R (R (R (R (R Z887 u2 2) u17 17) u20 20) u22 22) u50 50),(R (R (R (R (R Z887 u2 2) u17 17) u20 20) u22 22) u50 50)⟩,⟨Z2343,Z7816,Z2343,Z2343⟩,Z3324,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6222,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1343,(R Z7056 u92 92),Z1343,Z1343⟩,Z2790,Z3787⟩,⟨⟨Z459,Z6523,Z459,Z459⟩,⟨Z1765,Z7266,Z1765,Z1765⟩,(R u90 Z2998 90),Z4963⟩,⟨⟨Z707,(R Z6727 u68 68),Z707,Z707⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z7659 u92 92),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,Z3217,(R (R Z5647 u48 48) u112 112)⟩,⟨⟨(R Z969 u81 81),(R Z6868 u68 68),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u63 (R u15 Z2420 15) 63),Z3460,(R Z6019 u68 68)⟩⟩,⟨⟨⟨Z247,Z6322,Z247,Z247⟩,⟨(R (R Z1420 u20 20) u26 26),Z7120,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,(R u127 Z2849 127),Z3858⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z6594,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z7426 u92 92),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,(R u127 Z3051 127),(R (R Z5189 u48 48) u112 112)⟩,⟨⟨(R u15 Z737 15),(R Z6755 u68 68),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z2119 106),Z7709,(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3241 63),(R (R Z5853 u48 48) u112 112)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6908,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u113 Z2569 113),Z3547,(R Z6047 u88 88)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z6378 u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1504,Z7156,Z1504,Z1504⟩,Z2896,Z3886⟩,⟨⟨Z576,Z6631,Z576,Z576⟩,⟨(R u38 Z1934 38),(R (R Z7509 u88 88) u92 92),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3108,(R (R Z5355 u22 22) u86 86)⟩,⟨⟨(R u79 Z757 79),(R (R Z6803 u68 68) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 Z2225 108),Z7792,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3263 127),(R Z5964 u68 68)⟩,⟨⟨Z1202,(R Z6971 u92 92),Z1202,Z1202⟩,(R u113 Z2634 113),Z3615,Z6095⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u98 98),Z6182,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u90 Z1324 90),Z7016,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2732 113),Z3718⟩,⟨⟨Z406,(R Z6482 u92 92),Z406,Z406⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7239,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2955 113),(R (R Z4898 u48 48) u112 112)⟩,⟨⟨Z669,Z6710,Z669,Z669⟩,⟨Z2025,Z7610,Z2025,Z2025⟩,Z3189,(R (R Z5416 u22 22) u86 86)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z6853 u68 68),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2348,Z7828,Z2348,Z2348⟩,Z3397,(R Z5999 u68 68)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6234,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1382,(R Z7084 u88 88),Z1382,Z1382⟩,(R (R Z2803 u86 86) u102 102),Z3823⟩,⟨⟨(R u90 Z488 90),Z6571,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1808,Z7271,Z1808,Z1808⟩,(R u90 Z3004 90),(R (R Z5047 u48 48) u112 112)⟩,⟨⟨Z714,(R Z6731 u68 68),Z714,Z714⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z7665 u92 92),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,Z3221,Z5699⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),(R Z6879 u68 68),(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3467,(R Z6024 u68 68)⟩⟩,⟨⟨⟨(R Z294 u86 86),Z6339,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1471,Z7126,Z1471,Z1471⟩,Z2859,Z3863⟩,⟨⟨(R u15 Z531 15),Z6600,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1911,Z7461,Z1911,Z1911⟩,(R u127 Z3062 127),(R (R Z5322 u22 22) u86 86)⟩,⟨⟨(R u79 Z744 79),(R Z6760 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7769,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u127 Z3249 127),(R (R Z5865 u48 48) u112 112)⟩,⟨⟨Z1136,Z6923,Z1136,Z1136⟩,(R u113 Z2576 113),Z3561,Z6067⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z6394 u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z7171,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,Z2906,(R (R Z4747 u48 48) u112 112)⟩,⟨⟨(R u108 Z595 108),Z6645,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u38 Z1940 38),(R Z7532 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R Z3119 u92 92),(R (R Z5368 u22 22) u86 86)⟩,⟨⟨(R u15 Z764 15),(R Z6816 u68 68),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z2278 108),Z7797,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u63 Z3268 63),(R Z5970 u68 68)⟩,⟨⟨Z1235,(R Z6978 u92 92),Z1235,Z1235⟩,(R u36 Z2664 36),Z3619,Z6106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6134,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1265 90),Z7002,(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z2684,Z3666⟩,⟨⟨Z366,Z6419,Z366,Z366⟩,⟨(R u90 Z1538 90),(R Z7208 u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R Z2911 u88 88),(R (R Z4787 u22 22) u86 86)⟩,⟨⟨(R u15 Z622 15),Z6667,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2001,(R Z7544 u88 88),Z2001,Z2001⟩,(R u127 Z3151 127),(R (R (R (R Z5393 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u79 Z789 79),(R (R Z6826 u68 68) u92 92),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2319,Z7804,Z2319,Z2319⟩,(R u127 Z3292 127),(R Z5978 u68 68)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6200,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u90 Z1335 90) u92 92),Z7023,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,(R u113 Z2745 113),Z3739⟩,⟨⟨(R u65 Z440 65),Z6499,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1629,Z7257,Z1629,Z1629⟩,(R (R (R Z2989 u26 26) u42 42) u50 50),(R (R Z4941 u22 22) u86 86)⟩,⟨⟨Z690,(R (R Z6717 u68 68) u88 88),Z690,Z690⟩,⟨(R u38 (R u36 Z2031 36) 38),(R Z7634 u92 92),(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,Z3199,Z5463⟩,⟨⟨(R u84 Z948 84),(R Z6859 u68 68),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z2380 106),Z7851,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3420,(R Z6006 u68 68)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6263,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1392 u92 92),(R Z7109 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u63 Z2826 63),Z3831⟩,⟨⟨(R u90 Z497 90),Z6580,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7299,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u106 (R u90 Z3011 90) 106),(R (R (R (R Z5084 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨Z720,(R Z6744 u68 68),Z720,Z720⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z7674 u92 92),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3227,(R (R Z5743 u48 48) u112 112)⟩,⟨⟨(R (R Z1045 u17 17) u22 22),Z6890,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,(R u113 Z2526 113),Z3495,Z6031⟩⟩,⟨⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z6354 u88 88) u92 92),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1491,Z7144,Z1491,Z1491⟩,Z2880,Z3874⟩,⟨⟨(R u79 Z550 79),Z6617,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7470,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z3086,(R (R Z5340 u22 22) u86 86)⟩,⟨⟨(R u79 Z749 79),(R Z6786 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2189,Z7778,Z2189,Z2189⟩,(R u127 Z3254 127),Z5947⟩,⟨⟨(R Z1177 u88 88),(R Z6951 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2619,Z3581,Z6079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6155,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1280,Z7008,Z1280,Z1280⟩,(R Z2694 u100 100),Z3697⟩,⟨⟨Z383,(R Z6460 u92 92),Z383,Z383⟩,⟨(R Z1550 u86 86),(R Z7227 u92 92),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u49 Z2921 49),(R (R Z4796 u22 22) u86 86)⟩,⟨⟨(R u79 Z647 79),Z6693,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2007,(R Z7550 u88 88),Z2007,Z2007⟩,(R u127 Z3162 127),(R (R (R (R Z5404 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨Z864,(R Z6831 u68 68),Z864,Z864⟩,⟨Z2338,Z7812,Z2338,Z2338⟩,(R u127 Z3299 127),(R (R Z5984 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6207,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1339 90),Z7044,(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u38 Z2767 38),Z3765⟩,⟨⟨(R u65 Z450 65),Z6518,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1654 u88 88) u92 92),Z7263,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u106 Z2994 106),(R (R Z4951 u22 22) u86 86)⟩,⟨⟨Z704,(R Z6722 u68 68),Z704,Z704⟩,⟨(R u38 (R u36 Z2043 36) 38),(R Z7656 u92 92),(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,Z3212,Z5607⟩,⟨⟨(R u84 Z952 84),(R Z6865 u68 68),(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z2398 u102 102) u112 112),Z3452,(R Z6015 u68 68)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6302 u92 92),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1413,(R Z7115 u92 92),Z1413,Z1413⟩,(R u127 Z2841 127),Z3848⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z6590,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R u36 (R u34 Z1822 34) 36),Z7379,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,(R u127 Z3045 127),(R (R Z5134 u48 48) u112 112)⟩,⟨⟨(R u15 Z727 15),(R (R Z6750 u68 68) u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 Z2113 106),Z7699,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3234 63),(R (R Z5828 u48 48) u112 112)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6899,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u113 Z2534 113),Z3536,Z6042⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z6374 u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1499,Z7150,Z1499,Z1499⟩,Z2886,Z3880⟩,⟨⟨(R u79 Z557 79),Z6623,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R (R Z7503 u88 88) u92 92),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,Z3099,(R (R Z5350 u22 22) u86 86)⟩,⟨⟨(R u79 Z753 79),(R (R Z6797 u68 68) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 Z2218 108),Z7783,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3259 127),(R Z5959 u68 68)⟩,⟨⟨Z1190,Z6962,Z1190,Z1190⟩,(R u113 Z2624 113),Z3602,Z6091⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6166,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u90 Z1321 90),Z7013,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u49 Z2719 49),Z3704⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z6467 u92 92),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7235 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2947 113),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u79 Z658 79),Z6704,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2016,(R Z7569 u92 92),Z2016,Z2016⟩,(R u127 Z3166 127),(R (R (R (R Z5413 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R (R (R (R Z888 u2 2) u17 17) u20 20) u26 26) u50 50),(R Z6836 u68 68),(R (R (R (R (R Z888 u2 2) u17 17) u20 20) u26 26) u50 50),(R (R (R (R (R Z888 u2 2) u17 17) u20 20) u26 26) u50 50)⟩,⟨Z2344,Z7817,Z2344,Z2344⟩,Z3327,(R Z5995 u68 68)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z6226,(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,⟨Z1364,(R Z7070 u92 92),Z1364,Z1364⟩,(R Z2800 u102 102),Z3797⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),Z6526,(R (R (R Z483 u2 2) u26 26) u42 42),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,⟨(R u36 Z1770 36),Z7268,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u106 (R u90 Z3001 90) 106),(R (R Z5008 u48 48) u112 112)⟩,⟨⟨Z710,(R Z6728 u68 68),Z710,Z710⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z7660 u92 92),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,Z3218,(R (R Z5649 u48 48) u112 112)⟩,⟨⟨(R u84 Z1000 84),(R Z6870 u68 68),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u63 (R u15 Z2421 15) 63),Z3462,(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u38 Z262 38),Z6326,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1447,Z7121,Z1447,Z1447⟩,(R u127 Z2850 127),Z3859⟩,⟨⟨Z512,Z6595,Z512,Z512⟩,⟨(R u36 (R u34 Z1834 34) 36),Z7436,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,(R u127 Z3056 127),(R (R Z5314 u22 22) u86 86)⟩,⟨⟨(R u15 Z741 15),(R Z6756 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2135 u97 97),Z7714,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3242 63),(R (R Z5857 u48 48) u112 112)⟩,⟨⟨(R Z1075 u81 81),Z6909,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u113 Z2571 113),Z3551,(R Z6054 u92 92)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z6386 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1510,Z7157,Z1510,Z1510⟩,Z2897,(R (R Z4735 u22 22) u86 86)⟩,⟨⟨Z579,Z6638,Z579,Z579⟩,⟨(R u38 (R u34 Z1935 34) 38),(R (R Z7510 u88 88) u92 92),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,(R u108 Z3109 108),(R (R (R (R Z5359 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u15 Z759 15),(R (R Z6804 u68 68) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2241,Z7794,Z2241,Z2241⟩,Z3264,(R Z5966 u68 68)⟩,⟨⟨(R (R Z1203 u20 20) u22 22),(R Z6973 u92 92),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R u113 Z2635 113),Z3616,Z6096⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z6186 u92 92),Z88,Z88⟩,⟨(R u90 Z1331 90),Z7018,(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R u113 Z2733 113),Z3719⟩,⟨⟨(R u1 Z414 1),(R Z6483 u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7240,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2956 113),(R (R Z4900 u48 48) u112 112)⟩,⟨⟨Z671,Z6711,Z671,Z671⟩,⟨Z2027,Z7614,Z2027,Z2027⟩,Z3194,(R (R Z5417 u22 22) u86 86)⟩,⟨⟨Z917,(R Z6854 u68 68),Z917,Z917⟩,⟨(R u38 Z2356 38),Z7830,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3399,(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6238 u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1387,(R Z7088 u88 88),Z1387,Z1387⟩,(R (R Z2804 u86 86) u102 102),Z3826⟩,⟨⟨(R u106 Z489 106),Z6572,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1809,Z7274,Z1809,Z1809⟩,(R u90 Z3006 90),(R (R Z5051 u48 48) u112 112)⟩,⟨⟨Z715,(R (R Z6736 u68 68) u92 92),Z715,Z715⟩,⟨Z2083,(R Z7669 u92 92),Z2083,Z2083⟩,Z3223,(R (R Z5702 u48 48) u112 112)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R Z6881 u68 68),(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,(R u49 Z2514 49),Z3488,(R Z6026 u68 68)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z6342,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1478,Z7137,Z1478,Z1478⟩,Z2871,Z3864⟩,⟨⟨(R u79 Z539 79),Z6603,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1913,Z7462,Z1913,Z1913⟩,(R u127 Z3063 127),(R (R (R (R Z5323 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u79 Z745 79),(R Z6762 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7770,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u127 Z3250 127),(R (R Z5871 u48 48) u112 112)⟩,⟨⟨Z1154,Z6925,Z1154,Z1154⟩,Z2594,Z3572,Z6071⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z6398 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1527 90),Z7172,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R Z2907 u88 88),Z4748⟩,⟨⟨(R u108 Z604 108),Z6647,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z7536 u88 88),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,Z3124,(R (R (R (R Z5369 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u15 Z766 15),(R (R Z6818 u68 68) u92 92),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7799,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u63 Z3269 63),(R Z5971 u68 68)⟩,⟨⟨(R (R Z1259 u17 17) u26 26),(R Z6980 u92 92),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R (R Z2669 u20 20) u50 50),Z3620,Z6110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z6135,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u90 Z1267 90),Z7003,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u84 Z2686 84),Z3682⟩,⟨⟨Z369,Z6438,Z369,Z369⟩,⟨(R u90 Z1539 90),(R Z7211 u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,Z2912,(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R u15 Z634 15),Z6670,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2002,(R Z7546 u88 88),Z2002,Z2002⟩,(R u127 Z3152 127),(R (R Z5394 u22 22) u86 86)⟩,⟨⟨(R u79 Z790 79),(R (R Z6827 u68 68) u92 92),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2321,Z7805,Z2321,Z2321⟩,(R u127 Z3294 127),(R Z5979 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6202,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u90 Z1336 90) u92 92),Z7025,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,Z2750,Z3741⟩,⟨⟨(R u65 Z446 65),Z6503,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1630,Z7258,Z1630,Z1630⟩,(R (R (R Z2990 u26 26) u42 42) u50 50),(R (R (R (R Z4948 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨Z691,(R Z6718 u68 68),Z691,Z691⟩,⟨(R u38 Z2034 38),(R Z7636 u92 92),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3201,(R (R Z5484 u48 48) u112 112)⟩,⟨⟨(R u84 Z949 84),(R Z6860 u68 68),(R u84 Z949 84),(R u84 Z949 84)⟩,(R u106 Z2381 106),Z3437,(R Z6007 u68 68)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6290,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1400,(R Z7110 u92 92),Z1400,Z1400⟩,(R u127 Z2834 127),Z3832⟩,⟨⟨(R u106 Z498 106),Z6586,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1817 u97 97),(R Z7313 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u63 Z3024 63),(R (R Z5085 u22 22) u86 86)⟩,⟨⟨Z721,(R Z6746 u68 68),Z721,Z721⟩,⟨(R Z2109 u33 33),(R Z7683 u92 92),(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3228,(R (R Z5747 u48 48) u112 112)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6892,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u113 Z2527 113),Z3496,Z6034⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z6358 u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1495,Z7145,Z1495,Z1495⟩,Z2882,Z3875⟩,⟨⟨(R u79 Z551 79),Z6618,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z7471,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,Z3093,(R (R Z5341 u22 22) u86 86)⟩,⟨⟨(R u79 Z750 79),(R Z6791 u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2212 u44 44),Z7779,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3256 127),(R Z5954 u68 68)⟩,⟨⟨(R Z1179 u88 88),(R Z6952 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2621 113),Z3582,Z6086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6159,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1287 u81 81),Z7009,(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2700,Z3699⟩,⟨⟨Z394,(R Z6462 u92 92),Z394,Z394⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7229 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2932 49),(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u79 Z648 79),Z6695,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2009,(R Z7551 u88 88),Z2009,Z2009⟩,(R u127 Z3163 127),(R (R Z5406 u22 22) u86 86)⟩,⟨⟨(R (R (R (R (R Z885 u2 2) u17 17) u20 20) u22 22) u26 26),(R Z6832 u68 68),(R (R (R (R (R Z885 u2 2) u17 17) u20 20) u22 22) u26 26),(R (R (R (R (R Z885 u2 2) u17 17) u20 20) u22 22) u26 26)⟩,⟨Z2340,Z7813,Z2340,Z2340⟩,Z3317,(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6210,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u90 Z1340 90) u92 92),Z7045,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,(R (R Z2775 u22 22) u50 50),Z3771⟩,⟨⟨(R u65 Z452 65),Z6519,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1656 u88 88),Z7264,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u90 Z2995 90),Z4953⟩,⟨⟨Z705,(R Z6724 u68 68),Z705,Z705⟩,⟨(R u36 Z2049 36),(R Z7657 u92 92),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3213,(R (R Z5628 u48 48) u112 112)⟩,⟨⟨(R u84 Z953 84),(R Z6866 u68 68),(R u84 Z953 84),(R u84 Z953 84)⟩,Z2401,Z3456,(R Z6016 u68 68)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6306,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z7116 u92 92),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,(R u127 Z2846 127),Z3849⟩,⟨⟨(R u90 Z502 90),Z6591,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u36 Z1828 36),(R Z7403 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3049 127),(R (R Z5144 u48 48) u112 112)⟩,⟨⟨(R u15 Z730 15),(R (R Z6752 u68 68) u92 92),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z2115 106),Z7702,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3235 63),(R (R Z5833 u48 48) u112 112)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6900,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3542,Z6043⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z6375 u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1500,Z7151,Z1500,Z1500⟩,Z2888,Z3881⟩,⟨⟨Z562,Z6624,Z562,Z562⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z7505 u88 88) u92 92),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,(R u108 Z3100 108),(R (R Z5351 u22 22) u86 86)⟩,⟨⟨(R u79 Z754 79),(R (R Z6799 u68 68) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 Z2223 108),Z7785,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3260 127),(R Z5962 u68 68)⟩,⟨⟨Z1191,Z6964,Z1191,Z1191⟩,(R u113 Z2632 113),Z3613,Z6092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6174,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1322 90),Z7014,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u113 Z2727 113),Z3706⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z6470 u92 92),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7236 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2952 113),(R (R Z4890 u48 48) u112 112)⟩,⟨⟨(R u79 Z659 79),Z6707,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2019,Z7599,Z2019,Z2019⟩,Z3177,(R (R (R (R Z5414 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R (R (R (R Z889 u2 2) u17 17) u22 22) u26 26) u50 50),(R Z6837 u68 68),(R (R (R (R (R Z889 u2 2) u17 17) u22 22) u26 26) u50 50),(R (R (R (R (R Z889 u2 2) u17 17) u22 22) u26 26) u50 50)⟩,⟨Z2345,Z7819,Z2345,Z2345⟩,Z3352,(R Z5996 u68 68)⟩⟩,⟨⟨⟨Z194,Z6227,Z194,Z194⟩,⟨Z1366,Z7074,Z1366,Z1366⟩,(R Z2801 u86 86),Z3813⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),Z6530,(R (R (R Z484 u2 2) u26 26) u42 42),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,⟨(R u36 Z1773 36),Z7269,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z3002,Z5009⟩,⟨⟨Z712,(R Z6729 u68 68),Z712,Z712⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7663 u92 92),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3219,(R (R Z5659 u48 48) u112 112)⟩,⟨⟨(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),(R Z6872 u68 68),(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92)⟩,(R u127 (R u79 Z2443 79) 127),Z3463,(R Z6022 u68 68)⟩⟩,⟨⟨⟨Z275,Z6334,Z275,Z275⟩,⟨Z1452,Z7124,Z1452,Z1452⟩,(R u127 Z2852 127),Z3860⟩,⟨⟨(R u15 Z518 15),Z6598,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1873 38),Z7453,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3057 127),(R (R Z5315 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),(R Z6757 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7715,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u63 Z3247 63),(R (R Z5863 u48 48) u112 112)⟩,⟨⟨Z1129,Z6910,Z1129,Z1129⟩,(R u113 Z2572 113),Z3553,Z6058⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z6390 u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1516,Z7159,Z1516,Z1516⟩,Z2899,Z4736⟩,⟨⟨(R Z588 u44 44),Z6639,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z7515 u88 88),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,(R u108 Z3111 108),(R (R Z5360 u22 22) u86 86)⟩,⟨⟨(R u15 Z761 15),(R (R Z6806 u68 68) u92 92),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7795,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u63 Z3265 63),(R Z5967 u68 68)⟩,⟨⟨(R (R Z1204 u20 20) u22 22),(R Z6974 u92 92),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,(R u113 Z2636 113),Z3617,Z6098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6190,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1332 90),Z7019,(R u90 Z1332 90),(R u90 Z1332 90)⟩,(R u113 Z2738 113),Z3722⟩,⟨⟨(R u1 Z415 1),(R Z6486 u92 92),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1606,Z7244,Z1606,Z1606⟩,(R u113 Z2958 113),(R (R Z4917 u48 48) u112 112)⟩,⟨⟨Z677,(R Z6713 u68 68),Z677,Z677⟩,⟨Z2028,Z7616,Z2028,Z2028⟩,Z3195,Z5432⟩,⟨⟨Z935,(R Z6855 u68 68),Z935,Z935⟩,⟨(R u38 Z2357 38),Z7832,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3412,(R Z6002 u68 68)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6242,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1388 u92 92),(R Z7091 u88 88),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2805 u86 86) u102 102),Z3828⟩,⟨⟨(R u90 Z491 90),Z6574,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7276,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u106 Z3008 106),(R (R Z5053 u48 48) u112 112)⟩,⟨⟨Z717,(R Z6737 u68 68),Z717,Z717⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z7670 u92 92),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,Z3224,(R (R Z5704 u48 48) u112 112)⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),(R Z6882 u68 68),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92)⟩,(R u49 Z2515 49),Z3489,(R Z6027 u68 68)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),Z6343,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1479,Z7138,Z1479,Z1479⟩,Z2872,Z3866⟩,⟨⟨(R u79 Z543 79),Z6604,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7464,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z3068,(R (R Z5324 u22 22) u86 86)⟩,⟨⟨(R u79 Z746 79),(R Z6763 u68 68),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7772,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u127 Z3251 127),(R Z5875 u68 68)⟩,⟨⟨Z1155,Z6938,Z1155,Z1155⟩,(R u49 Z2597 49),Z3575,Z6074⟩⟩,⟨⟨⟨Z349,(R Z6399 u88 88),Z349,Z349⟩,⟨(R u90 Z1532 90),Z7194,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R Z2908 u88 88),(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z6651,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z7537 u88 88),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,(R u63 Z3126 63),(R (R Z5370 u22 22) u86 86)⟩,⟨⟨(R u79 Z785 79),(R (R Z6820 u68 68) u92 92),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z7800,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,(R u63 Z3271 63),(R (R Z5974 u68 68) u88 88)⟩,⟨⟨(R (R Z1260 u17 17) u26 26),Z6983,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,Z2678,Z3644,(R Z6114 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19479 ok19479)
