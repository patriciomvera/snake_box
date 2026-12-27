import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s31603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 8560181064089500958776) (lf 57349)) (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (node (lf 16040714443) (lf 909832137216704520) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 7231871349203642138632) (lf 16443662515) (lf 16443662515))) (node (node (lf 79174032212100) (lf 89619862126608) (lf 1099005867192123496) (lf 79174032212100)) (node (lf 1581201) (lf 864786790262145070) (lf 1581201) (lf 1581201)) (node (lf 1777753) (lf 882786897200971796) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 972858889278226444) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 107214598307894) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 136351656640566) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450662432) (lf 1099000916571226162) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023647) (lf 8560090972305744085012) (lf 2023647) (lf 2023647))) (node (node (lf 119309428007061) (lf 7084234350616960499728) (lf 119309428007061) (lf 119309428007061)) (node (lf 11953940565911115702338) (lf 138552827412566) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1117024664621465828) (lf 972892974609006674) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 9002893904764476096550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3309923) (lf 9003056044246666379320) (lf 1597575)) (node (lf 864779649611399312) (lf 136349643374616) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 50033618231379) (lf 74774039224328) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389300) (lf 7969795155348894924808) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887580933094851559428) (lf 107212853116956) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322978) (lf 918829987938271278) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16644776150) (lf 81371108990996) (lf 16644776150) (lf 16644776150)) (node (lf 8389615707) (lf 882806686598234124) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840614172431630340) (lf 13691543628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909018) (lf 112163071557696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892515) (lf 1098983324787834936) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 8560172037099036901396) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107127819) (lf 79171280076816) (lf 6107127819) (lf 6107127819)) (node (lf 12027736546106338197510) (lf 981896875395989580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 118760074477656) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424567) (lf 882806686598234154) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 1044956072983199812) (lf 4630683653)) (node (lf 1035927981061849222) (lf 963853889584152600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089988771729391762) (lf 101161445556236) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 8560172030501967134728) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745239183) (lf 918841538044854318) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 1080969471201902644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 120959098208294) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558125) (lf 972892974139195404) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268893331) (lf 963882483530252364) (lf 10268893331) (lf 10268893331)) (node (lf 2072733) (lf 927847081992372288) (lf 2072733) (lf 2072733)) (node (lf 7852564549) (lf 1044957722250641476) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1044956069761974292) (lf 3211529) (lf 3211529))) (node (node (lf 10537361557) (lf 9664462864) (lf 10537361557) (lf 10537361557)) (node (lf 99740291179273090748661770) (lf 9150566962934502342742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 1099005865245966440) (lf 16175194287) (lf 16175194287)) (node (lf 3178821) (lf 7969822200036403380274) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 1044946171472969802) (lf 11208302727)) (node (lf 1342130966965370923) (lf 105563585773596) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 103367511432038939215151174) (lf 14967078924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 990910674404835336) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187983) (lf 10939433012) (lf 1187983) (lf 1187983)) (node (lf 1515577) (lf 119852807913524) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 14967078954) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 7748380189865518874644) (lf 1056879) (lf 1056879))) (node (node (lf 84628054144109948558278664) (lf 136352529055828) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1581241) (lf 119860458373196) (lf 1581241) (lf 1581241)) (node (lf 16040911047) (lf 122608834936902) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 990889785696862246) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614215221262) (lf 95667712540696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1679437) (lf 122604673400840) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 1098953083653816328) (lf 16175194345) (lf 16175194345)) (node (lf 3359055) (lf 9002983983354093436978) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155655) (lf 3539291) (lf 7969939296925250109496) (lf 155655)) (node (lf 6509830173) (lf 8043645190834743672856) (lf 6509830173) (lf 6509830173)) (node (lf 16040714383) (lf 945830694914506760) (lf 16040714383) (lf 16040714383)) (node (lf 16846315699) (lf 8560036922513145774088) (lf 16846315699) (lf 16846315699))) (node (node (lf 1138699) (lf 878301993096364056) (lf 1138699) (lf 1138699)) (node (lf 131954281660560) (lf 1135002771930906670) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526963769431) (lf 1004413777510744084) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 1098959680723648524) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 981884780768084022) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 1004410481391730744) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 7305739396888977145876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 119309428007049) (lf 684626314640162832) (lf 119309428007049) (lf 119309428007049)) (node (lf 97926681115943859833552900) (lf 16912449632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355549880548) (lf 1044950575089516626) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506473) (lf 9002956955159259398182) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1335443) (lf 3244397) (lf 990902981849858116) (lf 1335443)) (node (lf 160535408967684) (lf 8043699234030272217112) (lf 160535408967684) (lf 160535408967684)) (node (lf 63228026216531) (lf 1098953083654496264) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 7305739390291907379208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797112474035109892) (lf 864780749122306076) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3825639475) (lf 927837187193028654) (lf 3825639475) (lf 3825639475)) (node (lf 136354006220952) (lf 860285396503117862) (lf 136354006220952) (lf 136354006220952)) (node (lf 8255135803) (lf 1044936275599491084) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657349) (lf 14362632278) (lf 86321931657349) (lf 86321931657349)) (node (lf 16845856923) (lf 119859653066816) (lf 16845856923) (lf 16845856923)) (node (lf 1990851) (lf 909834883244310596) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281792) (lf 9002902902068126203924) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12550643867) (lf 7084387473004291375120) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 963883575726997582) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429734148749317144652) (lf 127558114336872) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3391803) (lf 101162317971498) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 9003056050843736145988) (lf 13221666949)) (node (lf 860199) (lf 9298140881439586730008) (lf 860199) (lf 860199)) (node (lf 64327403610195) (lf 122608700391436) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130791) (lf 8560181037701221892104) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 981891932828155950) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 688180) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 105014501408806) (lf 138003407790235) (lf 138003407790235)) (node (lf 1711436586065756268) (lf 1044953867785797644) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12282159251) (lf 113262784577614) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 981890277923520576) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1098986074036666436) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 9003056024455457079316) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 7896125277042280857616) (lf 121506840682645) (lf 121506840682645)) (node (lf 129206509478091) (lf 1080983764853325914) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 134155384815724) (lf 16040911023) (lf 16040911023)) (node (lf 3293509) (lf 9002839868166017318962) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 9002984000946279481426) (lf 11208417415)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 127558314950668) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643491687329514818043960) (lf 1044956068956667912) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 131954482479156) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 117654187327540) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 1004403883919212594) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 747678909252026388) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107194376) (lf 117660831187030) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953526433) (lf 13825114190) (lf 12953526433) (lf 12953526433)) (node (lf 15503777959) (lf 972888576562495562) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 7231952430489609371686) (lf 3473693) (lf 3473693))) (node (node (lf 1564833) (lf 864774695634239512) (lf 1564833) (lf 1564833)) (node (lf 59928551661581) (lf 1004393985495842824) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974505) (lf 6789068426640514777096) (lf 1974505) (lf 1974505)) (node (lf 3195219) (lf 9003056040948131495986) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 990910677626060856) (lf 1106053)) (node (lf 4362346513) (lf 9298023787849274884120) (lf 4362346513) (lf 4362346513)) (node (lf 16174932113) (lf 972852292678778888) (lf 16174932113) (lf 16174932113)) (node (lf 66528306159701) (lf 972852292208640008) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2885804043) (lf 918823944382414872) (lf 2885804043) (lf 2885804043)) (node (lf 32439150206995) (lf 105564793733166) (lf 32439150206995) (lf 32439150206995)) (node (lf 53332287332377) (lf 972858889748545556) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445854497302812360888) (lf 909818389160312844) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46731190542357) (lf 13087801408) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184537) (lf 8043645209526441345082) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 972882535221231672) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 990893083023835156) (lf 8658067553) (lf 8658067553))) (node (node (lf 7969822186296669536392) (lf 702640713149677584) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1026932878448541828) (lf 927853679062138956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742795) (lf 122609640243282) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 1098999266498478118) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3375473) (lf 7969939303522319876164) (lf 872488965)) (node (lf 6912598055) (lf 927825092565123096) (lf 6912598055) (lf 6912598055)) (node (lf 102157552558725185994768402) (lf 122605478772748) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138555110105330) (lf 990893082218528776) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1140973575) (lf 107212853379100) (lf 1140973575) (lf 1140973575)) (node (lf 3825639445) (lf 864791188308672564) (lf 3825639445) (lf 3825639445)) (node (lf 12765570287405265141786) (lf 882810541465698342) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16980598971) (lf 120959432949772) (lf 16980598971) (lf 16980598971))) (node (node (lf 83572884127876) (lf 786499) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953542813) (lf 138551351017536) (lf 12953542813) (lf 12953542813)) (node (lf 1876069) (lf 1004418178778546244) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 7969939277134040809492) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 864770298930003984) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 1135020364117311566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 14764834911) (lf 7584211047) (lf 7584211047)) (node (lf 3350935) (lf 1044942872669356074) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 9003056051943247773766) (lf 2617319431)) (node (lf 466953) (lf 783712103512260636) (lf 466953) (lf 466953)) (node (lf 64327135158293) (lf 115461539381260) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 8560199052099731406856) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 100060054863924) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 16107044916) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1099000915765919782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 14764834828) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429905047) (lf 1080977173353726030) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 9298122889031309770816) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 1004413780866187334) (lf 7986815079) (lf 7986815079)) (node (lf 3440913) (lf 882796790993469478) (lf 3440913) (lf 3440913))) (node (node (lf 270359) (lf 963849491537641488) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 122606687084582) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 828737101985054728) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227975) (lf 7969876243231931924530) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 107212047810576) (lf 1044950569519480914) (lf 1122313)) (node (lf 16040452239) (lf 117658213859356) (lf 16040452239) (lf 16040452239)) (node (lf 119311441649815) (lf 134155384815628) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 9003056017858387312648) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570207763) (lf 837769597188259894) (lf 5570207763) (lf 5570207763)) (node (lf 3825655833) (lf 7527109351664846848054) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 1004418177570586674) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 972858889278406676) (lf 2105591) (lf 2105591))) (node (node (lf 101715094462601) (lf 131952334995552) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 786516) (lf 581699) (lf 581699)) (node (lf 8121032807) (lf 122610312101962) (lf 8121032807) (lf 8121032807)) (node (lf 3440927) (lf 828753598149492774) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 963853888912785432) (lf 1564827) (lf 1564827)) (node (lf 14832738501) (lf 828737102455177224) (lf 14832738501) (lf 14832738501)) (node (lf 7852679219) (lf 7969660047360073564168) (lf 7852679219) (lf 7852679219)) (node (lf 3408215) (lf 7748515317645549535288) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1044956072177893432) (lf 1597573)) (node (lf 10805813393) (lf 117657945423896) (lf 10805813393) (lf 10805813393)) (node (lf 131955221430416) (lf 122610311561224) (lf 131955221430416) (lf 131955221430416)) (node (lf 66528306045013) (lf 6789203534629336137736) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624369291) (lf 89620398997528) (lf 13624369291) (lf 13624369291)) (node (lf 11289920813158069854226) (lf 112161863598126) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12691900403601495457816) (lf 122610311659540) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 9445854496202495295672) (lf 828760191729549324) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 46732801122309) (lf 105564055797824) (lf 46732801122309) (lf 46732801122309)) (node (lf 136351858475160) (lf 131953878499386) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876131) (lf 1044940129259290680) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 7453367392674450538516) (lf 8658034753) (lf 8658034753))) (node (node (lf 1946378259) (lf 837748699420852240) (lf 1946378259) (lf 1946378259)) (node (lf 56630687948871) (lf 112156629172300) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181262891) (lf 122610312216664) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 828760191729549354) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 990910678431367236) (lf 1409392645)) (node (lf 127005875364007) (lf 1080947480969510936) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092909203) (lf 105015306240012) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 5301723143) (lf 107214061076526) (lf 5301723143) (lf 5301723143)) (node (lf 11363716797751741530132) (lf 12885426228) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003542139091) (lf 945860936248999974) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 972888576092618764) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 16644595832) (lf 3691192343) (lf 3691192343)) (node (lf 16980074653) (lf 918839883542921280) (lf 16980074653) (lf 16980074653)) (node (lf 860261) (lf 120959433171012) (lf 860261) (lf 860261)) (node (lf 3293443) (lf 990910675210141716) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 8855301925681393827856) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979639883) (lf 1117010363385823316) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 134155385667700) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 127558113624106) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 8560262138778398425162) (lf 4764917767)) (node (lf 1333122668064718856) (lf 85767544537116) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 64327135043605) (lf 118753631862796) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 990907375869902856) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 1335348) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 112156629106740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 122608834625578) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549853) (lf 747678904822841364) (lf 16980549853) (lf 16980549853))) (node (node (lf 31337759285257) (lf 10939531348) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047669792) (lf 1080969471202164800) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040927463) (lf 120959567388742) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 6789203551122010554406) (lf 3277077) (lf 3277077))) (node (node (lf 221199) (lf 7895909108658213191704) (lf 221199) (lf 221199)) (node (lf 8043708269824413548682) (lf 14967078975) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200723052) (lf 972852292208394248) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162443) (lf 9002902918560800620594) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 107212048072720) (lf 1044953868054364248) (lf 9739988966106397196292)) (node (lf 1974447) (lf 138548935098396) (lf 1974447) (lf 1974447)) (node (lf 8191327264458147414166) (lf 1004400583371014164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 828743699054886924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 918841538581725238) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 112162400469046) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088922200) (lf 122610311905330) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 2056439) (lf 7231925398996240449556) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349909) (lf 1117024662070427760) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630403) (lf 119861129461846) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 111057922941002) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 7969876236634862157862) (lf 3178789) (lf 3178789))) (node (node (lf 1826967) (lf 7084369463003828371480) (lf 1826967) (lf 1826967)) (node (lf 43435743043599) (lf 882780300131205128) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 9002677715489687502856) (lf 7718199347) (lf 7718199347)) (node (lf 3211609) (lf 882806689282687032) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 7969903268128231079992) (lf 90117)) (node (lf 2214830105) (lf 7527136356769936703512) (lf 2214830105) (lf 2214830105)) (node (lf 13893197967) (lf 909801897895477256) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 7748380183268449107976) (lf 16577880275) (lf 16577880275))) (node (node (lf 83572078723204) (lf 107212048171024) (lf 1099005860212736104) (lf 83572078723204)) (node (lf 1974465) (lf 11677368366) (lf 1974465) (lf 1974465)) (node (lf 53332287348821) (lf 1004410478975811604) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641238713) (lf 120956211331084) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 138550679928886) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 882806686598291512) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 801722104780570644) (lf 2023615) (lf 2023615))) (node (node (lf 101715631349897) (lf 83572547584016) (lf 101715631349897) (lf 101715631349897)) (node (lf 11953868503918561476612) (lf 14630518874) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131957033582820) (lf 1004421478253002834) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326245) (lf 8560199068592405823526) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3342691) (lf 1098979471933669432) (lf 1204363)) (node (lf 1368227) (lf 138548666662936) (lf 1368227) (lf 1368227)) (node (lf 63227757764691) (lf 122604674187272) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434528969722038816768052) (lf 990889783683596296) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81000833945388945089052676) (lf 819744752848519196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1089971177395601554) (lf 927837186387722286) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564376728) (lf 122605479493652) (lf 14564376728) (lf 14564376728)) (node (lf 8389615675) (lf 909828284765110284) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371454885892) (lf 13826023502) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104751532957843482) (lf 113262583201856) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990891) (lf 1098979471933562936) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 882786898073387028) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107389979) (lf 1134986279256490000) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504384708614) (lf 1080976068271931468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930637) (lf 122610042896472) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506487) (lf 972878680487821354) (lf 3506487) (lf 3506487)))) (node (node (node (lf 565253) (lf 3309941) (lf 120959433277508) (lf 565253)) (node (lf 8486322024707295297670) (lf 9150548914451132366872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970752647314) (lf 122607894986764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 882780301003620360) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892722831) (lf 927848737299611694) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1116998268757737524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 122610311807014) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619436) (lf 120960372588556) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893319) (lf 981896882039767116) (lf 10268893319) (lf 10268893319)) (node (lf 138551351525532) (lf 7896134310629814681664) (lf 138551351525532) (lf 138551351525532)) (node (lf 958565) (lf 107764958199876) (lf 958565) (lf 958565)) (node (lf 3227913) (lf 120956212051988) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230805) (lf 131951059927056) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233316286277107722) (lf 1080981565830070358) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 1099005860212703327) (lf 16040943823) (lf 16040943823)) (node (lf 3195205) (lf 990893085037101106) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 9003056054142271029322) (lf 13355786375)) (node (lf 1342130966160039946) (lf 7527136358968959959068) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 103366625961301253300994070) (lf 127550328659980) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950943320) (lf 8560262102494514708488) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10805715081) (lf 13086916660) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558581) (lf 6443139124) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135028616763637916) (lf 127556167467050) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056863) (lf 7969741118750436147220) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210772) (lf 138551552344148) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17248559289) (lf 13690994764) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 1098987168514957382) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 8560090982201348735014) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 7895990173451506008088) (lf 1319067) (lf 1319067)) (node (lf 59928551710789) (lf 666607518017028104) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974511) (lf 6124985639985762959368) (lf 1974511) (lf 1974511)) (node (lf 3457359) (lf 1044956071775240242) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 990907379091128376) (lf 155659)) (node (lf 2214797329) (lf 864774697781821464) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 1004418174752014344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 747672312182259720) (lf 16309182643) (lf 16309182643))) (node (node (lf 1006739467) (lf 864780748853870616) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 7600878309163263246382) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 945837291984273428) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956054201) (lf 801731996492808204) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 29139004465171) (lf 102265520816186) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288719513) (lf 1135007169977778230) (lf 106115288719513) (lf 106115288719513)) (node (lf 843843) (lf 1004411580903374904) (lf 843843) (lf 843843)) (node (lf 2105473) (lf 7453313349478921994260) (lf 2105473) (lf 2105473))) (node (node (lf 6789122479188201341064) (lf 702640710196887568) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125907840311429) (lf 136355548954736) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925227) (lf 1044950569250971730) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 8560262118987189125158) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3309933) (lf 8560199085085080240196) (lf 1597587)) (node (lf 1368103) (lf 918817893310365720) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 1099000913752653832) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028069) (lf 7453313342881852227592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887797112474236461060) (lf 864776894858919964) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3557187605) (lf 95663954755630) (lf 3557187605) (lf 3557187605)) (node (lf 16644776088) (lf 1004400584578973734) (lf 16644776088) (lf 16644776088)) (node (lf 16980599027) (lf 101162317971468) (lf 16980599027) (lf 16980599027))) (node (node (lf 702645114753925252) (lf 14362894422) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138001260109979) (lf 12885688384) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 1004413780731969604) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 8560199058696801173524) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 837748701165731856) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 113256140800078) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788191944845590604) (lf 127558113624159) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3440955) (lf 1098979471933243434) (lf 3440955) (lf 3440955)))) (node (node (node (lf 107762072748165) (lf 3424633) (lf 1098986069003436100) (lf 107762072748165)) (node (lf 3825524745) (lf 1080947480969609240) (lf 3825524745) (lf 3825524745)) (node (lf 48933972369429) (lf 108858027065356) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 891787500258377736) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 107214061436974) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 14362001460) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 122606687453222) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711438235534524524) (lf 118754504278028) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 14429642899) (lf 963883583041880142) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 105559559405632) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1098986069003329604) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 1098959680724369428) (lf 3293453) (lf 3293453))) (node (node (lf 14832378013) (lf 918813495263854608) (lf 14832378013) (lf 14832378013)) (node (lf 113813212455051) (lf 1117012562409160794) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 666607512983797768) (lf 16040714415) (lf 16040714415)) (node (lf 3342661) (lf 7305793456577180106802) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 878287698908119056) (lf 1044956073922723922) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 9298023790048298139676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415315) (lf 7248535564) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 120955406745608) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1543675923) (lf 138549404860468) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 119853210615860) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 882810542271004722) (lf 794719) (lf 794719)) (node (lf 974959) (lf 9002758786880050085908) (lf 974959) (lf 974959))) (node (node (lf 84122774184073) (lf 1080981571400237142) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559289) (lf 13825212494) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266164902) (lf 1004421477716131914) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 7969822193439333613606) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 10200973336) (lf 1826977) (lf 1826977)) (node (lf 13758980293) (lf 105012487602184) (lf 13758980293) (lf 13758980293)) (node (lf 2105585) (lf 7231790284410349322248) (lf 2105585) (lf 2105585)) (node (lf 3277139) (lf 1098976173398786098) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 8560262128882793775160) (lf 1138821)) (node (lf 6509830161) (lf 112160387203096) (lf 6509830161) (lf 6509830161)) (node (lf 16107815116) (lf 1004421473286946824) (lf 16107815116) (lf 16107815116)) (node (lf 68727329415221) (lf 120955406204936) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033287691) (lf 918841536568459288) (lf 5033287691) (lf 5033287691)) (node (lf 63225878454323) (lf 864786791604420654) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526426865689) (lf 1004421474092253204) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302812229816) (lf 1044926379994693644) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801155093) (lf 927847087293972544) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897432) (lf 112162668904506) (lf 105565532897432) (lf 105565532897432)) (node (lf 1925349) (lf 1004421476508172344) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 8560117993903508357140) (lf 8658067521) (lf 8658067521))) (node (node (lf 7969822190145161576584) (lf 8855139796094808195088) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125357547602052) (lf 927853679867445324) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 1099000918718709842) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 1044926380263669798) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 990907379896434756) (lf 1409359877)) (node (lf 56628540203047) (lf 963853888913047576) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438002440724053245970) (lf 105014500835340) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136355885498596) (lf 8560117987306438590472) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3154255887) (lf 963877533110681628) (lf 3154255887) (lf 3154255887)) (node (lf 7852204085) (lf 12214255668) (lf 7852204085) (lf 7852204085)) (node (lf 12765696389844703002650) (lf 882796792805621798) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846315739) (lf 1044942872669356044) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 1597536) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980123835) (lf 918839882737614912) (lf 16980123835) (lf 16980123835)) (node (lf 7315726437) (lf 972885278027612228) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 990907376675209236) (lf 3227907) (lf 3227907))) (node (node (lf 14698373275) (lf 7896071233846752313360) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 981902372551442516) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 14967079020) (lf 7584211023) (lf 7584211023)) (node (lf 3375425) (lf 107759387836458) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 990907380299087946) (lf 4764803079)) (node (lf 860217) (lf 864776894657495068) (lf 860217) (lf 860217)) (node (lf 64327403610181) (lf 115455096930316) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 909801898767892488) (lf 16577781975) (lf 16577781975))) (node (node (lf 9346855575561) (lf 107214597963828) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 16643981364) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956382669815962) (lf 122607894986794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 127550597431308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1253401) (lf 117658683621460) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 981890278326222912) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 945864779774967878) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 909818389160345638) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 981863890047156240) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 122607895044152) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926084186217) (lf 882780298318807048) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260743) (lf 990899682106966066) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1140924423) (lf 819744752043212816) (lf 9003056058540317540434) (lf 1140924423)) (node (lf 1071961176664227982) (lf 10469769244) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 860278798225293332) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 1098953083654602760) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570453523) (lf 864791194952532022) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 105565330604086) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 972882534818578482) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 1044916484390076436) (lf 2105583) (lf 2105583))) (node (node (lf 119307280507017) (lf 131954482479200) (lf 119307280507017) (lf 119307280507017)) (node (lf 614467) (lf 16107044948) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 1044946177043005514) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 9002839861568947552294) (lf 3473695) (lf 3473695))) (node (node (lf 1826971) (lf 83569326587928) (lf 1826971) (lf 1826971)) (node (lf 120960038027460) (lf 860288693024784392) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986896979) (lf 990873291008933896) (lf 7986896979) (lf 7986896979)) (node (lf 3424599) (lf 7969876246530466807864) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 120958627971128) (lf 1138823)) (node (lf 10805780625) (lf 119856968712216) (lf 10805780625) (lf 10805780625)) (node (lf 16107815056) (lf 1044940126038065160) (lf 16107815056) (lf 16107815056)) (node (lf 66528305913909) (lf 7231925392399170682888) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 111061010333835) (lf 1116999920173121560) (lf 111061010333835) (lf 111061010333835)) (node (lf 11289920815357093109778) (lf 11677630510) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12691900407449987498008) (lf 1044940126843371540) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2056315) (lf 120958224842764) (lf 2056315) (lf 2056315))) (node (node (lf 83417800140907063963435012) (lf 1080969474624847936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1116998273120780440) (lf 138550948364346) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925351) (lf 1044957721445335096) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 7748515297854340235284) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959660571) (lf 9664102416) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 963882476886474828) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 1044953873624399960) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 882803388063301674) (lf 3309875) (lf 3309875)))) (node (node (node (lf 106501) (lf 3506545) (lf 8560262135479863541828) (lf 106501)) (node (lf 819750800901554310) (lf 1116976278525345816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133605361344659) (lf 97862910623756) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147495) (lf 7748515291257270468616) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 918839882200645684) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1004418176765280294) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 120959835652108) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (node (lf 1581213) (lf 8855355995265201438784) (lf 1581213) (lf 1581213)) (node (lf 7852630117) (lf 122610312052804) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8560262109091584475156) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 9298023783451228373008) (lf 18143888187405) (lf 18143888187405)) (node (lf 50033081278475) (lf 119853210615892) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 127556167499880) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 1099005860212703274) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 972888577434910794) (lf 4765048839)) (node (lf 32438747488267) (lf 85768349843484) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 122610042732556) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 8560235080896750436360) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1224996691971784712) (lf 1597492) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 113255335444532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053652125) (lf 118760074313770) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609606975708) (lf 6567788569145960087572) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 48929945329673) (lf 13087014996) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441222253865320504) (lf 9298239982621621616704) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577798375) (lf 122610312069190) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 7231925408891845099558) (lf 3293461) (lf 3293461))) (node (node (lf 778267) (lf 702645111196188696) (lf 778267) (lf 778267)) (node (lf 8634004080183119200394) (lf 127558314950719) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723048) (lf 120955405959176) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3244363) (lf 8560199075189475590194) (lf 3244363) (lf 3244363)))) (node (node (node (lf 84122371432583) (lf 963859940119330832) (lf 9003056061838852423768) (lf 84122371432583)) (node (lf 12953444497) (lf 963856087936303132) (lf 12953444497) (lf 12953444497)) (node (lf 9076798002144061571222) (lf 828743699524943892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283625) (lf 882786895388639244) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 927848737836482614) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 12214501430) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457315872) (lf 1044940128856637490) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2056431) (lf 7305712375291212873748) (lf 2056431) (lf 2056431))) (node (node (lf 119307817394325) (lf 1135043458626453624) (lf 119307817394325) (lf 119307817394325)) (node (lf 1663171) (lf 14362083414) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 1098989367538212938) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 990899681301659686) (lf 3195173) (lf 3195173))) (node (node (lf 1564815) (lf 100065759117336) (lf 1564815) (lf 1564815)) (node (lf 12322920488879339945998) (lf 1004410478170505224) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 747672307753074696) (lf 16577896691) (lf 16577896691)) (node (lf 3277145) (lf 9002893914660080746552) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 8560199078488010473528) (lf 155653)) (node (lf 2214830097) (lf 864774696976515096) (lf 2214830097) (lf 2214830097)) (node (lf 16040714439) (lf 1004413776705437704) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 7969741112153366380552) (lf 16577880243) (lf 16577880243))) (node (node (lf 83572548509830) (lf 1116982327450206224) (lf 83572548509830) (lf 83572548509830)) (node (lf 1974417) (lf 95663149187118) (lf 1974417) (lf 1974417)) (node (lf 66526426882133) (lf 1004411578487455764) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641107641) (lf 1044916484389896204) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161436819) (lf 1080971125167358006) (lf 14161436819) (lf 14161436819)) (node (lf 8120705081) (lf 918834385179476022) (lf 8120705081) (lf 8120705081)) (node (lf 876645) (lf 882810542673657912) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 9002812830075578630164) (lf 1958111) (lf 1958111))) (node (node (lf 119307817394313) (lf 684626313834856464) (lf 119307817394313) (lf 119307817394313)) (node (lf 11953940561512599404548) (lf 16107044960) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136355080093924) (lf 120960372695122) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424553) (lf 909818391442309158) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335435) (lf 3211625) (lf 7969885260326791331908) (lf 1335435)) (node (lf 1466531) (lf 918817892505059352) (lf 1466531) (lf 1466531)) (node (lf 63228026200147) (lf 1098953083654234120) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676543674628493180980) (lf 9002812823478508863496) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9887797105876965343236) (lf 878301993364799516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089973376418857106) (lf 7896134300734210031662) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136354006220952) (lf 1099000914557960212) (lf 136354006220952) (lf 136354006220952)) (node (lf 8255332443) (lf 972878680487821324) (lf 8255332443) (lf 8255332443))) (node (node (lf 83418980840616371656237060) (lf 1335380) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550824091) (lf 12885590080) (lf 12550824091) (lf 12550824091)) (node (lf 1925315) (lf 1099000916973879352) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 9002893894868871446548) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361555) (lf 100065222246416) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 1117004865827766348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016824881924623630630988) (lf 1098997069152944216) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3522871) (lf 120958627545130) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 1098999268511744068) (lf 10000343173)) (node (lf 466983) (lf 9298122867041077215256) (lf 466983) (lf 466983)) (node (lf 8929206034056095482002) (lf 107764957872140) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 9002893888271801679880) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 107214061338670) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 13690830900) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1044940128051331110) (lf 120410684874907) (lf 120410684874907)) (node (lf 1711438235534573684) (lf 1044950569250865164) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 12282175639) (lf 112163273048140) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 9298086860234290741312) (lf 1564735) (lf 1564735)) (node (lf 827461) (lf 107759388057668) (lf 827461) (lf 827461)) (node (lf 3326217) (lf 1098999265290518548) (lf 3326217) (lf 3326217))) (node (node (lf 14832345243) (lf 136349106503696) (lf 14832345243) (lf 14832345243)) (node (lf 99740291233317385788735498) (lf 1117010363385905238) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 1099005867393450088) (lf 16040943791) (lf 16040943791)) (node (lf 3227973) (lf 8560118010396182773810) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 1098989367538319434) (lf 11208351879)) (node (lf 1342130966965346314) (lf 864776895999770652) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 103367511432038939215151126) (lf 127556167467020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 972852293551194120) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187977) (lf 117658683621428) (lf 1187977) (lf 1187977)) (node (lf 3825655861) (lf 131948912214068) (lf 3825655861) (lf 3825655861)) (node (lf 1135028616763637916) (lf 127558314950698) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007735) (lf 990883187419037716) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252196339615170568) (lf 981902379597906006) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581217) (lf 131955086458956) (lf 1581217) (lf 1581217)) (node (lf 16577781959) (lf 1099000917913403462) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 801732000385220646) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 783709904489005080) (lf 1319063) (lf 1319063)) (node (lf 42336231399437) (lf 1004384089891045384) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952553) (lf 666607514460258312) (lf 17248952553) (lf 17248952553)) (node (lf 3490127) (lf 120958225317938) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 8560235107285029503032) (lf 548883)) (node (lf 4362346521) (lf 8855301930079440338968) (lf 4362346521) (lf 4362346521)) (node (lf 16174932173) (lf 972852292208812040) (lf 16174932173) (lf 16174932173)) (node (lf 9224480056519836713138) (lf 9002758780282980319240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 10939990040) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 102266258800686) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882073) (lf 1004418175557320724) (lf 66526426882073) (lf 66526426882073)) (node (lf 136904835801273) (lf 828753594659684364) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46731190509587) (lf 12886237248) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184567) (lf 105565599039546) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 1004413779926663224) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 7748461254658811691028) (lf 8658067577) (lf 8658067577))) (node (node (lf 7969714099905612644488) (lf 7084252365015470014480) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125358017388738) (lf 138554572243056) (lf 125358017388738) (lf 125358017388738)) (node (lf 7449976939) (lf 1044957723190165586) (lf 7449976939) (lf 7449976939)) (node (lf 3309867) (lf 9002983976757023670310) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 909834884116725828) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 9150503878454858579992) (lf 3691372583) (lf 3691372583)) (node (lf 63227757748243) (lf 105013292728332) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863588) (lf 7748461248061741924360) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 7852171315) (lf 1135002771931267118) (lf 7852171315) (lf 7852171315)) (node (lf 1794139) (lf 860288695038050342) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 1098979471933243404) (lf 16980599019) (lf 16980599019))) (node (node (lf 702645114753925252) (lf 14631329882) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1126004372998078618) (lf 131954281152576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1597603) (lf 945863686705791044) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 909808495837659156) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 837748701971038224) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 963883576398102606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 127558315901032) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 909834881834975274) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3449251) (lf 8560199086184591867974) (lf 1105927)) (node (lf 7046897703) (lf 783712100559470620) (lf 7046897703) (lf 7046897703)) (node (lf 64327135158341) (lf 122608834625548) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 9002902895471056437256) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 1080971124630487086) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 14630469684) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1098983323579875366) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 1098997064119549964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 981897981551394894) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1135012667535818816) (lf 516143) (lf 516143)) (node (lf 134155989721284) (lf 1099000917779185732) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326221) (lf 801731996492840998) (lf 3326221) (lf 3326221))) (node (node (lf 14832345237) (lf 7896134284241535614992) (lf 14832345237) (lf 14832345237)) (node (lf 120410282221707) (lf 1135043453861691488) (lf 120410282221707) (lf 120410282221707)) (node (lf 8855513644349823500462) (lf 747672307484426248) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162439) (lf 7453367409167124955186) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 89619861766160) (lf 120960372801618) (lf 13356032135)) (node (lf 11745419407) (lf 112160655638556) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748119) (lf 134153237331980) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955257345633878072) (lf 1098999264485212168) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1812111379) (lf 138546787147828) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 131948912312372) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 1004410480989077554) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 801722100888190996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094462613) (lf 119859854442586) (lf 101715094462613) (lf 101715094462613)) (node (lf 1597507) (lf 14362001492) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 120959836610634) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 990893084231794726) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 918817891967991832) (lf 1269911) (lf 1269911)) (node (lf 14832738507) (lf 860285394489851912) (lf 14832738507) (lf 14832738507)) (node (lf 1990771) (lf 7453151213295266594824) (lf 1990771) (lf 1990771)) (node (lf 3293523) (lf 7305793459875714990136) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 972878681830260792) (lf 1204357)) (node (lf 6510092321) (lf 113259898847256) (lf 6510092321) (lf 6510092321)) (node (lf 13826097296) (lf 120959097962504) (lf 13826097296) (lf 13826097296)) (node (lf 68727597867093) (lf 1044909887320309768) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033517067) (lf 963859940656201752) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 864786792409727022) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769369) (lf 120959098060820) (lf 66526963769369) (lf 66526963769369)) (node (lf 9187586568371679461560) (lf 1098969576328445964) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46731190509573) (lf 105564055699520) (lf 46731190509573) (lf 46731190509573)) (node (lf 136352328261814) (lf 12482936890) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990885) (lf 120959098355768) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 828743702544842772) (lf 8658034801) (lf 8658034801))) (node (node (lf 7969822190145161560200) (lf 783705503489703952) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1026932878448541828) (lf 963882476215369804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960491) (lf 120960776134744) (lf 7449960491) (lf 7449960491)) (node (lf 3506479) (lf 9003056034351061729318) (lf 3506479) (lf 3506479)))) (node (node (node (lf 73733) (lf 3441009) (lf 8560235113882099269700) (lf 73733)) (node (lf 56628003266567) (lf 981868287690965016) (lf 56628003266567) (lf 56628003266567)) (node (lf 102158438020455122562727954) (lf 91265840758796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138554908754148) (lf 828737105475076104) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 107212853477404) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864341) (lf 100061195714612) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696389844702937114) (lf 1004410480183771174) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846315707) (lf 1098986069003108364) (lf 16846315707) (lf 16846315707))) (node (node (lf 85772108734596) (lf 16107724912) (lf 85772108734596) (lf 85772108734596)) (node (lf 1532061) (lf 7896125303430559924288) (lf 1532061) (lf 1532061)) (node (lf 7852597349) (lf 1004421477313478724) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 8560235087493820203028) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 8043645186436697161744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081294923) (lf 117654187327572) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 134155184103540) (lf 7584210991) (lf 7584210991)) (node (lf 3408193) (lf 1044953867785797674) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 8560235117180634153034) (lf 2617368583)) (node (lf 860169) (lf 10469408796) (lf 860169) (lf 860169)) (node (lf 48933972254741) (lf 122609640030220) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 9002920909869565952008) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 102265520603188) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 16912449588) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766861) (lf 107764957872170) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050869) (lf 1099005860212703244) (lf 17249050869) (lf 17249050869))) (node (node (lf 48929945346069) (lf 117653516222531) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564847) (lf 8855419045659984740416) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1004418178912763974) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 1044926379994726438) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 7084252369413516525592) (lf 778273) (lf 778273)) (node (lf 129206509461643) (lf 122608834625599) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242088) (lf 891787497707765768) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293511) (lf 8560172053591711318066) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1140924421) (lf 864780748316999696) (lf 1044956074325377112) (lf 1140924421)) (node (lf 1581231) (lf 131951865233436) (lf 1581231) (lf 1581231)) (node (lf 118211661586583) (lf 1004393986301149204) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 747678904554258444) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 864791189650931766) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1004421476105519154) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 1098959680723828756) (lf 2105567) (lf 2105567))) (node (node (lf 119309428007063) (lf 136350381572192) (lf 119309428007063) (lf 119309428007063)) (node (lf 680003) (lf 16643981396) (lf 680003) (lf 680003)) (node (lf 7584161893) (lf 1044946171204460618) (lf 7584161893) (lf 7584161893)) (node (lf 3490079) (lf 7453367402570055188518) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 1080947480969248792) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 1004403881100640264) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 8559955857719852957704) (lf 8255332435) (lf 8255332435)) (node (lf 3490135) (lf 990899682509619256) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1098999267706437688) (lf 1204359)) (node (lf 12953329817) (lf 10201333784) (lf 12953329817) (lf 12953329817)) (node (lf 16107798672) (lf 1044957718224109576) (lf 16107798672) (lf 16107798672)) (node (lf 68727329169461) (lf 7453286321284087955464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944059559941) (lf 878297595318222876) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 11677728814) (lf 133603213631667) (lf 133603213631667)) (node (lf 12691900407449987481624) (lf 1044916484390510612) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 8389615731) (lf 1044932977064558604) (lf 8389615731) (lf 8389615731))) (node (node (lf 83418980732527781374738436) (lf 1116998271643877440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261784) (lf 918836584202731578) (lf 136352328261784) (lf 136352328261784)) (node (lf 1990887) (lf 122607895412792) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 7969876226739257507860) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107144219) (lf 79170474770448) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 8855401037858544992332) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 1044953867785855064) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 1044932977064558634) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 972885278900027460) (lf 4630618117)) (node (lf 1035927981531652258) (lf 1134990677303263256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970954113218) (lf 122607492284428) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 7969876220142187741192) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 11678277678) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 105558753935412) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 972882534013272102) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 1044946171204288524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659603) (lf 927853686511222860) (lf 5838659603) (lf 5838659603)) (node (lf 2072769) (lf 9150503900445091135552) (lf 2072769) (lf 2072769)) (node (lf 7315693637) (lf 1044942878508122180) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 972858890620960788) (lf 3326211) (lf 3326211))) (node (node (lf 1279039888305635348) (lf 112159850332176) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 99740291233317385855918146) (lf 1117012562409111636) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194343) (lf 127550597431391) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 7231952437086679138354) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 1044956073385853002) (lf 9597689991)) (node (lf 58827831894059) (lf 1080949679992504348) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106587207) (lf 14765514764) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 945830695786921992) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971768328) (lf 112163272884276) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651826838) (lf 113256140750900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944780) (lf 122610042732586) (lf 138553297944780) (lf 138553297944780)) (node (lf 1056891) (lf 6789149498030877360148) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846101) (lf 131954482479188) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705568800) (lf 13690896460) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 1044943978019749958) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 7748434242956652068902) (lf 3326229) (lf 3326229))) (node (node (lf 188431) (lf 8855139800492854706200) (lf 188431) (lf 188431)) (node (lf 8634058123378647646346) (lf 105012487356424) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200706664) (lf 1044909887320064008) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293515) (lf 8560235103986494619698) (lf 3293515) (lf 3293515)))) (node (node (node (lf 684626317392527492) (lf 963877532305375248) (lf 1098997064119713880) (lf 684626317392527492)) (node (lf 16174817455) (lf 1080949679992766492) (lf 16174817455) (lf 16174817455)) (node (lf 9076798002144061472918) (lf 1004403881905946644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 909808493555515404) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013723795) (lf 100066497560630) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 12214599734) (lf 3825639449) (lf 3825639449)) (node (lf 12987084341976450662432) (lf 1044957721042681906) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056383) (lf 7748434233061047418900) (lf 2056383) (lf 2056383))) (node (node (lf 101715094446217) (lf 5756068777307456864272) (lf 101715094446217) (lf 101715094446217)) (node (lf 1728707) (lf 131955757547606) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 1099000918181838922) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 8560172046994641551398) (lf 3227941) (lf 3227941))) (node (node (lf 1826959) (lf 7896026202248525037592) (lf 1826959) (lf 1826959)) (node (lf 12322920488879339913230) (lf 891817738707189768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 6567788562548890320904) (lf 16846332147) (lf 16846332147)) (node (lf 3293529) (lf 7969885253729721565240) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 909828287046959160) (lf 90119)) (node (lf 4362346525) (lf 7896071238244798824472) (lf 4362346525) (lf 4362346525)) (node (lf 13893165199) (lf 945860934235734024) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 990883186613731336) (lf 16846315731) (lf 16846315731))) (node (node (lf 83572548509828) (lf 107212584681496) (lf 83572548509828) (lf 83572548509828)) (node (lf 16174817425) (lf 95663954493486) (lf 16174817425) (lf 16174817425)) (node (lf 48934106603545) (lf 909808494965243924) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956185305) (lf 81371108376588) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7748434236364146507923) (lf 1135007172595253302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 100062001266742) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 882806688410271800) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 7231952420594004721684) (lf 1958079) (lf 1958079))) (node (node (lf 119309428072601) (lf 7895891089861657165840) (lf 119309428072601) (lf 119309428072601)) (node (lf 11953940565910645915652) (lf 16643981408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549880550) (lf 122610312167506) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457321) (lf 8560235097389424853030) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597579) (lf 3178861) (lf 7969903274725300846660) (lf 1597579)) (node (lf 827445) (lf 7896125281440327368728) (lf 827445) (lf 827445)) (node (lf 50033483997203) (lf 1098983321566609416) (lf 50033483997203) (lf 50033483997203)) (node (lf 112434676557187076642734132) (lf 7231952413996934955016) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9887797112474236461066) (lf 837759151358033948) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929061901273685835922) (lf 8043708253324154880046) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354006220952) (lf 105014500868134) (lf 136354006220952) (lf 136354006220952)) (node (lf 8255332411) (lf 120958627545100) (lf 8255332411) (lf 8255332411))) (node (node (lf 86321931657363) (lf 1597524) (lf 86321931657363) (lf 86321931657363)) (node (lf 16845856947) (lf 117660629778496) (lf 16845856947) (lf 16845856947)) (node (lf 1925283) (lf 1004411581708681284) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 8560181044298291658772) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361547) (lf 819734303461523472) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 1135019264605683788) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 1099000919121363032) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 1044936275599491114) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 1044942872938086468) (lf 13221568645)) (node (lf 319497) (lf 981868288093667352) (lf 319497) (lf 319497)) (node (lf 48933972369477) (lf 107758515421196) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130803) (lf 7969885227341442498568) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 963877534318641198) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 13825065012) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 1044957720237375526) (lf 138003407855771) (lf 138003407855771)) (node (lf 1711438235534573676) (lf 1098993765584617484) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 14429659287) (lf 1080976073842098252) (lf 14429659287) (lf 14429659287)) (node (lf 532543) (lf 963875879145603136) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 122608700719172) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 1044916484659019796) (lf 3178765) (lf 3178765))) (node (node (lf 10805813397) (lf 138548129792016) (lf 10805813397) (lf 10805813397)) (node (lf 120410416455883) (lf 1135024762163822678) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 134148204101727) (lf 16040911055) (lf 16040911055)) (node (lf 3260741) (lf 828760195219259442) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 990910679370891346) (lf 13355835527)) (node (lf 10994736881380318601226) (lf 864776896805077020) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 103367511432038939215052822) (lf 127550328922124) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 9002983960264349253640) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 13087014964) (lf 1319057) (lf 1319057)) (node (lf 31339772813337) (lf 138546787287092) (lf 31339772813337) (lf 31339772813337)) (node (lf 138553297830044) (lf 860288695843356722) (lf 138553297830044) (lf 138553297830044)) (node (lf 1007727) (lf 8560036929110215540756) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210760) (lf 117658683703382) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105537) (lf 136353133035596) (lf 2105537) (lf 2105537)) (node (lf 16577781927) (lf 945866978798223434) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 9002812839971183280166) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 819738698689445912) (lf 1319055) (lf 1319055)) (node (lf 59928551710733) (lf 860278797419986952) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952553) (lf 6567707497755597504520) (lf 17248952553) (lf 17248952553)) (node (lf 3162451) (lf 1044932977333436466) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 9518817189505810874372) (lf 3408225) (lf 9002956965054864048184) (lf 9518817189505810874372)) (node (lf 6509830169) (lf 9150449835259330035736) (lf 6509830169) (lf 6509830169)) (node (lf 13893214353) (lf 972882532000006152) (lf 13893214353) (lf 13893214353)) (node (lf 2007157) (lf 828737101985300488) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 13087473688) (lf 5033271307) (lf 5033271307)) (node (lf 63225610018867) (lf 7600896323561772761134) (lf 63225610018867) (lf 63225610018867)) (node (lf 66526963769429) (lf 972882532805312532) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812360920) (lf 882796790993436684) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 29139004497941) (lf 12885450816) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297241) (lf 7527136375461634375738) (lf 136901614297241) (lf 136901614297241)) (node (lf 13060808272824844976194) (lf 1004418177973239864) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067569) (lf 7969822183543728963604) (lf 8658067569) (lf 8658067569))) (node (node (lf 7969822190145161576596) (lf 702640712344371216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 112163408068740) (lf 138555109113976) (lf 112163408068740) (lf 112163408068740)) (node (lf 8255283307) (lf 115455969452114) (lf 8255283307) (lf 8255283307)) (node (lf 3326251) (lf 1044956070969933862) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3285391) (lf 9002920942854914785348) (lf 1089541)) (node (lf 3154436103) (lf 7896134288639582126104) (lf 3154436103) (lf 3154436103)) (node (lf 102158438020456222141603906) (lf 81370235961356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863588) (lf 7969822176946659196936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973579) (lf 89620667334684) (lf 1140973579) (lf 1140973579)) (node (lf 64324987412501) (lf 837769590141796404) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 1004403883113906214) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 972885277557686284) (lf 16980599003) (lf 16980599003))) (node (node (lf 85772108734610) (lf 1335392) (lf 85772108734610) (lf 85772108734610)) (node (lf 1581243) (lf 136352327729216) (lf 1581243) (lf 1581243)) (node (lf 8929278100447367282850) (lf 945863680263340100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 9002920916466635718676) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 105562780467216) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 981897974907617358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211051) (lf 14765514860) (lf 7584211051) (lf 7584211051)) (node (lf 3522875) (lf 972885277557686314) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543577607) (lf 3506553) (lf 9002956972751445442630) (lf 1543577607)) (node (lf 7046750217) (lf 95667980976156) (lf 7046750217) (lf 7046750217)) (node (lf 46734814781461) (lf 111057050353676) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 7969903241739952013320) (lf 16577880279) (lf 16577880279))) (node (node (lf 7600842263877932630150) (lf 100066497314868) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 786484) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1098969576328912934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 127558113624076) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642887) (lf 113262784675918) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 8855401031261475225664) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 909835982755938374) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 828753594659717158) (lf 3375377) (lf 3375377))) (node (node (lf 990879889489084564) (lf 79171280338960) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129206375243915) (lf 12818571276) (lf 129206375243915) (lf 129206375243915)) (node (lf 1974385) (lf 801715503818178568) (lf 1974385) (lf 1974385)) (node (lf 3211591) (lf 7748515314347014651954) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 79169333919760) (lf 1098999269451268178) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 10469670940) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 134148203995148) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 1044909887589253128) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422724115) (lf 138551552344116) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 138546787385396) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1004411580500721714) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 828743699055067156) (lf 2105595) (lf 2105595))) (node (node (lf 119307280507029) (lf 1080983770423492698) (lf 119307280507029) (lf 119307280507029)) (node (lf 565315) (lf 14630469716) (lf 565315) (lf 565315)) (node (lf 7584161895) (lf 120959835824202) (lf 7584161895) (lf 7584161895)) (node (lf 3359007) (lf 8560118003799113007142) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 83568521281560) (lf 1269903) (lf 1269903)) (node (lf 121509793849541) (lf 1004400582565707784) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 7748299118475156291592) (lf 7852679251) (lf 7852679251)) (node (lf 3342675) (lf 7453367412465659838520) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 9002983986652628320312) (lf 1335429)) (node (lf 10805813401) (lf 10201235480) (lf 10805813401) (lf 10805813401)) (node (lf 131955221430416) (lf 120955406639112) (lf 131955221430416) (lf 131955221430416)) (node (lf 68727597867061) (lf 1098953083654062088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624270987) (lf 963877532842246168) (lf 13624270987) (lf 13624270987)) (node (lf 63225878437907) (lf 9298023799943902789678) (lf 63225878437907) (lf 63225878437907)) (node (lf 12691792317210438565912) (lf 120956211945492) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445854497302006923448) (lf 101158828195852) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 46732801187861) (lf 963875884313002048) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780440) (lf 12483035194) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876163) (lf 122610311954488) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 9002839851673342902292) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269787) (lf 819734300642934800) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 981896874993287244) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 120960775348312) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 1098969576329019430) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 9002956971651933814852) (lf 4630585349)) (node (lf 100617059360903) (lf 83569326850072) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 122606686879756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138555110105316) (lf 9002839845076273135624) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5301723147) (lf 1080971123422527516) (lf 5301723147) (lf 5301723147)) (node (lf 7852171285) (lf 1116992771199516724) (lf 7852171285) (lf 7852171285)) (node (lf 121510733439179) (lf 1004411579695415334) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 1044943972181000204) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (node (lf 2072763) (lf 8043699256020504772672) (lf 2072763) (lf 2072763)) (node (lf 7047258181) (lf 120959433957444) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 9002956945263654748180) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 864770299735310352) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 1080981565829988436) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449927727) (lf 134155183489119) (lf 7449927727) (lf 7449927727)) (node (lf 3440961) (lf 1098997064119549994) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 9002956974950468698186) (lf 4764852231)) (node (lf 7046897673) (lf 918820090991247388) (lf 7046897673) (lf 7046897673)) (node (lf 64327403610133) (lf 118760074313740) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 7969939270536971042824) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224988445433233416) (lf 105564055535668) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010591510958326464662) (lf 112155823800372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733389981) (lf 122608700391466) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050845) (lf 134148204101644) (lf 17249050845) (lf 17249050845))) (node (node (lf 18143619751945) (lf 117660831105108) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 9298140903429819285568) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1004421477447696454) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 1098969576328478758) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 85772107743256) (lf 221207) (lf 221207)) (node (lf 8634058124478226456770) (lf 122610042732607) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657386792662171752) (lf 909801896485683208) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342663) (lf 9002893911361545863218) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1677860873) (lf 13087408144) (lf 1098999269853921368) (lf 1677860873)) (node (lf 1433745) (lf 136349911810076) (lf 1433745) (lf 1433745)) (node (lf 9076798002144061571270) (lf 122605478952980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 801722100888010764) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 9150449851752004452406) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 120959098306610) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 6789203541226405904404) (lf 2105535) (lf 2105535))) (node (node (lf 88520954912905) (lf 136352529055840) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 16912449620) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 1044957722653294666) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 7748515307749944885286) (lf 3522847) (lf 3522847))) (node (node (lf 1564823) (lf 1116976278525083672) (lf 1564823) (lf 1564823)) (node (lf 61028197556295) (lf 882810539452432392) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 666607518889443336) (lf 8255332403) (lf 8255332403)) (node (lf 3178841) (lf 8560172056890246201400) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 1044936275868319800) (lf 1335431)) (node (lf 12953329809) (lf 131951596797976) (lf 12953329809) (lf 12953329809)) (node (lf 1728595) (lf 105012488142856) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 7748434226463977652232) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 42333143965709) (lf 89620667072540) (lf 42333143965709) (lf 42333143965709)) (node (lf 837769598262853778) (lf 138550143057966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136903762043033) (lf 1044957719029415956) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615723) (lf 1098976173398310924) (lf 8389615723) (lf 8389615723))) (node (node (lf 83418980840616371656237074) (lf 1135012667535679552) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1531963) (lf 102261024522298) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 1098979471933300792) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 990899680093700116) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107127827) (lf 963849490866274320) (lf 6107127827) (lf 6107127827)) (node (lf 12027664488512300269574) (lf 9150548943038434689100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 137454927306954) (lf 1044957723592818776) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359031) (lf 1098976173398310954) (lf 3359031) (lf 3359031)))) (node (node (node (lf 172037) (lf 3178869) (lf 9002983993249698086980) (lf 172037)) (node (lf 1035923583015338118) (lf 8043744270026546003992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981902380672499858) (lf 105015708942348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 990899679288393736) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 13087653934) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 105559559241780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 1004421475300212774) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 1098989367538040844) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 112163272949836) (lf 5838921751) (lf 5838921751)) (node (lf 16980123805) (lf 9298077853035035983936) (lf 16980123805) (lf 16980123805)) (node (lf 893029) (lf 1044942872669577284) (lf 893029) (lf 893029)) (node (lf 3178761) (lf 9002983966861419020308) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635340) (lf 9664364560) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 99739700883462732043010058) (lf 981902372954128470) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 127558314983528) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 7453313365971596410930) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 120959835930698) (lf 10134560903)) (node (lf 1342104577880973322) (lf 7084387479601361141788) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 47834326425623) (lf 14764728332) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 9002956938666584981512) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956873) (lf 113260637044788) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 117653516222516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510666272924) (lf 14764728362) (lf 121510666272924) (lf 121510666272924)) (node (lf 1056887) (lf 7231871355800711905300) (lf 1056887) (lf 1056887))) (node (node (lf 48932092846089) (lf 136350381572180) (lf 48932092846089) (lf 48932092846089)) (node (lf 1441222253865320480) (lf 117661435084876) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638257831) (lf 1044957722384859206) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 7969795171841569341478) (lf 3424537) (lf 3424537))) (node (node (lf 778255) (lf 7084333434206809341976) (lf 778255) (lf 778255)) (node (lf 8634058124478159274122) (lf 74773166129160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 74774038544392) (lf 16175194345) (lf 16175194345)) (node (lf 3342667) (lf 8560262125584258891826) (lf 3342667) (lf 3342667)))) (node (node (node (lf 684626317392527492) (lf 981891930814890000) (lf 127558113656936) (lf 684626317392527492)) (node (lf 16174669969) (lf 819750793317351470) (lf 16174669969) (lf 16174669969)) (node (lf 9076798001593970114710) (lf 882810540257738772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 945837291111350284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 107214598209590) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 131953610063926) (lf 8120639541) (lf 8120639541)) (node (lf 1585337444088922144) (lf 122607492759602) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 7969795161945964691476) (lf 2023663) (lf 2023663))) (node (node (lf 119307280490633) (lf 684626311687372816) (lf 119307280490633) (lf 119307280490633)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 972892981051457618) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260709) (lf 882796793678037030) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627507527822) (lf 9150404799263056248856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893198023) (lf 1004411577682149384) (lf 13893198023) (lf 13893198023)) (node (lf 16443662547) (lf 6789149491433807593480) (lf 16443662547) (lf 16443662547)) (node (lf 3359067) (lf 990900782021263416) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p31603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450e0f181ed03254506078803f056e1144865913fa18604823adc80b0eb544f62f385e10e1144ee112814301fa090428e82a2a2730c2431151378d0a06040438301067e0c7289ac6d9060144ce3e5875d8f621d7272cce5908a239b2898c51b0a3a1af231bc5690c6d44be08b81bc84731bf437d86f904720b7c0fa8272a25b123c27e48338bb2216442d8832a2571c4c1ae512989d61c6c27f51278a7e164c04690eb04c6449685a87788eaf17c422b80ef02420a643cb8756a2471aac3908708a2430de427b84f50761447e33b86890e1144760ad84570241446e04a82628f2f214c3cb511984a2091c7b441958a8614fc8254191832207940ca5117820a1112160c34b05811d063a087c2a22b120c2458a24a10b0d1c8425113806e0e1211fc22300da09bc11f5111858a18da887c3470e3643cc87d910d8f66442e4328790a213203c883c85b0ecd44160a38192a1e318fc87846ab8d5a1aac2975103844608fa31bc2230c6d44062a386830b0143fe0ce84b4a1fb16d42ed50fb8b6a08b413550f98e421c24355859d0a5d43de2758215210a13fc87ac7bb102b205c40a50f386960bac84250f1869608b42da826b03ba0b0a877c145043a0c2c0c950ed8d52068c19046b986a21ae486fc5bb0e11431627983510d761c221c8c0490721404630581050545400e2fd852f0c9218ca39bc50f0e6e16aa3f5c2af08b203bc09147d98aae016c1d1477b8ef61d0642a87408113022480985491fe6151c80a87d91d490226044878b84aa38ba34cc6b10e111a5634c86f10d291cee414877c8e5b1f343e0438f8a2e14441d640898e5a02242b6838f0a991cde413885310351cb686d8089202e437c28c8517218a1cec7f990ed1e1e00fc80a85310a26144411f8fa304d2164c11487790efe1cb439b878b04c60254808900307de1fac1ee50ed9f46022480b90df0a32145c862873b1fe6011c01680f91f8217c40748531202a43b43bc872d0f2e0a6415d80fb2012206c1ba85110b26143c2aa82411ed543b675290eb807608a2868c5910b51431628c8517056e0ab47878fc1008a03e4016473ba1a20f8404490170a2e144c87587790e5a1f9c39d80451d4a3c3c1f284592006404486283dc8e7743ac3c0873b0f92010c1b790df0112405c29885190a2e00b48768f0f08b20e1a876c7810e761f241b78089202e14c407d9009089a0e1a875c0430a6208a2868c04306de022480b90eb008a3c3c86887c90e761e0486550eb8086437c04490170a62146428b802d21d61f2439d8781008608a486582ad1e1e03e47e050eb86de43441c48f0f089a03ec80450e98b2616a2873c217031d43961c290e38b5643863e28829908e20a286fc06121b709247b54089a02a437c044854b1fe6010c1b790150a62146428b85111a22344c114824904aa3dac7178061047e3e8c134826d0b26436c78782ab1f82438401681052012113c1c387c10e5a3a943c5808d04c543862c9836f0a62146428a8015054a3a9418f83e9011a09941c290d5a1aa1e2a86dc5190a2e011486d40898a963fcc021836f202a14c486e8385202a022400d85190a221f04396878b04923dac11f8269215e3e8a86fc7810e761f242a58ff300860dbc298838521bb0fa475250db805a03dc0bb80e300fd1fae3f58451202212dc80447eb8fd6431480847d98076405c29885190a2a0dbc1bf83e90a9a1f6486d90cb04523f0478780f9054a0c7c7d1808d0b2609943c5872d0f82209c1c4861d0b551f661f4836f0a62145c28a87790f021cb439d87d90f920e24868844d1e1e404480480fb088612b425b9003011e16441e150db8a62151c80b82ad0451436632b815105b5435e0728080a1ab214c3e0438f804e004c1c783f12021434e00d8013010105ae0bb816b03fd43462a0804108b20e22867c6090d760a92866c45101e2048a865c543056e08a2864c65702a211ea863c20903c213f43b788651019431625684b720120dd42f780f10869430e3bf8759905e1d62860c7d910a61d1a85fc66f0cf61c22424c13b0c7a059c3358763102e213a09ac66b0f3e2194424412f8d5e133a043c135002a04ba042c0870022021285ec6750d0e1c2285dc55f059601a412040f781ee03d40ff50b989ee172c2054b9f844a2e7a3eac80b0fa920c64328830a16f214c3ec439586ee0e523e6c72d0f9942861bb90a0a16b214c3c550b386ee0e3a858c361063942be2c98262a15b051c0ff4fad8b2616447d650ab8e6e1faa412c55307411cc639888248f331cdc3cc47cf8e621f3a854c3c10fba1e32853c5ab214b1f644298826a14716ac2d4870f0bb542862a58394a13f17a42c1509d81f204ca3eec73b0fb9426e1bb8392a13303ec099509781ba4256409875390721d4a849c14b029e00b2848c14d029200b257bc143028200b24ffc6af0356133a4fcc0b301b518de036824086bf0d1c1af463181f20a8a180c6370a2a18c2173c9ff05ce0c0417489f885cf27fc57b82e7141d27fe17d82e305f227fa521c491091e120c5214b9f81f218041514a2d945a2e942458b9ea11f085c0a28192a11b069c0d583dca00f423480383e91fdd42361f383e51ff10a76111851d053a090a845c6f70dea2f06032806903fd2efe5e0848f090a2efa5e0cbcb09062f02844c4471e65421e01a803f0076372a842c21506b9) (ReplayFast.packedGroup 6 0xfa48a646ad8d5a437a429c34d215121360a2913a908f0d1c895484186de451a41cc36f222520962cc911a902f13b487f480b86e22092403c03f21951fae38f90f28f7f01043f543c586e60f1227fc21113f10e8e27584fe873b0dc41ce434b86e20e8a161c34b058509ae1a6826a87830dcc1e042bf86960afa1aec34706b90d6e1a3835a86b30d1c1ac438586de0e121c0c36f07010e261b7838888670dd4219439f86e20e7a1d0c37107410e961b883a4885f0dd4217443786ea10da218c375086112d627684b487f713c41fd47718f7e1dc23dec7bf0f791ebe3df87ae8f4b1efc3d241e1902e07823b5c8170ed51f9640b87e48f63205c4034755902e1d523b1c8170ec5003e3d8800e8f071ec43c1474d8f621d323a2c7b10e891ce640587388ffb202c3fe474b90161d2a3f6c80b0fd920de41c88368fc720e43f1478790721e1a3cec84d0f391fce42687f2905f216c42c480190b620023d4c85b0f51207e432881e8e7b219439e47ff90ca1ffa3f0c8650fc11e9e43287a68f3f21943cf4823905e21023fdc82f0ff51f6e42387da8e93211c3a447f990aa1fe240dc85310351cae429872a8fcf214c3f346ed90ce1bb2410c8690dd9207e43186ec8a1f207c287481d903a143a40dc81b0a1d1dde411850e8eeb208428741e18eea07823b9c77303c11dc63bb81e08edf1dc40f0473d8ede0782007c73d001d1ce639c800e8e6b1cd400747338e66003a397c72f001d1cae395800e8ecf082427584ff101e216c3b3819b037a216435186c5101a21943d382af06430d24190432386920c8a259c4ed09651186277846088cb13bc232446389de118a233c4ef08cd0ff627883fc877f0dcc1df43c386e60f0a1dec373077910d61ba843489f313ac27c44fb89d613ea844c455211113f610a84fc87270ddc1c9412f89e604ba8b2c22322c9453e27a914ea2df0df48b751118ad244428dfc213225146f638f9084a29316648a451178c16445a8ddc53f21d5433e11290cea1db0d2487647d986e21f621c8c377072146e62a4909a93ff13644ff51b7809242ca139c35504e5102e27b840a899713cc265438d86ee0e321efc37b07bd0f661bd83d887af0dec1eb4631844a18c216cc35305b10b761a982dc85bf0d4c16f443d86fa10f2196c351065909061118240847b088c11e42438446090a14fc225053d0a8e11282a2888b0df4222443f86fa10fa11dc22304750ebe1bc83ae88ff13d423f447d89ea11f223dc4f508f50b5e1a982d685b70d4c16d42a7844a0a9a150c22505410a9611282a487630de41d843ad86f20eb21d4c37907510eae1bc83aa87b70dec1ed43dd86f60f72221c37d088511de27a847688f313d423c44d389e6134a267c4f3099d133627984cc89a313cc268508d86f64232064c379019145ce1878f30a2c70df48b1452d8a5a45ca864c4f5219140461129010a1b30d4c86c50bb844642ea850c049214146d62a3862ea367073404351b190221d7e426875e847f15a411f51af9dc63bac7c6cf8d08aa3e028d6c1c103fd46ae8998386a35314743174785909a1e123fac8170fe91e8642687a09087210c31151a78c4646961c388438f92210a8bcc0ef22f53b867709178a3471d6c421515980ca031488150318ace157c34840c980da15a41d840c581920314016438786de0e1a7bcc51f0042440a798c3530c9a051416d44fd89d61c7c27e4f1b9e62112422b84531e353cc67988451089a3c72798cf3108b240c27bbcf77060645627bbca0105e22bca220c37d08813b8e7bb8f7908b23b8a7bbc45708a63b7a770d1a31dc211647bb51a388a2113476f51a1840e467e0cd81bca33b1144819503588b2114481a519b8e2e13bc8ca84210ffe2004432885b101a1fc489681d108c9466638b848f230a465e1048819037a1db63df876ca2eb08548ba519583461aa421084b2a327086c0c5450189d614021c9c0470725464627a84a0a31f157c2c2518d8926123c2428a40a31716f42dd852ea3130d4c0a282d6a30f2044425c84d10954616275820909f9460e2af8580a3030184022807c9d7f0f8c1f48ebea06f3c9481f844b206d45fe7a29045089e41ba8bec6f10df21b6a8bdc36f0082048489983868883182c22051799dd63e242278f80a2ef32946c9844f1a9911060828440a2eb13ac38f84fd21ea0d7a258c19d084212c28b9c51f004209028b8c1e303da062a5e2c593011a143c13188230f1f1ec43c74bbf83d607e40c54a4394862efc2108bc4a2df03ec221516d8032008403e516ba2c245928b4c01d00f9459e27a84a4a2cb0184120516389e613d421e51618ace158c384515f842e062a8aec37d01f6110286fc72321bd456e1be8440a2b327ec1758a00a2af086c0c9515586f215741d648318446157c11e479190621e42854c0b304d53b4638686170d8917261768eb08b8b17242e2852e9d77117424c438386de0e0a758c08d04c92b0e246848b170d2ade75d8eb107c63b424fbc08d07ce42a2183c40107bd0bb685a874685cf0b9c4fb82ed15620c1c55b42ed85da0bd456149f785ce27dc4f382ef13d1454e37c86ef0d2d454638786c4a29f051c23d50a986e616648549148a0870f94821514d807a451a8a5c1e303da06328a4c09504c9451e29e8388a28b0fa429e859306de023401e826521aa0e223e4c80b0f91)) (q (ReplayFast.packedGroup 6 0x96c2a58547196233141298255195a2f9c189818902fa32f463984551569096e1a982e306aa29fc1a88aaf258e30cc6648ca7007646ec12e825b0f021df43a5882925ae0f841f4838d19614b5e1a8834f0b5602a435f81b706854b461898caca5974b1418a52c78a7e3322171c353069e4b2c968831325ae32f496d817d18e64b7c17185390a864b1a96fc45508ae32c466692dd8a960e4a171c353069e4b4418992db02fa31cc96e803f02a60b8c09087590efe08a296ec35106a603a4077829f19514b6e96b8cbd06a60d3c96883132596196417181f706a207a45f3818d006a49ec6548255198a1a0c66685430be2330666088458c46211496cc783045133062298cb1198215241f88390a5af0d4c1a792d106264b2c3468189198a09545f352d5a1364b4c024818aa5a715241c952d1995a094c1288cc517ce0d541a780e5259f17a414452cd8bfe45ba965c2e306a60d3c569831505e632b2962c6f706a61c0c1a786910d1e060418942e3a58632a4962835106a60d3c58682e3195a0c4c18a92c902fa0aac63952c386a20d4c96152c997ce095415692c7998a1a0c66652c586a20d4c1468ca925870a8493d860118e60adc66652c186a60d5495fc06104754af61a486a3103d10e628e83ad087211fa91bc609246d1b1e35186c6a577027c10281bea47302ec91c52b9828e063295bc6a10e22082495ad15924614ace10792b182c61d7c4088500a55f06cc35d84cea4e71c4493952ad817a02fc01652aba3d20d72954c19b254f1a8c19052a58caa0b7a926c21324994a8e10985008587191409f82c2a5431e843d5529f8a8a0e1a3d2c7a510312ade2d985d885eb0bd455b529d85ea04e431f82c2958728745618b7aa52f4a5c51051cf8aee473a94ac15108fd488e1079222a0bf083c0b3505ba0b62dfc24a8a18a0b712242458a20a05318f43334ab782724a5242ccab710b240a41f4905e81ff040c07f81fe9d97416c76583e520794a6e0238082a53312445ba5297891e285a94ac717041e12549115293841a1c4c17c835ca4870d440d481fe853b0a74921526f827e49ba948c04902611ea63d487b4a3cf08548f352098d524822947c6010c6516260ce912e8b0f161c2888588a51b1c3c91dc21324754a2e84a80d88ee71dcc06c5285a50a06bc14f5285a0224a141505289821e080c0de5287841248c23d6c7ad03794a1630484cea19f1be486782daa5070b5c32882a4a5030764190527f851a43b293ec28d064149d61079274a4f703e414f527982a211f293bc14708f949d624892738a0245668ac86c4a2d71c448b5527186fa0dec266526f8c8a0b02936c01d025547268e480da8ed3036c3b481bc8f5b1dac3d6526ba1da1e4e3d48792a4d3060404352678eda1b12851c7470e96206c41585b12146154440f5265814a498e3a687ca83331ce43c6410b82160662930c045223a00b292fc17d008a447403e525da2b2140292dc047216547ce35791f2a4b305140c752578a26148c31952558a8e18ca929c801101d446e079911aa4a301dc06d524f8ed61eea926c0b501b1492e90f8386a4931e6439a5247834a069c01652458bfe4572921c2cf05451dce3a98772a44301dc09d81672442036a920c54b0c6548fe2d5923d8e9a20b291dd22f237d48e62dc83faa46f181438452358e561de411452338dfe09ca918c711074548be40988370ea6203488580b30b6a43f4429824f01b50c8e0cd86a3064548b62a5909aa15b13d4856522b8e260d7c3639229905e1ed2913c129024e00b2912c2152275488e28091b102cd48863af8750a43f1e0c3e5521da12a140290dd10b0e9d48660fa818aa42f1aa41da84b4a42b0d743b18166a42702ec1fe5211840e44ea872c6bb09a506660cc81bc8c87191409f84668b6f1a8c0cd83490e220824275880d101e1e9c883882f06460c840de81bf0d8e1b14872808d0b2617c4077809f0b52209c85a87971036098c14c86430b6e207a907c14505b547862d991e0a41b475c2ec47658ffe1d923b6c76d10c1482e0d186a9064548260d184b4a40f079c0fa818ca40b051416e52038abe48060309102a3ff0f1c266516ba2d60e8a8fec55f220547ee0c48084a3f31c4c1af51f78ad20eba8fac19d0d4212d28f9c3c709a147c60d986bb09a1177608881bc8baf177437085d6a3df081c8f6c71d06bd47ae06d91e98eaa1eea8f3c71f06bd44ee38f913aa3cb06448f1c1450629478605a83faa3bf151c2c251dd906e176a8edc19b037d47660df91090745475e3de883c8ec71d8c3dd51d5a23a02028e9c19d0d42474621084b2a39f16cc2ed51cd8746472e40a883aa3931f843a751c781ca02128e2c5b904d5470e2af91648ed31d4c3b451c1a1561f1a8cdc6a1096546560fa8192a31b14048b5c6c722b320bc407514da37e451e84a80daa2770d7c3dd8815074544b63c78776a257207c406511d80ba017c0ff511b8e721dd284bd097237d444e0f08820a1ff15048d350f9816a036a87bc7af103143ce082860b054943c6008801d02654396362853b0d8d437e1bd90f8860f0dec18350c789d6431a865c36f21c942a631e919a948746345215043844645aa81bc2f321e12126246884893f3088c8ac48699e3640da258c4ed0961219e019911c90cb1c5c8964863868e43da42dc4ed232921661f3904290ab) (ReplayFast.packedGroup 6 0x107c72483af08b6432499593291cde4144841532b9daa3774828c15b20a14ca6078932b02b64ca4738532b81e24144992913fa27e46ea992c2ab05463fa2828c0f10bde10cc3f7875d056e0482724d32520a239240ad9140a65317bc2199327a5da201a992c45d0902107c5ae8b6d08f2051c50b815b1cde39c46ee83e7264a1e04403532588ba11dc23c86ff03ea051c99283db142e3cac0ad8e50a64b1fb43ea83f508160e7c1ce83dd001214242568436a52b195c94a53238a2614441ff83ad00360f6a990c0430451429e047859107ce429c1e052fd807600d46e94c6d84b60d4c1a78249048e0c4c18a817d0d06306a61fcc5d18730d441a781cd25f930b62ff8a85896e45ba424cc45012630e461682ab1092096c1a98355156a08b4542484988aa116462e8c5718da212461f931d8d0a44d2985c1bf249e211a974c0f325d14bf636c8342a5d317e421a52d787c616442d548518f7a2142965c71906b901560488055001d446e28992caa1c306dc86640938516024c2a285432611314628e85150b092f3e1c490e10b51213e1c391c10865024e0498849848a096a049cc451aba307c616804319822f3c628834518da0adc0498806868b0d441a98ca6812717bc22880f106ea096c1a287790f021dfc3f3875b104610cc21a90cd0242188c312848d0c7a04ec350819d04061c343358849109e01443d881e10e56024c25a4d5d86a20d4c93d4ce3850a160a60fc24904b52fde00a801d00fd1cee1aa834f05110a3e39d85a884b7096c147835306aa4c725f5c0110a22426a5eec7cd07410a3e671825517ba338c29c828f07c2096c60f92c11aba2fdc1c28beb0f961f142c9808d0e9a20a496b4c1f983e096a5eec25b258200d401d8bdc9abb4b045ee4ce384b64b0497e8ce31b7534f604783c099c74bf46328c1b006a0a3c1f0853f264235cc0478ce30f021f246d483f1070a34f2671d2fd19c614fc12d92e91aba014c01a837103ee0d4c38183552376094411e930b1a3214742a78cfb055a0aac6e08c9b17ce11f48ae8d890bf2446a990d2fd051e0fb46d4531fa63e00dc0188c44a63f2fdc01e8bdca63b08f4288823b2637004484d53198f1a1d2c619510f8176443a98bc5ff22b50a3e12d92e7051d4c56340857e8e831d041c35313811a33523bac7d50ee94bae86a8384851f4bac14793118a72151469e428fa5d60a3c12d530f836e139a986c4b7087945e622c9178862f197456942e78cb20b9c18b8d04a597148c3174c01802200740984bfd86a60d3c965428f851e2ff49858c01055a33ea600d30b06a60d54156930c97fb2ff469e92c104aa2fda5fec28f18024c3c5fe8255183d2ff698785f104aa4b045fe859317d54c3e6dd92c1183631941f491bb243e20e2600cc01261633ea600d30b261d0a3e1a8835306aa0a3c600930f26220074153851d04794c461a9835504754c3e1a98355261b08ec030825517d94c2e1a8835306aa0a8414f851d003a090a984c35106a635246538cea98030d441a98dc1194e33ea147c35306aa300469e8dbb06de4b0460d8c6507d220e43e087cb0f0646ec147823d0a9e206c671c59319c54c1e0999305868218d2980c08d0149300612a8c0125822fda600cc01183f4b0460f4c019802164c9804c01a60a30045fe85f9260d30069608c00a60f0d4c1aa823b047a4b0400d851b180e0f7425b8c1497fb4c141b79307103a1f3c974835306aa08ec11e92c1009a006c28d8bfd18020f6c1fa880aa60b010c1b7930707c61644982828f15e21dd2983d2e906a60d542a78553048601845fe530587c6010c11493038f022bc63e48384851f0d441a98293051e2bc2980d2c117d54bae12d835306aa4bac288823ca5ff164c40d52fda5ce096a97dc01107294be61a9834f05cd4bde2cc83c0945b116c5168489091a28aa97ac51b07b54bae975825aa5df14d415792eea5e742ac3e952f187ea03442e78416a5df17c48d152ed8fda1e02975c35306aa0e54008823aa5d30d4c1aa856900da090a6cdd2e925d6369432e8d9aa5d7198432f8dc0a5d3344468c865b1a414b9e1a9835510614b9692781bca5c7151c84f524b8086151492552e18bd2104a96fc549072101fe072807ea497492c11452db8aa60e7296ac063075d4b4604a859907854b262a58ccca58f023c05452c386e2154c40d51a38cb6115c311513987d20e12310c77f10461882666c3f1071933262a386810c5a14742c24cc58a920e32660c35106a632f6082860b054d32e62a48cb1808e0e52656c04923711e6e2f880ef195a0a643cd87970eb620fc89c8120995b0bc41798ca98242468c3114ca78c020a82639d23d015130ce04680a897cf0d4c1a781810d0a0c5a558c55300a60d2a557c54903ee07a496a49e78aba0eba3abc5f901e610ca171c0fb0261096e1a88353069e0b8c12d8ca90542404493d92c30c0232e46398ab1199a45040a9830325a1096e17186f706a61c0c1a7825b199a0ab45588757195a0944182830304a62f9c56989e7198a1a4c0bf92d3156a31cc22c8cb08eaf0d4c171834f04b6333415685f1258e0c4c18a8153155e1a3465e8c3302fa31cc01f8756986732f432c81f703d22f9c0c6803519812abe37b8703198a1a3c12a818917cd096e1a9834f04b60aac1548c73195a0c4c18a817d2591096e1718353069e))) (q (q (ReplayFast.packedGroup 6 0x42145db85b31b7e31a442a803d0f961d3499e871b01464cae104933b074542162e784f509ee2ea42798bb3076a36fc634803d1819273627a932b139a36b41f88d41210a0d845a3cb47244a2ed2842d0851786327a842c18120a242146cf4af195e220aa899d13302391fe63fc87c2939b2734142933ea68f4d1c6bb8dbf07ce31a29a3c4f309ee0f5c1ec93450a26004c1ca8d40a68b31a41f48dbea67f13dc20a5085888e36325e1c459089e37145a7ce591b192d0e27b8412939b13d44e682e116860d845a74b4389ea2f0c431c71f10c5273617084f509ee0d849a2871b268e2d0c84287bb0f72205441b91bf139a09dc99f85daa68f0b842d9871b0bb620f43de91bd06c213d4593534589ea2dea9a1c71d0b6608449a0d1dd06b94cfe27a84f70b6a16cc552533d8e3646fc99dd1cb0bb51cce3a48732a66b1c741ad532b89ea28628eed1dd0f714c96068841aa61f085438f86a1108e48a691486c4a5e7018404151f7888e414462a51a380c201140be807ea18f0b14189505189ea13cc7254e6d81de45ec0a991669cb317fc8b14e4b81f610fa6f9c37d222d313662680c9186d379e03183aa981b16445e7c53d179d17de2fb86a30535219603691f6902f13ac30a88650fdb461c33347598e4a1a5a34cc7230d311cd63ad87ed0242123421946c18abe4cb22c6c2ad056e379a253c047094e39541f88e6c894f37cc72a87590a9e11442f780f1008e00bc1ba82b70a86129c99591bb227e1de43c0877f0fce206c3ad8823086610d42c685910b1e4334312862309de205c360848d0c7a1ec46068820894f150c15b80f1008e00bc1ba9051094e39bc2af855d1c16392c02d8735011e0fac72947599be60edc023802f1cb2414484f8e6e894f11442f780f110461d648558623024210cc32c848d02a6116c25350518a860adc22885ef01e2201c3bc87810efe1f9c3ad88230866048431191a308b6054c32c84a7894e399272ccdf308a217bc0788e55008e00bc29d82b7265646ec89f87790efe1f9c41184330c4612341f88e609be739541f88049008e37ca72ac3b707193936219800906953096979842e88bf1abc26544238a3a09021dbc047009200bc00a80130022107c29885130a2a152c1c58549076e117c225845101e2414499a8e731cb230a46158de1184a399c61390c723761de43c0877d0f9a42dc3ad874b10524cec28685090be6108c2fa84e51caa0f741ed84bd07fe10041fa8e4d074a001c02c8057261e06dc0dd81b909ce078435f9324a61f046c050815301a24c3c20e533ba3761df441487810e961d6c3bc87e7216e309c61580f109ca39541ee83db097a1004256843708b612842518153023606dc27387210e1219e41298e36a673137499bc34109bd169e20e86bf0b9e169a99ac011002a117c228825520a113962c883e70782139499353258b4e174c2e88820a0a3145428890831daa39c49929050a64f023c1f380a4a0a346ec3bc80f1005e0dd48288f9500a21cac0468fbaa0a300448818269224e3eea22fc5150a22117c7a38f491bea3a1482882471dce440c13491271de54c3e2558e490e4a1c2222fc51106ea09546fb8df91b9617bc22f82491bc6440c13491271bc94bc60c3817503fd4ba626e81ab09cd44b626e84e721c306ac2694e498956192c2514ded8d7e4c3a272d2f10b510ede0178015002639241db825509c937563e783a08783023c2c883c089cb1454289853106ea37dc6fc8dcb0bde117c8dd87790f021dfc85a87e70e96208c31286bf1be637546f392e9095a0f742728ded036e023c1f380a89bab0a9418f932f1bc9117e28a8531055a0acc6f38de905460a94162831f1bc637942aa8593225a4cba1dbc5130a62144401780130022117c12a85ef01e20dd415b83b71bbe4c9c219843508b612b41d783dd1baa375c2a985910a1e376c41187590c4a433435f81b709c90ede9939335056e17bc0788375086610d422d84ad075e0f747258e530aa639ac5ae83b70a1e1d6487084dea66b0adc2f780f1265646ec3bc87810efe1f9c3ad8823086a433431291a3095a06dc35f84e51cc14cce2a9805307414cbe2c98eb0a65b0b14120445f88be09546f0445f88be0954739445f805e0054009825508bd431e1558e25218e1fa61248e0c88bf309407885150a2614c45ae83e71caa0f741ed9323095a0fd47268553265a116c22f845d1cce2dc425084a30cb2054c3f492e91c4a44fc15882a3061e38da863c2b105460b1471b47e98aa61fbc3f4875d0f9e1cc408e880b0af206e402b85d3218d4cb61ce92f308610f061f383c0a5db0b141514f278b462dca724c5150a2614c4288802f002a004c0088f271c924cb4841907b1daa39c499291bb25da4cba992c01505560ac49928fe920420b14998c2471f294cbe078802f002646ec3c0875b0242054c251845b086212b41ee906307ce2b5a996c0f10a6200bc2f7932d056e4c9c40384350f021dfc256875b1046433431281b70d7e139483a532d8a624cae2f780f1056e450440381530ef21dfc3f388230866188c22d93298cb2129a793cf471e9237d474285ef20a246ec3bf88230c464ca432c845b075e3c9c22e84a11e75414615682b320a23c0478982c5048e3b9a994c5ef23761de43bf87e7104610bc31284ad0d7e13747a05051855a0a8c7804e498902) (ReplayFast.packedGroup 6 0x19846924c9f8302459a634c17f238d307628685071c990e6e1cd872a97b7487406d4bd989ea4ca25dec4f509ee15542a98cb50192349a5cec5911a8d255627a84f7197e03246ab477781ca4602214c4f509ee33440648d6487130e24214453581ca106a214c03b1b7241446c385ef02b2255429a8d71011e0dcc37a84f50e0213cc6d9859117221a3c6cc84490cb62ee45de842b08ba1ddc214800e97231bd4380934d1451255627a84f70aaa154c66180c91ab50e2664c93551ae234ec1f98388885310a46ad44af89ea2db2214c04d09ea13dc1d5438987ca00f40ac85371cb2361c047837309ea13cc27b84af172a2e5c5c88389085210ac1dc87c10e56206c026839b12a912be1f2803d02b214dc72c8d87011e0dcc27a84471b3236cc2c88bdb095e1084212842717362f645ce85a9104e2eec142872b183201cc4e44bd98b222f641b984e909ee173c38d84f90832203440980d1106e428c9934bdb8b2214dc1e18bc3a16e1f041c24bbb89ea05fc2514b4f8312459a521c03d015228f63a687cb070928ee8e585d8945b152c1c99357145127b629c90ea92ab153c8908d5a901303e415245f78a8a4c8214dcc3324c621020acc29b0bee35042a5815926a2327a0acc29b0bee35042a5895502b2367c0ad83931839200e27986d907e213720acc5f71a820a6c4aa815309ea4b742528c1d0d0a056468d45f7853613cc2fb8bc3193e42146d647bf80b6155c1d045f792aa054c27a84a316da2dc42458d9e85370a6c2fb93451a8117de14d8c690bee35dc1f38dbe8bef0f84521448d87e20e5214dcdad05363504246895502a613d41f88b95094628b2246cdc512aa054c27a85f7193e115c24645f79b8a25540a984f520a23634224848d8946367a14dcdc513da0a6c01e8c68853737142a083890f8e208c14d85ef0bee123415b8622891b25546e2829b0bde15041c487c10fce17dc078843302a612323d7d1870cd517de64f895502a646cc6d6429b947a37142a083890f8e208c3e087970f9625545ed84f509d213cc6c6837d222e33f451d80558be21d742a0836f055e1efc07786250c46080c0ce85f705360a642598139100620243d087af0ee24a7402a8322947b37142a08389147a36345a78dac8edf1fcc3b74b4f9b8a1f1c41187cb0eba15045a786bf09ea13cc1be911719fa41442708c9f036e1efa5a7cdc509ea13cc1be911719fa17c44aa81530c3e19645d984a5261d28f66e2854107121f1c41187c10fce25540a985ef085e10d40788b4f147a187c246c659091a4cfa5a7c95502a61bd438082e10d222d3c245933e969f13cc5dd4a3d92aa13cc5dd8a378276083c2458711256125564aa8dac944b018c890495592aa35042798a2509c228dc5e181cd193d28de2798a2509c206dc4aa8d4118d200f451b8d771b7e0f8c27a88410f961d740e68c9f147a04746c680e9087d28964aa8d4118d200f451b8d771b7e14f41f185910d7e1b646e289ed21c621024f6c459089a289464f4955946e35dc6df895509e64d646c68dad13da108463483e707e2137426f8b99039a0cfc6af8b33090245d24f6cdad26b236345a78dc513da1bd4380934708a2112464f934d1b3d4d1e27983f1268e2e5a6afd3591b1a27b44aa81f903d6367c0c6845d269e357a9acc4f509e610fc8b1801526a7145484d4b4f969e152c4f693531b3e0e4c9aa9357977e1a148c853558a964d429a9c54b13da25540fc81eb090211746af934f031a4d46024909aa69f13d427b8de6a69b06043489190a61f13cc5dd86f50e02367c3478489177944ce28e82a299cb0e2490f93209477414464f4a3789ea13cc51b8d8d09ee28ec1ef8023087d28ee51b8d8d0a46458a51bcc69146e327c2798a3b07c227346d64a3b946e327c51d81cd1b5928ee51b8c9f1b7e14fc672859314761d1c3a6874b216a20b43c0932f0b5646ec18f9132947700ec51b8c9f1b7e13dc98080d1147635041f5841494770dd4279930f089a28ec6d6530f8b2614fc42a91450f961f1418f8783105246ec2d591338d7e0d0c1b08d1b05660aa46e28cfd176f03e4523c601054928de6df8a37147a291c6a04a4987de290a523c3eb148528f601c80f106ea113c899885494772edc6e24a379b5a06dc27984df07da36b251ac6bf09c127b64f68d9f145313d425149ed94522d3c4f68955146a28a430784810dea1c0451d869705c2108451b930f06c2281251ac4f3148e120c51a4a2989021bd4380934d0d1e327c51d8a25a0a236324f6ca3d12aa13d42799347145228942108d8d22c6110482885ff19fa327c6e282af13d9290e27984f707b20f5c0098513072928f66d68a3d193e0f846df83ed07e235dc6348d41007214f45e183890f8a20a496b40b9816e02e43954a3d92aa13cc8288d8d148629242108a3c948736b426d80869477255427a84f3094a367c5218a3a945b1bd43808a2ca69b37144aa86f50e02367c3478457147728ec2448a36945b367c3478a2ca69713d42798df2a69303e4098533fa2ce367a5d4c2dd054125566d68ba907e235044aa8bc3193e41446c6844d1b8a4ce62799085839a2ede36c84e0975313cc99c49cd839a137a4aac9cd09ea28cc6d689551a822ea492d91b7177d2ea61f88dac92ab25546bb83ed09ea4d145ca495589e613d45d98bb509ee2ea44aa83b50776)) (q (ReplayFast.packedGroup 6 0xf7c56d8cd71a56054c04a859906c2099c18a878d0cb21ff475d4adb80c20b1403e823b04f60c4a287d2dd1a691236287848d15b62e7412a8bfa973b3964227825518152b6e2878e5915b611542278d830f32094c6874adb8a1e39642468d31089634d43cc82531a111e6627a86851abd143e29c848d02ae0dc405b84f509e613dc56d8cb51a9a0adc2288d3106fa445c21f916319da03a4011851d0bda148c1ef8d2b04aa2fec8b282bb05321e645ce850e95b714e4246810902ae0dc405b84f509e613dc22c917719a20df488b843f22c634040748023003a14742f6852305560f7c6be8adb05320aec1204adb8f32143c2c88dc888470074211448d891a14548b1854b177a393456d4a2587e242ca246c39309ea13cc5128adb087e00542464adb821209546058451089630ac5168c12944b04245128adb145a2ef66dc84511b0d2b6e27a84f319fa10fa512ca251cb236e422b8d98944b361c2258d9892ab008c1ef450b86c2431a0abc50b02ad1dbe98d83aa8a1b0b1418a450b81ca4d3c65b80610a16147428d84f509e613dc2b6841b082a173c1f080811ac2004c00a802f008a011c1ef84451946349c6a88d55089e303218bc2b5062d142e28684670a16438a2a8c4510c4514365128cb700c207e4380828b0a1a0b6c120450d944a32dc8b29201230214e41558269196e3364626803f011a08a43bc90b50f2e098c2869328816f15b42a785550aa609546df8a25016e367a285ca25264902de2aa855304aa36fc05b854f196e0aac15884672642342a284c15b031a285a281c2c505460074996446789ea13dc94d40b78aa615542a790eb2562255405b8bbd212e32dc091815784aa36fa091c1891aed02de2a98555267e02dc22c844f261e10a205bd33f0082154c2aa92b112aa43ac5e885510a061424285854f09ea13a427b8bd508521a141c387c10f961f9c3ae9345019244849a7804d1b7e39b4655934b1aaa03c421a843322f6048c395819d0276119c0ab8adb016e1dba9a2d33f0082140c87585530aaa4ac44aa8bd508521a141c387c10f2e14242a78cb7265239b46778601054600741204e6d9cda2552994c2bb058a33bc077829897ab4cfc02085030a124ca25e8c4f509ee2f540648bd0a67f154c2aa92b112aa43ac28185090ada328c8288c9f00863554214844d265315c48d35325996e4c86030932ca61f39646aa52ff807e0482958cac90aa6155495892ff08514ac62a985550ada112422b92b11aa94bfe2a985550ada39646aa844b1b3d4ac68288ca2a53733bc0648caaa4c72efc5144d5589ea13dc65d80c91aa946062b68d9e95b713dc56d50eb8aaa154c871c2531a15425e27a84f7075136fe27a84f717fe03245f44d9f81463132685c4f509ee342c0648cae989b13d427b8c4c9b23092412a8be8993f1a1464f47458e8a1f5a6bbc0612535328e0518c30993332346f98c7898ef168c30f4b438426425a309c53325fd0e4618f91448147028c0ac8c770722328c5a1861320a236425a1c4f509ee15542a98d768c27184c12a8c228c2713cc27b85391686184c2c583df0046004c1298d9f1a392d0e046803b09e613dc3a3825504a609246118d1d199601140be918101a24c0405083e1036e0f64011812a8c270dd485a881b1d6217e42f7831f19fe2edc6e4439181460e4427b8c9907da2d0c1428414872331dc2c980a30076056429c84f309ee184c1ec83d70026006c011851b0a2643ac12a8253049236fc1c890e30b52173c20c838501a248763e5874d260143ae1f4839104aa094c12490e29b7f0234413882b216a1d2c1318c3304d206dc881812b17d205f4657461387c231dc051803b02b214e43098c330e9a1f2c12a825304920e141f590e28c27028c63b83e10b2600ec0ac853909ee0fac6df85a90b56173c30987810e964c9498046138b2600ec29c91bb04aa094c124856f21c60dbc1c287c1216a206c997869d0526184c0cd832105721e743d54dbf807614e441587c904aa094c124838521c534361b0828898ef028c63b8d0d19c20fb427984de9a1b07346704bbb82fa04aa3b4c0f9025519760db84de871308143b440a3a43a0e240518dbf1a1a0f9c2c8837302b2414412982490cba498a5dcd0b7078119760ac86f509ea1c0427b80e5177643ac347817d1a4a19746898d0f195e11240648bb9253b1174685526384aa14cc82884f509e613dc6058c2b17d217bc0648bff039a154c27086bf0e6d48761c49339014543ae02291690261438e5fd8d09234632d2686c1591a1a09546024d0d82b2428c1298d0ca14707340be8086946b06dc51a5085836e1382726c3f124b536fe6df8c231b8b09540ac4dbf808a363400e8dad839a04ca6cfc17d0261363602290d69aef35840648cca9aaf18fc40f4d1b82fa01f22d2c0e5082913f610a871f06ba43d427e40a3871232246ab8c83007a056429b83e5070a328c04785910f8a20a427980a3036e138435f92d68147328c641803d02b214dc1c287c510521f0c39887cb0e9a346c27a80a301a235dc2e785790b4a196435f84a11926196c1808ca49aef13dc20d4d5f831212a26abc3f11aae0f9c6514d5b89e61b6426e4d5789ee104c20a8b63050e35069128b2087130e2464c4d1b89ea13dc2aa855318ea03246424cfd802a426a32eccfd0cba196c6894cfd9b4e) (q (ReplayFast.packedGroup 6 0x45de3e091678f9a0d2a3d7cdbf21aa2152095c0f7025502ae3d78500814f1a1425540038156000c053515580c64552832c3ed264520d642588349daf412c83283e51dad44fe07e82a2a277018c1d6512581de055a3cdc03b227d0ad615a879a860f166c18350cb8a7a432a66cc21119b1448601e9138902f1c3440b429d80d20a7288bc71124e942a624490a8a0874b04821510d88a6367a5cec213173927662a289d88d330d4434c50fb8a7a4b5a24ac495253143ae0d19216a1c7084c89d434d869a43ea77dc5451df5431e02192fca15f081c8fc4fd989aa47ca42ac36f10a927fe27989fe998f2ad46634efb80860e12736c537107136fe04690ae9b3f15041c34d77896e0f726b5c0f70265358632b92789abf15642ad8708902f123c40b4d5b8c7e0b02267c1ab099d354603583aa9a3307b40f281ce887300740a584389a17166c1ef4cff8ac20eb2672c06703fd33765bb8491144533661ac910d10a5335e22c8f40995f32bc15682ab1e5132be77d82b71fb132ae6558fe9056e3c02655c2ad05563d2264fc25b0492091468c4c55a46e0a92626c4f7018607fa44bc20d02c5225644a88970a5d30de1038211041a25f2502cc37189a2af40878a04989b045c08889e8986f2754529811314c930762108f3297b3170c2974b9d81664a2c8df43fd816a16cc1fe4a3387da28b604c84bf07b927660218ce4909f1bcc37d86da8ba71c84347450995ee062a274c44b08ae11545ce8d4c8737120c42d925309f5099e1099230837f08240df40b9816a02e43a380a482af17c414c40b789d20e6c05b88031b3102de1cd8e59016e200c6c340b782ae0e6c27480b70ada117428482670212028c1f88c6084cf15b405b815709d20e6c22e850907e215b4651848d09d20e6c1bf84f504ce07e427a81eb031a30640ad8a328a13152c0fc84f503d607cc6ad90a11946073c2e985091962063460c815b13b1174e65181f909ea07ac658818d1832056c513450998c200e404f850919623062284c05302b60d2c3a28078873713a42b6839b0146316c2e9856d0736328c82880a30a1214dc0ab8c3d18aa47dc2fc80f308ba010c427475788ba1d5a2e9c56d0736328c27480a3156a2e7c16287010ada1bd434b8c5b0ba6198462145d389ea2dfc5c3848316e90e6e516839b091a142429b84e90ba62f5467a45d387362ad42e980610a121234274853700820e1c3e090b509e613dc9a586011b0603c48bd82b11a260b14996823b0546146c134802307be33744128d6a945b0e6c55a85d300c2142424684e902ae14dc02083870f8a20a43e187310f8e1fec3e5875d0f821f9c3e681090c1e02dc0fc81eb09ee0394042841b082a02040c785cf07c200542bc8a2d0cb22b6c5ec917b055604746788cff08ba10c460e8497256e16aa5ecc0f101de33c25eac0ef055645ea5e9c30b031d28b627a84f30bfe11121cdcab50ba613d42798153073617fc222801525e50e6e284848d09d2055c29b8041070e1f0c39887c10fce1f3485a80b7145a360c0788bd307360e741a58431086630742d9800700ae17e466e826304ca49ac1354bd382a602dc2bc8659061242c4689439b89d228b46c180f11b32173c2e98509091a13a40ab853700820e1c3e090b706e213dc0728c5b08320fb46b58da30782023c1cd4a2d891a13d45e845d3891a13d42e98a2d17a32db42458b70945b13a412a8c128ba7042427481eb03f206342468a168a1313a40fc81eb1a6a174c084848d145a14245fd4a2d945a2e7672c8d30945b174c24684e91a6a055c27a845d04cf099c56f45f38c0218ba2e9c56d01463122274c4e904a6174c0848a2d04a6342412a8685173a2fea2e9c56d0146328c64f8c4289d3094c5e88537156a15b42748685193e328c24680f115b6174c18e8153031245ec12a82ab17dd174e1b084e98ada310c051803902ae14dc24683870f8a20a43e5874d0f8242d45e880f117a60dc405b84e91a3a0fa466986130b2602348a29301186617cc2fa85a904c61cac0cd81bb0ba61744059805922252f4672c82531a1e1a1472c825518162e760c490b0956b15b461b8b9d197e12345ea8c4d196a14dc5e88cd1156a45ec1588caf0f32364255acbd119a212345ce8cbf03f21c040a98bd922ce1a1465782dd05e22ad25eccbd119a22e7465f815322ce1a1417e8cae97a312346268cb5008614dc1c387c710462f4465d8bd5173a32fc2f782b722f6188c0a98bd8989b04245ce8cbf145a2e7465f86f509ea1c042b68a2909421a440c48d9097a312345ce8cbf26b232d429b804326b232d427a84f306fa445c65584a11cb2458c32c8cd10bda0abc8d34b9d83f207ac2b6848117a232d461b8109091a2e742848be897a315b45e88c37814630da5e8c0430a6e055c27a848d070e1f1c4118bd11976303622e8b6c97a313d42798bd097ab13d427980f101de32ec6f98caa97a30df488b8e5919564bbc6684b9d808e123424086f50e0215b4916868f173a2dd25dec807224a20925ceccd10cb632fa56dc2c50a1d099e37a87010ada0adc15882ab04ce35346688d251a020b14091868f0a1f0d8418a426785560ac413392dd196a342467682c50d0a062418c426785560ac4246815709e613dc28792dd196a34246768061058a4cb49a5860105460a8411d851b1a620054011831f04d2) (ReplayFast.packedGroup 6 0x88c139541b802e007c0405419a4660b7a033c0670755505e108835ea4730cec144520d8b7248e4906826aa82b4aac06c50c3828a062a08dd0c3023519a61088668a82717fc21e53f5a7ea41229a1cb6916ea26fc5b98b250aee4d0a41ac8350bb550460318080a81f1c4c9149292a4f305446b090c9017249e22bdc57d0af61aaaa06c145063948363f28794816f02dc0ac41258e3a48341ad411f824a001408f540b8aba160a995c71b26554ffe07880ef1f9d4c562ac9314a7a71c6c3888b5aa74f116492551218a7a448214ec0fd05394e5e10593a6a5df1c549cb52138b72484a21cc64f0871443601b910ca463195c97740b98ad248c2045c08b01711cd6078873496ff4ffc9e98b8709062dfa9e0d3c126492c0658082f3060a2bca86dd0db20252c0658082eb165d33fe2028cfea813094c1228f8aa43b48741c2540784923dca7b6cf6d04924062a02c93727a74ffc24793d2a8071564a00c5490b054ffe5b88b7509122db23c2c7850f6d4ff64348f1b08aa111c79b53fb82ce1d8c1ac53f980c24f5a9fbc099098a06d29fad073089e3d229f9d04904923e029f8cedf04923c828d2d08104923e427bdcf7b04924102313c541008211648d2862694771c6c51d93209c0f381c12a82471f1d4fbe59593bd27d14fb62b1823ca39b1c6c8e685d8a7d7123c8ba4e0ba7d609441228e0aa7d738d41238f70a5ef398c1248e049c23449c7084e6fa5ee3e4c1238e6ea5ef09541248e0aa3db4bdc8f653e9a5ee0d629dcc2150412298297bd1d72771025604a92f6a7cf112c8374f3388ae112479953e588ae37aa703ce07049239a29f1c2471d254f8612882471ee537366e682491bb94f7e1238ee0a7bb3c1c78b844d1e1945ee078844f22f54f6e2fb921fa43e3bea807c44d21fd1dee01a80790ef608a2704d3d9201e094c1228e08a01f403c71953d984a209541238f6ea08f14e429f8545208d4f5e2b19102a01f09246ff4e3b9c761164227900e9c773fec2288ff09c2b17bc2f88e1e9bdf38546f58def089a37e270ace1508b2113c72f4e159c8a114471d4dfb9c2a09246fd46258bde18929eac4fd165906fe10481bea7a712145bd53d19c5e091c7b553cf895612840a3847ea79b28049e5c49116494f265bd84871439257e59083031425256612a82471ea9254e4af89590912254a9e3c44708a6397a9e2c04108b243fa9d0c60b27414f0e01f8deaa47f164c046923f01494e3e177886293b7276c9c753c18e364cea8eec71d23ba47ba9c9c18b0322051c250538fa7264e3a334c7190cd20d729dfc0ff087d4ef610a820d14394eee10a820d113147ce799844d1e3d12568f9849514394ee638e85d8a76f43d48f353b58e3a17549d9d1d723d9276e9c9820d040e276a87bc6a1033a12ca191d28721ee0c8a9d8c61d24e54ebe0f681f501362bda9d6c59b08020f5a6adcd5b03ae0c82428c21310a1476630a848f24e5214604f91d88cd3214433453aba1e64a52363c5a30d8d2aa605a80b315514ea69bc8442a053214481453a7841a080c4c653a5842a14029d1c82f0d8502ae38b863d091202aa9d0c105088547de9c0847e892b054c8f9849509262dc2382c7070e0a1bfc16f81ff23ee1c1c38280fd26354e7e80f8ea907d23fda9cec71d06b904b607d812ca7370f94791516b8b4645aa9ccc60105454e5e38b871916b14e561568f02a42f1c6490b5393842a082410789d4a723358456153898ac20ea282dc51127112b0e82d8ac2a6cb4db49b2538f9416080c533538d8e321c745c5538b89122c9a9c4c5130b994e1e0088013019d4e160088132a7070404192829ea703019c1d6537f851a49ba3f6c48f0fd9125624a8b86a22f1a8c88b4fe785563f9a9bec22d05854dee2ac8582a6f3147429185cc8ddb13c487586a90dd9053616d82d9029a440a897c19b225d4a6e8c3866882c7080c2808811101e1d7c883929b02c54dde42b86c48ddb200437647ada552066c3d653758ab215fa5ecc5c717b146c608884fb236205829b9c61b022e027c74450dda02a43747f9537189c20fca9b7c47b08ee053c1d6536d86fa0de423b536ba1920c4a9b4c145061e455a9b3c6a9034612ca9b2d09308f919b62ff86328cd319b436f8668a6c706ac0e747ed8e2e186c3f641bf837e13ea994c47d265211da9b0d15b09a54d7e5c78b770c362b523b6c6c50eda06f29aec61d15a5497692e86c6a6b71e8416047ed8fda13e2399c73301514d5e38b8500a69b008c00e80cea68f054416f4a7d827e119252ed34714fa29729a3c10f02222b9253ec11314f94d161568e76a32f465c1d141bfa21206fa99fcb8b09262dca994c14b0885132e26884cb035e456a992c71b0a014c8638d84f8a63704040ff5007a00e3aac75083e31d454c3e7378e5107ce3772284c5190a2e142297ec1b3035a110a977c15105b904d609a82c29da7418476983e5208d4b5e76d82ad1dd54b0608091f6908f081c42352b1a0f23b241f4903aa34f20043da458d8d1a469a0e8c68d0b0d05a62c68df9055638920b2c16903a205928ccc11723314a6e0eb81bca5330adc22c89d88ecf1c443b3529780d2090293cd0f305bd49d626a86daa4d706cc196523180da440a8c0c0692301485e1ae88510cd547e60358471075d47de19282a4a3e7125494b51a78d0a15328c0c2cb0481))))) (q (q (q (ReplayFast.packedGroup 6 0x54859479b856e1e6a70fc54b0c69365670f8d9507ce388c6ca83e1198a0e341f090b3076e09547ee4e2387c209547118da1198a3f6a711ccc51fc5387e1f08515071938763e693329b2b0f841f38d949b4b17fc6d0c4b7088536561c6925b2166144c7118e1d00260edc6bb8e1e99e733cc6bf8fe921423f526bfc5470a923f5a679cf010a8e3c1266dc64d2875323e242866a98af47a406b4c0fa7564362402c5130a4618d2118cd9504b608c404983f124b6091c60747e387e246da118c2311b4108d60748442815306dc054423186a20d4c1188da5046a329c679423599b6164c29e836f04b6315c1f4803d011a1f8c0db8c330e8e1d2c85a8781265e36fc11a82288fc7336c62b808d007a0fa42c9853d06de096c3f190b5265e36fc11a8291a60646ea11ac2930522206c11a872a8fc70d441a78827183208ce35f83428463336c02187e3089a35fc6608cf3055a17c429e836f04b6164c1148779216a1e5c40d823302ae002c11882628467096c1198dbf18ad1f8e3f183e918ad1f8e1a8835313b20adc1568c8f24f633ca1fdd237054d074e1da86a9034643ac25a880503a61f8c1fd4ca98bde03c4654515784da440a804c0f7026204cc0b791ac81bb0114a2d40d781ae074c06e4e3b8e2a1edc3dc884b106e50bc3354db983d207dc0c64db3816a47241fe44b58746494c25a4d998dca0c82125c24b049e19aa363c70f0d8d361e288851d0c6935c618291bc9ab708b405985b510a6352690d80da9a870c3432686969a7716d469bc71b26764a8a696c4b90879224e71d93dc9123224c448802c9a0b03cc8ab4ceb8dfe4fe416e4cd5a89e3f5c1558f2498ff151429c8ff698db111c2298ec6947b28f40014c459fe640242278f0e94ff148428c858091a3146c289857e85cf358405c9230852b0d4c0a4931b04bb193416d409384ba024c66a8c451a864cbc85a877923760aac15682a918fe35246368d0484bb024c1a8834f188a00ec12e82ab055a31fc6a4829506861b6469b4295839a34da12ec25d04b633546228d43224e08b46228d4323761de466a91272626096c1a988d1045e1caa12ec35506a6096c049800d052a0a5c53f8cd5188a350c12e853f23761de4118881a81270d441a9834f19d64c2465e809324f60a84696803b18fe17b48a08451056e054c17388449a2f0ffc8aa4ce18d02477a630c0f7008a35ac09881c302d526261068211131130662c985aa8f3f48f4619448d811a1caa20cc4f509ee51e2091cc610076048c2f484f7083214d460c441998c21e7c6dc84191ae200ec091848d1a760fac2a484f309ee0f640098394891b338404685430076123466183e91b65330e9328838891b13dc01d848d024510663cf8db90a86318401d84f70766023c09182471986157c68b8d3b07ca20e43e5874d014a03442f483f30831345e2a4909e891b03442464cf988ba2ac23cfc79f18c12ad609983390c691e7e01d8123048e09446618d170abe17a4880448d8bd2106a091c15904a609541248d17183202dc55a8db90f3e33e424682b7108a196c9258d99024634ea67cc0a318c11e7e2f885ef19f24d2c6c3443588a217bc21a42e985d20a34351870d0c2e4ddc3cf87a71ab549ce1049272a1eb4a8c87a939c8ecb16243b2885a9003192c23b47f190021fc2a45c5e90d2d373e6e782ad1bc151e62ae83a8836306c4a3c5489828e521e10b818ca90b29cc50e810f159d520e1a190e5255e0f1c273486190c21ef41af54819b1e113c6a2547f8aba4b52933d2670bb951f62a5838ca8f742fc2c24f2796ee3c9c5ae4d9d86220a2264ecd9d08ae3272a3cc1af005951dea3b8453089234e425b8d2ea8ef34cc2268d81096e365aa3ac5bf26f551ce0f784d2a8e31abc26950e583664392359c6b30d6e14baa30c54128c151be2ad864f0a5d304613b80b897c7304422b8be2a8db325c22b8d96a8d700f45e183bea8d31c94325868ea8cf011ca08546589da13ac26b8b82a8c7429c30e91ba877f13c427683bea8c311341c391c128bf13b427785ef085d210627684ef089a17bc42091c1085d517627884ed0b220ef296dc4f109de4b6a1dfc08f077d516e07d802ca8b3014c1cf51578bf20a6203dc07b22ad0f0e2c883c2a8af16cc9955455893e509a906c0bb2419514e314862b17b151461a9864d0e114d76036935c97832f04121544f856e0ab477c544d855a3a6a9afc9eb00ee266a9aec5690759194e329847c96eb04cc0c6497ba46e0a824b1d35f26ba2b2430b8b74908b150c422496192c2258c4bd861b11dd25869ae89610c2e238a9aec61526b9512e30386030e11512632787090c0e11faa23c55f048117ee2fe85fb0e1151163419134a8871524666502984221c64814835ca38b1c4430e86a322b3456427c4d1381764712688cd131a2207faa20c5b9045a214aa1fd1070f6a0d62a1ec6490c8e14ba3b1c3030ec550de1089436a8770c3c9025439842201dca1bd2ab01b51d8e03b905f0ec646f2a1ac76327394a8e38d92a2a8670f4c20554318e421b6a331c71525462044409884b106e198ca17c6eb0bb550b629f923ea8573f041569016a85311d403583aea84f192c23e429b87d20a6a9b7c5110a2a4dbc9948443003a0eb2a12c61b0c2a2b52a11c5650e1150868a581cea83f04a40938355018a07fc0d39226a83b) (ReplayFast.packedGroup 6 0x38841568e6727fa3982215d41f1c5e151402188db0a5200ac28b80190856388415682ab1cce4c1c6f8442b86f20df494a892b06f6393c72b8e470a5200ac1b682c5054a381418f805b125a10ac21083870f821f3439583bb0f7d507e1be8e5711b614a401583790552388415182a5252a0c7c495892d0842249a9fec6d90c6924f615690fe918316d42d988c120d624f29dbc6f90dde1a4a9d2d3b727494f8e1bb837d1e3640fc834cf3f089e41a29b1c4d526c54f761bd837d28e14eae24093fca6ef084c06c528b881a1372933c21325160e8a929c2090e22120c8e992530a0123be10188ef12c2499c471536d8946392423f50e5859a0902496c37b06fa2424872892ca67709549f1490192024a544b44979a67613e24bbd36d12ee1c6c4bc536d8e2a1c5c4b948b384ea2442452c8a5252a22ca9b1c37b06fa117a2dbd2870ece16da9abc14708f14d1e325936ca647045c30e876ca0d7172c1bc837b019a102a7a0d06b089e3d0298dc37906f616fc2055319a0ce40e42269076a4e306ac93850b9819a42e2989c8ff252a255a3d4c7a921d94c2652390f3020204ba981c64d05b240c40a652ff8c0e10f292cc30f24b14bce2d191cca5ab085c9b152a1802a004c0e281b4a4ff3e6c8799172a4cb1c24261865ca47b3c4c7fb844f201936ee104919698cb36ec1f48c64a3d342cc26f8858a3bf1c842518696a39702641ef51c98aca192c96a4fe387d63f8a8d6c5ff0c6927d679f82ad1dfd277652e89dd022e27d28d5c7210d2d437e2ff8442a1171bfc3798696a0cb18a4315852e9a871c9c6a14f3d842e507c0c743198c96195c18c4ec19d823cf42298f4a9d83115422c907c98db31b4760844d1d993f560ce86a109693f4e42a803d24c93f3e32682de88f7192c23d4fcd9e42115c824415582aa03ac97f473588961cd2282c03d011a02943a3874d216a1f2c131850507093f2e87990d89cab39548594f9b828e192c24f847a9e63157c6bf4e1b8e5a3bea6eac5d328a618ac8914da1a39643f26cac21326ad35fe0a29296984b46ac08f4bc58cae4d1a405c4b727411f5698c932e8e5f0874861462f851a49fc950926e8aab03fc25b93bf1b4211b429187d4814312fc0da408387d23654041862f0aaa039c86980a08aab36541f480830aaa18be12a8e1a8aab36541f483e71f9a028404c809319da004c07291d4846b0ffc6a840a181060fa46ca80a11eb608d41278e1a886b0ffc20ac415085b0a14209423587c2039420a83e91b2a03941f38fcd1fa6020c0508f5b1f3602342aa83e107ea0ffc7e5805b046a10b421a880a8b4f19c4250443587d236547e980831f36164c29983e10fa220a42d392e8846b0dc425b8d770a4645bc77c8039086a1f5c11a800e886b0e9422d843c885b36541f480a11eb60f9c7e683ff1f96016c20183f501ca020c7cd808d010a0dc40498ced02d63be401c93ff0e5e1f3c40540a19b2a0fa41f38fcd085e3f2c11583e11fa62f74041809319da10d428d916114660f6c2f58403083a039c07281ff2116386c216878d014208ec12b82cb1f7910d60418d9507d20f9c7e6842f1f96154c1b8822b0a66024c6768fd3086a1e3485a8779085a386c030920101ca0214134826d01023e6c02291bb178a094c66a85ed1f7a1b640c1916522e6051431785130fab28cc0ff442d8faa154c1b8853307d236547e983e71f9a0f84018805326662ac41fa920d07b23e6c25b808d178a3f3c2168738886b0fa46ca80a12402386c12a8082814336541f48c2481070fa46ca8fd307ce3f341f08fd501063be40508f5b0abe17a42c185131afe201c3bc90b50fce37541ee8d77095a4ffc21a8fce9bab0fa46ca801b220630967cd82691b7d2f762ce84bd07b910be1ff935c814336541f48f9b07d236547ea85e907c20fa46ca8fd301063be401c842f1f9630941fa808d07ce3f34050805b0aae0dc46ea872e81434ffc25b80a108391976a25844281430fd402d85570072034432e80a117ba1d1a612cd9507d20f849708fd4885f36541f48fd507ce3f341ff89cc81070fa46ca8fd5010610ba41fc09708060f62217cd9507d23d6c0498ced1fa60f9c7e683e1085e12b425b84bd1f9e20fc63b90bf1fae17bc85e8fd108924b841fa83ff1f96155c02d845d184a0e924e6c3e125c120fe2ef84010825163628e85150afd10be1f48d951fa60f844e6408387d236547ea809319da3f4c1f38fcd07c2088c2af80831f9e12dc54293ad0a2a512c30185e50afe437c26e408387ce0fa46ca8fcd1fa633b40498fd5010620fc2c6842e99e712fc0e184de8b1b36541f483e71f9a3f4c67680930106386c2af8c77213e0fa46ca8d7f08923f442c682511f7931de2f48586907f0fa46ca8fd50abe088c08483e71f9a0dec0498ced07c217b42f78cf31fae14bc2cd859d28f510be20f855f213e36541f48e1b006235fc21785e90b0e074432c8fbd05662112041c55f010620fc2898a32907f0184022920125e60204060816a8107011403091a32386020c7988584885f0fa46ca8fcf0bde14ec7e88fd307ce3f341f0851320ca3f2c22e8053085e20fc12382511eb63ef485d85e908f2161c5be865918ed43ae2af909e885f1f343f3839f085e0fd425683d69fc74c8c1ff83950022004c97a83ac9fbb0ffc1d64e238bd210726cac3e11b2a)) (q (ReplayFast.packedGroup 6 0xdec0e9ced71d7e40bc1f38eb4804f009c29289390b0a22d445885d9116622744888283050222dc946886a804f24cc01392710b0a24e4177834903a623fc17488e2869324e431d858485df49c42c2893906f20df449f89432152250494a8348804f0dec1be81a305de137487089390b0a24fc4a285d9122200ac2128027028a0c2c86740278b0a24e449f8615128a00ac01080270032445c448442585de24e42c2834991f20ba446e42ef9272161438686a30692124c26b81d30cce10944ad88ff09d60bba333c9390b0a24cc31dc6a30c2a1c3424991588bb31a8c10a91d885df18ec4a486670f7620842dc82ef1189074e49c85850e1a1a8c1a4849306f20df494a89650bb210944ad863b1292199c41085b903a62312333c81509f118ee249906b081e1034462887912ba4a8c2da912a8bb30de41be929512ca24e42c2870d0d4614a428b81a30c5a0d241bd86150bb225a4480896d10b610843d89057209e20841fb88cb129e10344b945d986f20df494a85d90b0a1a8c49c91d9042608549d1887c8bb325942c28939215218f430a870d0d4647643628213042a215c43f88b3257a103c46485b912990bbe45982ef237914960d1893b124e24e430a81a30bb21c3435186c510be1dac42e884b0336124c31d928911361494333463b91de221a2ecc5290a2e068c31686a312721c3430a86c510ae1e9c95481b7063e18ec1a1835711661aa41bb837d11260a2c7bc91891dc20bfc2ec46a986ae22cc24993e306ee0df40c48def1ef24f7a31dc1b70056006409945859276068e49c84930b0a068c14282811222081c1829175120225cc2bb92168347068c1be89ff115916160d1837d13fe24e42c288b51162229445082ff0fd916160d193631272124c2c2863b128a1c5c1049185101e441c89788dc8c7724e431d8719156a25da31dc1a327ba065c31d8911040e1aa408491971f6a220a354c58503464f740cb89390a52145c31986a911ce214443846a985f6218c9b988828c7716140d1801906fa27fc9ee8197127214a401585170c6604cc31d8883233221c231dc3571166027c9b988e711722e7414188e88bb322e411688d28b0b068c9ee819726c624e44ad893f10f21c5c4284573841a4e72212c93906f20df421241a39266068c44a8ab483a745d445941a39272124c1bc837d12ee068c4ae897312de42a44b59295120a13e4408880d0f42442c0e988b3206e23320e9c4930ae5068e0e98977034625b42c284932749161619e89108347068c499436d884229f20d1c9771272124c0d18877081e0db42d985b51292230c85488b311f615ce17784fc884b18f431f931286db25dc49c8577092625e20d1c1a30d5213b41a489390926084c951880d06da18f41cd842486db124c951880d09da24e41bc837d06da255c94a88ff0c7e109640f85b30b6a3f444a4436d89264a8c40687ff042613b41f086bf096a12cc212858506da18fc40f85b30b6a252c83588c686db124c9518813106e20341b687f9103e176499e863b0b2215cc39b458589264a8c40c880d04260de41be85850ff2207c31c847f026e1dc405980b50dd91fe62d985b50ddb23ec83588ba8b0b124c951880d042618fc40f85b5117e22cc17790f483a710742c287f90dda09dc0e985b30b7223320e9c9770926074c4b6828126f91bb62788977069224e4249837906fa24fc4a289471182250c85486a912824c8494a880d1aae23e20e9c1d3069224e448086ec8ff325dc1a48939092625244a78951129a13ac85486a911f613e431f8815104216d4461938f11651616249837906fa1fe437f93cf0b09225624991748ff30de41bd87f891133bb41568ef48a4b14a428b85250a3e0de41be863d0c7e225494a88889137505c44d82ff110d505e17e830915a5503e1099146a06f24d481b88f692030de41be863d0c7e24024b2c4ef09da259247dc37906fa23ec94a894aa7470a0448848bb86f20df445d9295118d22961bc837d0c7a18fc452537da2ea244275cd3a3101d124e2498eb912654d6e172937c9d733ae449547aba6b61eaa9abc2f710c54d1e0f6818ea5cb48bc94347f98186102a1c1c49d0ff20e0a949c713286d493e38e85da919716cc2da894f20d6232a75cc483124d124e4938481268e124c2408eb9111d45b6944924f252540fe38986c29fa341ac4624fb5a5ca505a249c49312713d7e35087130d893c76350940e9d9708143d64eb986f20df49ab4eaf83e61c2216cc64d05b1395e072916c886f13bc27684369c8f00ec0479234956b0a0c488452d9d9614b481383e71d5d14b61f1852c8b0b0394215452d87d23ae2282c59107c616a2215c377085638f4282837704aa161481d450586ee236c294802b11ee0a8c7e882ad05560a3481f8ab51e3910ae21588db0a5a395c72382a9055a0954123858506ee404c7c583611ef2244476492b11f6a09a4282837906fa4a544958077111e0c3c81489389caf10ac296825504a2091c2c29013058a3e2a2c2c5170a3e160c2c28ce304f221dc7bc807719b6223a723c5170a3e09541238fdf1ebe160c13c8f788a5b14a401582a31c8e091c2968f5e9c8f14a401582a311b6145c1558e4713ea4ff479c4e4791b60ab401580191c8e36b483b4e4791ee236c1468ab5921214a4015851700322ad2215c8db0a5200ac28b842b0546) (q (ReplayFast.packedGroup 6 0x8b445188cf0052005c09988fd022e23161248f1291871acc43980b306760d044799293120d23062f488bf8a3222fa3f8c07d0d6608b414088f3119e0bdc1118021050223cc14289030e3a0d6c3dc88370d6616d43f8407d844a088c16c807d0d570a1453f802080fb08941119189002e007c03e8e090a320b6435548bf8a42160a45ec223117725646fd48b9841a4fea45bc361062522d612d8cc703fd22ce7a782491f4d22c674682491d5122b60f88eae914b08941118fce91070824441487f892221fa450c209225d22762da924e91370f94a354897842a43d244ac547262922463038d2c8e5f0c2c397407b828601ea447c2151311221e38f93d2818b006413486b301890156276805491071c4492e487f840646c22eec2030bb921f622b93e690f3081c2c44877911a122c49448718a5600a48ad8167124921ae175886290d34eec48c820f1115217628c852119c5216e01e8c32908b066c9914821810239ba359c8bd04ee1aca40fd40921b51aae29086aa8ff315dc2ed47f5828e51523f8c56d0bb51ace359827911791ace45e86b308351fb648c888b0916245a3f5c0b5286d1e967b88249203d1e8e106830300551dc619683428ec3020411186eda6763732370ce8d048e3742365c1f504e51b2618194388d6703342e5941c8bab1fc442d4165821e01dc0b245958b2a16842ea46ab8bd21602160cd99058109fe0d9827e8d53146429586348ccf1c64a1b463b8d961b7436445d98222044c52b45858ce219f4384456b889e402a08dc2b7100e00fc08d45298dfe1bcc34745258c9215aa0fdcb6f162a2db43178afa82cf3c6c43493ab20d104fe00c8167027e147429584f703f61c942df85fb289648dc323860d0a2a1aac06580c7244e1194359928a88cb079c0f781ce827f059c06680cb0186031c1db840d080604fa212cb2715e62ca43178b0c827f0064187823b06220b84056852508ca489c09f8071031214a459589c115fa2a74a1b822d0dc21092294c863164a2c8459384830a5911964978863121904fe188830f05c207d40f3818d09021a1409f84fd157226bc5938a9115e6084c9ad87a509f504fe5678b7115fa2dec54e813f045a19149ad8ee10f46107c3fa84648a4b10ac66291b7216651f400a82a30926147e5678863157110ae023808088231c4c914835a876f07d41db416783ea059c1dbc40728a90a1e38f943682cf16fc39280cb018607ec0fa81e709ee0a1c20684030bd2059c2158411066e138c28f818d0cf21c2497f84e323d221641c683b720da3b0c1f390528a3f0204023885888230cdc0be872509c6147c37c84108a3f0604392868f21422162215c167081a0a1c06580c303f6079c0f784f70a3e0c44170925f0102005419b84e3087e29b42158ad917322e845cd8117183910ae431842a8a3f059c2f4840d050e033418780cb0476381c28bc33709c5104618781fb03ea079c0f787090c8e19e40c686310659059e20682870b7e1c9418881fb09ee059c384867309be1b6c1a14167861e16fc2f48407081a0a1c06680cb04761be42b5816708220624266c4df1c0d124e0b482551955104600c80c303f607d40f384f708223752215cb37167e298c59992531669104600b802928362dd21bece151c4a17e472f4379855a2112186c453089240ca143c403050e0c3418883778d760d0a186c403050e07bc26882fb881a139a178c209040e08144db42878b7e1c9406180cb03f607d40f381ef09ee1abc2698709289619e4325915b22ba0054040818c84ff089435d832c82cf0c441a140bb89a6133435784e680571c749a04027841a50d444b40199266006438d8493004e225443b88b32546084c91788be804f22549d14019926a00640b3802711ee21dc208827f124622fc05d85b9045a09ac88587b30fd624ca013c911050e21da010c0e51c1100660b388f7003200840688081061a059c28f824105e224d40138dff045a09e445f40278926006401080d1010210ac28f8241004e14a4015868505f622cc45f822d0546236c70682ad1bf90bee06882fb12650c36186802102ce147c120892706ee0de449a4377892601c4215802706ee0df4342818127bd0de603884f8861b0c341428934861b17644474167804e145c186837906fa4a542928935050a244410682f1092616143db875f0bb2059c09d892a8b0b244410685848a4b1494447462d8ea61ee41ac458585e20d6228bc9350a2e149414280270c5a0dec7bc906b06f20df494a888f125604ec2c2462d826e07d498d888f0b0b08342c285d980ee21da2c2c2f10926059c3b08753124643e443b4517922222cc29285170a3e3de472b82830b063822292c02719b61494178849309fa24ca292c8b31ef10db6322836c85f721dc10884930e3e1404292881312461d4c83584ff117d0bc61788027111e16144598f7919b60bea2c2c2f711b50bee47b82e511b50bc617d82e10a5200ac15282f10606009c326851f11660532178c2fd05e2234a292c0b517b513e62f48e08884b13fc90d885285f70c0c17d437b8c9a0b721a4c7110a010bee197891085d3186c17d9028804f0ba4013833712110ba6493893905d224cc49d8027125a124c49c8349101e20bc38b86a10d890d2638b84f885df014c03c42e98c2a24ea0d1d2950941009e0d185290a2e18b4013896106ee) (ReplayFast.packedGroup 6 0x240e65f824718250c6e3468181063524060be808491ff13cc27a88db1be6237464648ef89ea23ba47ec48b170123ee124815891f309cc14448f782b223dc05b415d82b605745fa48f7845636423d4c7a906b1210e2a08843070123d62f685ef0be2458c67848f38d262b0a478c681232123be34684a491d733c422e8cee91d331c41568c3c91cf09e455048e59b260ab467848e398fa328c3468c9291c3445451384911729237e09d92b291bb0adc6c948db91b232941568c7891b30adc1558d0091af17bc2f88d31269633b246ac48f2309234e15282de871f42cc1c68011071d233e1298251261d19163228a7c919b0adc9ca414b81723582090c121029611e2465d40d05bd232675682ad1d31231e15b8ef691871abc93a48c18e8e30ca45ec64b0d251dd61b8877491733ce48448f1e90ef02cc43b48af84261c6c3f0880d074522a660c90a525a1229e08c818c914b135c0d5888a913f151c31a489995962b3c2418ac880d701ac672488d8a32073a445c219039d2216065802c9103084c8ec48458d462112423c19d2336469c423487b833a082425a487784264532327c5470bfe1a0c319412188ee358432782a28003000400481208eeb1dd41d0406f8a42157c2ae806f005921d6194834290e7303c9ae923090db1bfc379869090d30124171485d8abe160a2eac56128450db62ea836c8033006479e48358032419206ec01901b920ae00c946e836300640d848218032491a2bdc0190af51fb600c943c8ec30064a29463980324eba303c01917b1171600c92ac8a5f006491345278032171228cc01924c1111600c89f8876f00648c542c38032448a160c01920050afe00c90908233006457b40ab8032424a016c019005901f600c852e80531edc3d987a10f4e0b0200fc6070972111200bc07d01560d8400f82bb05860c5408c86a90a5600a428c8223002e1b649838ee48233046415f86a9066e235408b890a857f1aa419b8341114d04661118683198e19fc33982e104b61acc11282bf076e1aa435f83410d9e227c4578709051a04642d68e8b1eca020c7a68cd928590ede41088a8857f0c7c12d81b706861b3c38485ad057e235c08b8914857f1acc10383590f6e1ecc3d0910b04d6077415f828d11b10b0e00f82bb01560d8418a801f057602ac1b082e100fa14641118017076e149c0848639116e235c470889f040e0d643db87a10586239424f909b1dc63e32293c3b701560d84170807d0a4e00a411180170266235c44f8ee91cea3b6410391bb06b21de43dd90b50ed6468499745278052005c0998526876f007c055807d06820edc31c8760876f0aec45b821706c20b8412d86b30a5600a446b88eb0e260d6c3db87b30f42442c1618d1311ca237c7cd844303560edc856476180fa149c0e6822504461d8403e82231f21007e00f80ab0fda0c3c47a43798be20de23f6c07d11b21fb427f852b0a3218d411182250db23d841558ee4904314ac28c93048fdb01f401480170c7204c42934761855a3d8231cc22504460adc1558f668a4f089411192d689ff00a400b8130803f24dc0558361062a13fc00f80ab06c21acc13492ce803f007c11180170c722084293941b11791aae1558ed88c73007c00b87608a4f1aac01d853f01560d8435982690512173c28c80172836149c1f090e910561f2484d807d04460e1431c452780fa146401285270446005c1ed839512421e461f383e91ee91aae05583610d6609a4144807d0a32088c00b840d28360e5449083e90c733df412a8e0089ff088c1128bc500fa007c2938521050a29fc27f814504360b7c37f80e501c222d431c83af081628cc7034639850a02ac1b082e125de230c055836100fa1acc48d89131a261e448e744ffa16202ae11184ff0d5602aa27fc22504460b6447a807d044a146411180170c721fb47ac8f4f1d1a3dc401d88350e8e1d2c85a878109fd20d698083e107d20e547b447ed8c720b94436822310ba008231cc0d10157007c00b8081015513fe997828d237502ae11188c11c1101f6111822510e62f1403e836105c21acc27f8917123202ac142891b0e3618e444588690fda04ec9118501049e368231cc07d06c213fc48c80ab050a246c38d86b30b6a088c1128873178a245c170814519b60b7c48e8639091215dc41a866a815701f41b084ff1232088c1128873178a245c17086b310ea02cc109887719b6247438b848901561404127914690ef246443a82130d6602cc48b82e111161fb491044ff80fa0d843598877044608944398bc505c213fc66d888d10f602cc143866712e921ee440888510f612248ba488d90e6088c112807d06c221dc27f814505be18e466d8bc505c2093c44692251101223610883590f6e212c912897512ce1c6490b8c8f12a513fe1118225178a0b8443483590f761d5444686b3113201dc27f4899910221ec245917490ef21cc03e836105c21acc14288c7063a21a44528359026e1ee441b887722ea22644b888b9049e227243bc223044a21cc5e288c710ee24ba463c285044608944398bc500fa0b8466d88c3a80a45d44b88975266a228e2bb8e3a90e71acc11688f48fe31874362407d8d6608b403e88cf0fe221cc46182f711e60cec141832f067a228c48188f1120e0814387819b0d464c8c47e48c380fa1acc11687f1044623049ec88c30d66)))) (q (q (ReplayFast.packedGroup 6 0x196413d429182ba0b84931427b939a210a0f9c25102bb07cc0ae827b23221a346e2427b83e60574007812317c200ec1488bfb04f605645248539180a308c8dd87790f021df485b874b10520fc427242918c3e2f8400782910bea1f2c3c185f68c3f2f840f9815d17ca028c0c088ee8beb2154611429188b2113c6158e59181507ce2838c13006a003c27b825502b207cc69a85450bd2104c62d83e10522368a1cac0430729142e27a84f31931119e00784f515c62b7c24584668a0f003c27a889888334f242418491143107f6593848b140107ce09184f707e24b820aec1eb03f2142c084818b17ea07f427a81f314523444283815d1cb2371450c8d0f08324a72285cbf503fa07e427a81eb03e631f42858d11094231f48288d0f006a003c32c8dc50d0232b46928d090bde403a285c12303f21bd427a81eb0e0212040c98ac326721a4a157c541055d141e0fe81f90dea13d40f581f30e021a4c48c44af9856302c2268bfa88cf003c27a89ef13e6120c4f844338bde184a214d1fd04f2460a1ecc51d0c650e560078bfb21fe30aa064c36f06e2349a007c0c90246003c1ca83bb839a49a21d8c3f11ca90e5600780c909ea09ec0ac84a303120954214427b89ea1a34250403389ea13dc84b85110edd003e019800f04f610644918925190909ee1d883d911b900ce1d888d8801f0ec44918123001e46cc47f400f895e23741d8800f04f60f6422e8923024613d42798905072a073446d83bb006610a4029839f07e22d7c1da8b788853248c61582b717c90f6649186f509ea1c043478ac2872b0ec409191b3001e237448283b104f6117449188db072a0eea019c0c9024613cc27b8033056e31d464483d90d8100ce491812309e613dc0198d7d07b3006c1f783d88777248c6a682b719050e5609183f10a92032427a8a1914e20e5408780110d8231d213dc45d09ea111c5b640339246032413d8d011856334467c86c102b1003e1d8812323661f4c3fd90ab0fae1d7446e845d06e20ec4257892309ea13dc46d8429194a30ac078844b02b600cc08e8053001e10cc2188a41145e3aec1dd85f50e2e21ea214c0c9056e2f94123850b18e90ec609181f903d612bc0c681cd021223742148923019213cc27084df0d7e0f8428388eb08ce03e409980110cb60ec4229861e876335941d88c708c3f187c2f78c0b048e355232dcc491a4e0ec61d880a28c3f150c77d87c71046187c32d815907621b045ff8247196d119e257892304f6242c123846691d7048c0e6810904f6012409980f9187a33bc20c80a28a0f13cc09181f903d612bc0c681cd09be237421483f1124623d409181f903d606340e681090a0e23aa47ac6f509ea1c043478b7e91d70e5c279812309c21afc491827b09ea3404678890b19da23ac47a84490a8644345d98bb514f61f1c0ce88231b761c5c30f450789e6048c0fc81eb031a073426f83e109c21afc06480f90266004436089230a0e308c1238cca8a0f431c47d8cd117d232ec65a8053221a117486587c10a0e459a47dc8fb048e2fea47dcefb0f82091c3e6890691bb12bc064827b024633d447d8c93039a03e40998c5b0022028c360890291b346cc09144af819209ec09184af11b233d464980f9039a01145dd48d991b212bc49180c909ee237446d88ff194a328c2249155121a321463a805b0aae249c641804322ee4a7a493cca302460fc465c48dd8192428c09148d98192048c85184af1926248c27b88ff194611748aa8c84895f10a449184f711ba23ec46c9155095e1174492c2b71ac912be491842911ba112c25748fb92460adc6d348d98dea248c380868f11b2032447d8adb198d248e4748123288a0322489c8030245243603086c08853107c72c905111fd099e0248132819303242148d25056e31f4380827b19d207e448682dd04ce49ea486c0c919a6048c2148d25056e31f40e6827b19d203e42a1890d09e613d46f98d0f0abe244c1348c431a3a00ec6df878d0f9232b4684844d070d099e18f80c919a609ec67484291a4a0adc63e890d09e613d46f98d0f195a342468e82671885244e9c29102921b03242148d25056e028c6214429885223a60ac8249016d10a6064827b19d2151c30093fd024509ee155828b0192048c13d8c7d1946511446d427b885209ea472c01124d910a609191b3055a048c99c81cd019234949348da705164144472817d121631c409193391b9223a496f84291a9923a6091842907e23532214c44710aa091c3e08913085109ee051812326720a2c4744267889a4512064c9230192056412680b68193248c49388f1121a248c48d89231cb212041338245056213d427b89250192323422e8c8484cf248c17282fd05c207e427a81eb0e02099c11582dd1236063c4fe42679246183c17b82fd05c2048c0fc84f503d613cc27b8927031e1b645208a3f145e281c52286a10e221b1442f8857102a442c1338d13130e09ec4f149279236248e491892701f224a40228dad024524a615982511855249e15482b31a0124961588c7492470ac41598ca4923b0114099491ba672048a48ccac31a21245e5618c12855f0abc8bc49158f2e34121d8c4f509ee0ec2489c7e70ead0ec62ae83b092230bf417b8a00921b0ac4649490b98560ab45f748fd971223f4511490980823092483cc1317d2302c482c45d0fb1) (ReplayFast.packedGroup 6 0x3582263c23d0476144497d447f83da11fc263844293e335045b149e3964a13f45b849dd9732218c59949cd964213f45b1498f925a483a4c4c19b1b75261e85d818c930b167c03e497f83d207dc0c5497d8da2139a335c7150cd525ee4998f4492f3067458846b58dfe1bcc34941f986a207ac0fc86b49057167c41549778fda1a3a4bac32909824a82121d0310d22193412149738d7649aa4b8c1ad02b203f4196496f8bea456a4b6cb311572185c597496b94ba277451c49699f964322007c00f075d259e01180ce92cb210c11d49418da22502265c4cb0879258649681ea92bb1be419382da92b70c7416e492992523c524abc7210a0d254e240939092a30b0c120494f859a07aa090d01102412536380845922fd1ad635a807c9297116476648178426220437288169293083c4c04947906a21b24a2c5f5128703fc8ad49418dae07aa49fd39b1e5924ee73d8e8707c639f249cc217039d24de7fa8459203924d622c90389267115422b9044925f3c4480e8451201524b632a865100f924ae36781ea8b3b16740f5492985563f1a493cec120792496339867f03d507f60fe8b2a924719e434581ea923711bc0f5491982de05ec0ac49178ace439205dc0bb09bd244e37c86ef0d21243627490c509b9242e10b90ac920f060c0b88158904305cc0c2815888c320840ac41d7902220343f987ff08c2118c37281d70965240e2a591ac92032404481897f022e25f2481c1110226262a480c985133a043c4c745c98b924c0247fc2190352073a2d9cadd14b62bb42d991dc91f70464873457f86f60b742ad857e91ef0c940da48f58a7e150c7a548f38e061bdc349463f8132025c0b541358c7e04d2478d301091a1d1a477c4af054523ae26488e291d317849bd48e38b3a0f7a46ec4c711590f3635781b4836306c41e6809a91b70c44393869291b307ac36d83510685235e4fa82b705563f82179c2ab05623f0209ac22d05e604d2446c1e7243121e61a9814502b11ade1e886b728e6102a239c473097212ec43c487ba4b646dc0c6487983d6003c67f43818a8a0e02421c06900ca0562401c1050c164bb23ccc54517a91e5e91884408edf008c098427b86aa0d4c13d825a8e13192c24f86928e0347cc7a242b5856e4e9a035c543007e0ad2007c00f00d5175600785d48deb003c4464585801e1612360c00f12f504ae007812a8d73003c932465d801e197200cc00f00311ab600790088d33003c85e465b801e4bc21fdc00f07f5155600785548c4f003c6304295801e0a52312c00f277d187e00794488bf7003c62a45f5801e512a2d2c00f0bf514660078bc08a17003c8ea4507801e514227bc00f1ad505ae007816a89eb003c6af44f3801e44f2274c00f0d3112be007923688cf003c92140ff801e03fa1dcc00f0a310e66007911c85eb003c35642c3801e458215ec00f20850a66007911e849b003c16141ff801e42fa0fcc00f0d7103de00780f683d7003c3844159801e07fa091c207287e21e205bc2171a32063a051c0451a3501563f686928067003c03583ac801f141c05b800f09ea12840f581f9006604240c783b88067316c63b80a2801f02dc283803300aa003c64980c981ca240202acb4f0065003e0648041016e141c0198071001e13cc5a78bd7049a0a646d384591b3e1f043e587c70f2e1d7441181231b064d2c0ac8cf50be2015489293c505ea2e0a091c0c908b20104007812309e6433451a8624853309340648033001e39646c1917b02a6471a126c545019105660648e592696369c1578cf4816f141c00783b9016e0b841888157959e13f455c40b78772054c32c80c90066003c37a8701016e1a4c0bf815702b245ec29e85411b910566064800f194a11342f7839882af00cc1dc87010dea02dc349817f0d22054c32c84f709ea379c28380c906de003c0fc84f302b24d2c21f843d05b603a401185ed0a46470c1ef8299194a238c642850b18ea322415e805b1862055c01e824c853313dc27a80331bce03241b7800f00824f146b28d251a0233446be82bd00b631c414c824d811e49220acc0c9001e048c2798d93191a1504313804108b21afc8428c24816f0ee40a98507019200cc00786f50e02396423381590d2e02dc29b817f194645ec1268d0e88cf396400784f509e61a046c18acb159a108456443b9a38e00ca1cccc31007a43fa1cac22d241905762488ae881930324019812309ee0fc42d240c98066048c27b80c9072a34aa064cc4902ba35340198543001e13dc563934f1a4e13d4565839909e62b3406488d70772206c3bc91bb1a8d0e561f685a48523147428a858284f72bf41168a9c83e7155c40d415d9226057448d8c8282bb003c489815d1a6a13a427a8e591a6213dc01988e922aa349c22e8ade82bb244c01988f10f3234241298158806707cc0ae803317f505760f9827b1826057417081f903d6064c37a84f50e0223cc0f9815d04f6304c17081f903d6064c72c8c0b088e119a019c123100600ca13dd19109ea128c32c81f302ba0b845df9051181609ec3408cad18562fec25785ef072909ee0ae82e10dea1c0447b8690806707cc0ae82e103f21bd427a81eb0e0200cc0c98693122d00ce0ae82e10dea13d4380827b00664d649e784a30d2232b45df427b83e630ac00784f509ee2fec14890511722302c25784a10bde)) (q (ReplayFast.packedGroup 6 0x3ad62bb90fc9d5f2af427e8ae29d1f39141238f809d1b18c4151814103193a1e109922e8207040c9fb40d7813e035a740c0e50511315e04f8c56820304041514e7d9a3618dc85c4e7b87ca0fa48304af195e216a2731c23d05861ac41e64e618a22146c28e8809131d0f36115825b047a08ec4b282c3003600741e64e59838245c272bd3f5206a3cd42268f209ca7025c2974e47842e45c40e74cd787da139a496ccd719c11b2e4969204887303e42fd4033887200cc1d6801b03690dee365837a8d7311ac35c4e3b803a033c5e04e158b7613a2702c40302b1251e8ad88928b7b1b3c2c245bb802e16ec2de89469bfb33642734d5f8c92357a6fdc593051d377e1f48e3e979f0fa45e74dd79be21164733494b92963a026eac9371e212eee5dd8dd0979f00f45e74dcd8b262f3a04dc1f5013537267fa8dc59d4e0fa480d4daf80362f726d6cff704aa389a6d3c2790171368e1418a0e85b30b647bb428f8a7e0a3c1144da19c6e0adc6f44d9f8bea10f26ccc2b3055238926c9cfbd055a3fea5e8c011075d106620c8bd09b233d3c1238e0e9a5700746954765840a1d922b2d35d0ac9360e5e082a29afb012427b4d6b8db2139a6b2c1e903ee064a6afc6f90c8e26126abc1e7232935562ae800e9aa31ad42a3937a9a9b2be459782ff1571351e6e882551d5135069ed8ff29a6b032c8fe4d319a4a3c1c22b8ffa9a5b13d403e4ac7958e4f422b2d231075235442b282dc9a37172c696478b8f16094c68d4d2d819a09ca695c01b036a210a693c14d106101e601b80789a4b114c22a8f16997b1a5424a45818a8e16023cbc797197934761f486e09a3709447314d118b6a4caa687d3e11c6d342e42191fc849b19ec337824c9a1307044214479a19218dc23b84790ace4a5a682c64b0eb1093612685a5113d34062a3885c8ca70b9c11d80b9047a053c3294a21a82e27aca0b82ff144133e62a4940a99eb2f04152488991120aac15b8f9e99cb19fc2d28ce492f70d0c4b984e0899f4abc267493392f624ca678cb2f0aee2cb2423ca731706211c5c44cef96e233b64318b2499d3092477482ab1ec92c1e1248f9695572c1c55583951755339635e892499c70b1c192815899b3072c0e2815899af1b3c27a4cd38e061bdc3474cd1854a4de42fd4bc181fa2f0207bc0f70261332e81082ad1f89331e326868e99871c0c37b8690821f043c6dd4cbf864a07141a1493f9e260aac7e2493b927624fc1f383e91e310f5e29183d699772f5494a4b798976137a46ec8dd16f132de8f890f294734e643008101820203f451c82a0996b166c1ee44cf899e0d0a654c7210d2131e663c9040994b2af418189ee9947285c564810f14dd1cb63968efa993318d42ced3790b49166e2cd859c97a32f4450b4c9391c6342c2834c8f896e10fa646c5930b912f5e4888bd7157132264ab8312990b1b3c61848e18a0e2542243c8e116c50576243815c99070bf450b4c3d808630f263ece8b01063d923c8cf7f0f223a3a63cccd7210131d6373922a98e30ffc97a913a92c30d4c4b04c61a2b6059a62dc6552401315686c880b2529312628d85130b05310e25b9412987f40ec79d845920f530f601d803f1cf530c637c86ef0d1d183637f86fb0c1a181a396c72d0f7d30ae4d884fd139d30965b3857716c9308e89882c2983b00548b44c139f3a0aac77948df9fb60aac79548d38916237a242c14511a50ba624282e88b2b1c3c2ca4c0b8e221fc249ac45712692cfe29f8c18853700f414d46b78c122cfa2e1c5c30d6d3016021929e87df12dc1f7851307ba008c28a844297ff005c03e42c384560b0a5fdc56703d52fd601b8cc286e70dcc7234bf388a232a25f7c0e515ed2fa632b927897cb085ca104933a07224cc78f4be19de211647db444b97c23c1c2258ff0930b005c4c2497b88a625ea5f0c44708aa3c325ecc0150a152f5e18189ea967b2f5c57c82ff16792f5e57c8aba97ab182c97e90f2978304040ac4af385ee0b945794bbf9b5e0fa462e4bbb9c4e0fa471a4bb5853e10e41504bb38e1a185c3324b9d965e123c5924b9ba0ea09547304985876e2612501c20f140508b6548822d15e525364a68dd707c6377a4a6c3e907ca394a380d17f129a467438048718d5221c25c8d2b716512e060fd8ac896f303fc32e4b758e223ae41d14b4f895608c2071c0e301be056259fc32705412cde4219102966b12e426e48d58e2e186c94d88d49667038443c4b118b4a495257cc2f7060a2b4a57bd2f704aa091c7c5435b8e320d6a415c6f910552ba643c92c123112b7e12d824515b7096c1238bf2959b4464713478b8f16404a563c251048a381255ac22b047a0b0e12d82c295432f1405c92948297052c5e2409b83da026c15f4a7f987e212253ece3104aa406253dc7112319298e5999175173129761168d12948b1a440c485d289132d7c2448b66941f505c52282f705fe283a522ca4515a5295e7b482491fed29261228f94948b0c2418289e8887710ec0974a419ea209247d84a3f8b824fe2244c48916c528e61a88158946b4b743484a2f8a2246a2016c119005a03dc0c7495f9642257c1758cdb15f128a656c84fd1575289e56791751571286617b8b24940f2e244fed1751661187e24089cc88ff05141a98657252a187c0f5810308fd27e69ae83a91aa24a924facbc526ba) (q (ReplayFast.packedGroup 6 0x394070803304364e4c024827b06a613da13dc03304364e4c9a88511050a161c11e8e08845b130426f40338312038413b803306221a14187868b0cf21a3424f817503020b84240821b050a117c2d9841307ea08b413d81590e0e0d4437e8a8b08160f34a1884df096e2d044f1427b83120604843803306221a14187868d05c2054c9c18744845b219420283ff15162ccc0ac88b504f6218c1164b3383e223744a0870110b227722d9c0330d1a1a1422f8ebf0312060484380e104ee0c44187868b0cf2127c0ba821b050a03441f0840f16660564383835110922a2c1e686bf0b652cce0c0818905c212047c88f6113c5117e0c48181210e038401983110d0a0c3c346849f05c2086c0a9828508be104c859838d07ea00442888515075e04043a248d984aa362222fc0e104ee00cc1888685061e1a2c33c821b050a103c1f8845f1b061adc38388d888bf00cc18882e109021a1434681810312124c0ab43a987562fac1d44033850200cc10d8b33062900ce14082770066117c10d84a103e207bca3e82e109024c7418a830107b22de45e2833701722a3c94a89cd098a21625bcc1f11a21167604783c288bf0a0413b840f00660a1418a830106a61b5436784a10b3a195c82d88ad08bd294e4719370806700cc22fc281050a161c0c482e1090203844ac865b04b610b61238c1a855f2984a2b8b2c806700cc1578281062a0b245ea81ef043607c45e081810312120414293cf064a10142fd87290dae294a019c42d03de062410d82770502128415783250302421c20783e103e22f04142858701a20c545ea82a50a1a334494a851d0e5200cc35f84d508be0fac75f86ed0b6739bc91f88ba855f403c2d98285030212040a98277050212842c382e1062a2f1405c929512b232ac1578b7918f238e456b500f8b6642cc1c682770502004428884a122062f1418a4f9183e207bc7c845b383120a0420783e103021204142858705c216cc4ac84fd19562ae2804cfb71f1e4cac505500382462e0a7f2c8931fbf09147704fd18da61b344564fcf919a3fac1558f4a832b15140ca4ae999aa05a45748cae9f2303fc7c84fcba0b64dea2b5cff50ad63c427dbcb2d22ea2e121edc09907b51466115825b218645c428c4fb59bc2062a734c6810b0d29f67348a7c899313241ee4fb18e3636ea7cad23119b612827c8c94326f225ba1ecc51107b13e3635d8f8c9f1f3e3c5394cbb997643627c7d17514c13e369578cd709a537860258638929f09bc4a74d839782360a574c053006d08d60a18235075e148431c474186164624902860515d104d66f0881080f33dc45c38afd153a2dec9778134806f01e401b87409b07360c9bc88ee9417282c5c24f8b9a3a2b327bec2451ef939ee73d83e720552fb60368569081e0eb21bccbed06f2309a7bfc51d25813de643282731a364e22157ceb31d0a3b541578e9c9eeb3b3c71cd07f07d24102688cbc1064a291a560ce391ed92a1e560886315d92a0614c858694b741ec1568fde94a70a14170895904ee161c5298cab0a1a381a529c9b709fa2a045298d11158126de5438abf15da26dc52d49599ee213f467845b3a10e0a142c380d11ee216cc6558e670a1a0c944ac86ed1cde0d0c35f8227247d16ce2d98abe9ee32e1c2bb8b849ecb218c5984e71840e00aa733ce71056e37d23a2c0d10a3e05a46558caf05de1d1499942ef82d20bbc6574e39848a3e3a505ca73153a2cac4dbc5b523b925267a182ab1fc9223e44789488417223c505820b136d041e0fa8107018d282e44789491415374e77483e91ce92a967218e3907ce374a090cd6102412526109894891df2a944774c3789ba4ba4896846926c1275661b89d4979b186c5e64e219cce0ab47104bad89d613bc2788bac97f7480473092be81ab084495580d48ec708f49f6913117f504ee09d87629cd309441298e68926709446f7443b890224ca0d7c1af087529162f481d091d70264475482b8dfe20aa46ac48f11a91dce3908a44816b02d43b942ed811a30cc17682629ec3395c12a8dee9ea338dc713844d1c593d3e76782551bb5396e06282889c072f0414f4de18f4249ba6e5c047094e396c1248e0294e3372c15b8de0891729cc538848b13ad3cf6030842a9daf18dc85c8ed69e6b3ce483b845120cd2f669c18bd9053d3cb619283429e370d4c66983149e334bb428e932c9def071c0e08398954f3c6422b902e954b0d4414f4a8b86860d44545436386c61ca2547cd2b22052a2e0ac887503d50db65458a8f154e0db45524ef38622161a778c6e7239910f621e816692cf43c427b8967026538fe71f90408b3b16743194e3f84aa38fa684c22b0476096c68490f0857f1dbc09882bf01f20b7a776c2c705920cac45681589dcb4cc473847e984aa1fa2771c2491bc53b5e05c823b27da019420548d391a62c9a549c3a71ac1221654981ea818f031c4424e0585020c72465c8cb062928b65168e04824b16d40924c6d98da111c22983e520ad3b360e481c302b11dbe009876e96833b841238dee95270b0c2e6439595262bd41ca8b408c43150c3108228865705641958cf49d7f15142a185392091308e61191029d7717d48ae4e7d9cfa0a2275cca1700ee26fa4e9cf9b21920c524e8cabd10c62b8a186d319061a4114223906e935b26b44d389d306da27422ebc5770bad) (ReplayFast.packedGroup 6 0x510c1a08fb500960fb408c8413080206921bed22515750696209943309b9050607281a50066050410d80e106fa423c8a1827707510df6019821b034f05b41be41a580660504094821b01c21ab20a0c0330436069c0c892b9031a2f940a084db07e20fb443887908283086c0d3818d00662f940d292b926d2050466692c90a22145494b8e8d08fd050614284130436069c0c6803302822f948a592072572121498b86d90d52361c26e804b001e04641e994330df644b2242c21b034e00cc0d2914b240e4ae49b4833504ee380c4b2847f95ee124c44c444b968227720d3c2770436069c8b890c30753259470441a780660d040d28277066a0c3c34581a725aa1d8c70341a5843606940c6819106c2478a0d2c21b034a4e4a0d3c03302ea038466c41a582ea00cc10d8285066a09dc19d8341062a1ca4070815919b206940d581a7081e33442508bc50cae2fb49e793a908fd069e01981ab034a069c19a827706820a1419d8729060212042508657196a0ea41c690b30a221454008910309090ea642c8c2518f2298a1bec1c102b10de6372866485af112c622423585ae316c90740798a9a25da019c0e500f200cc11a823103ee086c0a9828501a236e46ae8cad01260d2c0ca85870cb208ce1bc845304650de6049804304b619ac1bc434b83260cb634183d9220108ce12d8247184d01e607282350dfa07c43818033043603446dc807904660124859909b1fc6103c1f883a909a24dba177c34f1e3501e610d823503ee00cc0c98db905c20d4c3818355069e0a1493b82ef009242cc9aa840f19a601e2177c21b046a00cc0688233a63e07dc0c98db92622024c1a78f1b04b608ac1a78c39177e08ca11ac0e504690abe34a91ab0c6908d60198235043606446ab828109ee09dc0178193028201ec14282ef0522051415191051286511c8a18cad065a103c2b68a0b244a0aba196c281050a161c7058ac70cb20d2c9db832d06861afc4f88f8b04a21d146cc837d278e1884722434b8b0e0a4433785470cf6227c9bd892a85df086c019823500f6064c0a2827704f508d6019821b050a08d4264856d25a6510c2a4829126a20e3484d85830b0e3bcc95c920707c200542a7855d26d21a0c4a182a3043609dc01992b9050a172444c908702a603440b48caf1112014c177873f0e861f343a4834b2602117476145c991ae1c1a264c0e5050208d4019821b099207bc6be914a8993086c0708159028609dc43c823b046a00cc2648e8d0a2a333470344c9843605640a18879047642b411a8d7d0066421c0688bef1cde2264249947d07c214fc11943058baa0eba11ac0e5046901e65bf895900f2218c1574235850a0c142c3821b052208d4878827723fa1a2433b868318923bcc2b6816d05c2132420780c3189a026445382770b91229e20289e711ba3e6a2e4c40f00661fd48ae828513e225344bf44c9850a161c0b684131f960a6410d80e109ee0564475897507e50c1610d823501c213dc017816d02b20a0413b828505c200cc06885c9081e13249b4893316fe0c144ac92b0899343c411d90470dda39bc11983e9099233cc71f45c981c2086c11a84f7005e05b40ac8281050a411c87882770066034420983e1114e4da411d823391761bb473785930b9248fc18f8232914f0b8418a893316fe256445a44cd95d22b2211ac033043606349038281028a0c5402592b9050a0b840a980d1046a133414886831d1a250c0ca816715d22742266c0330436063402580170f22229c0a28277229625944db840f07a613324dbc2850066086c0c680170f22051413b914b12ca104c1f68e0692ff33b4505494d8a5a31b42644933a1922f540a5492f8b1a49523c8c16d1bc1132626487908cd7014401b44c9848e117e4a68aa4879b1b5c1b14295a30e19aa133d2d3146900ce019821b050a039413b828101c2099c22f829509be139c3578721079a382473190c3099221e21e6c4810cea2b7c2b6872103d616b48044295806609dc22f80e101ca086c14a90c322e6336c4998878852b0a1424082770502099c22f8033115a127c07080e504360f3449789b705221a0414a897f12861c024dbc03314f90f3666283cc915b273459082f7158916ce12982511c811326273822d12ae43c49eb429588262b7c48c8295189219d434388590133100404c84c91159117e07082770066086c22f887909423e5405c8cba860b2d9c54c8c2516422d9453685b5060a39c2133c0e10436099c43c80e5006616cc66d9173218609dc499d0f11efe440a157cb2b055e2c8a497c74513c522d64998a0a84cf099c13b828101ca03840198285116a15b4084848115be24640cb892e92673e3c7db917528ae2c8a497cf8f1f6e3ec450548b584ce09dc072803305291d1657d82eb1649099e2d9826701ca038413b803322e2086c4bf8965093e464c0a08281050a1d121b6c36d15451d162408e0905221a044a18745126628645644745928e278a2d9c40f01c200cc10d84a108be159465d887888bf0a1410d803301ca09dc9c98587052b43c413dc23b1c11099e07080e50066086c13d845f21860a54133445f84f6127c1f8827705020384019848104360a1422f856d052232b43408aaf128616cc5798707957245d44db45b3925e278a22fc0e504ee086c01983cd9c122b7c4b2823d22e214449a8427b84ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa41c287c1216a2b0247ac73100863c923e1c24704a23bac47a8f168e632abc66287311bf203943988df91e92092479e8eea8e6309547a4457995e6282c55d8f490af201841248eea8af31cc479488dd0af11cc655d8f490492369c77545798b9e2aec7a48f250aa60e5c29c828504a6092478b8eeb00c2245c5828efb0f861cc42bc8659010a47ec0b8847d16fe3cfa582cf251d120fa47a54af38bd23d2247acaf30bd223d2579cf4b0bd23bd4744808d0a7e0d8455d8df910ba0a242a480d11e4a0fa45fa48f59dea3d2c1348abb1bf23a2447a8dbf0f1a1d1c3e48f2507d220e2574c0031c092b2e03090d695772aec9698f249577039456591fb15763c5c90182451dd52b2e2f485870522039404280811e7e2ba47a58acb1d112ba61bf8f290fea456c79b93ab18192aee13485e90b0e0a44072808501020dfc2e4849f22b651fc20d90b907da3d2c744870110aa1f0485a8aba95b70fb485c4acb81ca519c0428f2515b63d242f48c7722aa345c1fa8f2f078247243ef88db0f1e2b2a56dc3e91df609243e08eeb216e4d7421783f507823cba565c289158309a455dcdbf1de92abe1f88f4495570aa40374a7b8d4229ea552c3eb1989019e4328d1b00ce3de2306c60d08152a8e80e900b089a3fd254cc7250d2529fe001828894c71a042554a37957248945674a29895a4e8250cc1210881282e12a8df88c5f2e5c58e8b050c5e2e52501c0031b3927a66c3916486fb0df456c49e785620aa477c84471df927764e79225136126de1f3898fa1a2023c639497f9b0e40c24bbc25314ad06a60d4893892b30204152494d80060c722f2ce37055a3862257c4af0bc924ce01d930084671be437882c3046524ae37882c911dd15462f785509237454c84588e083cf079c0fa818e91e7018446ec04721ad22fe2c3918f09f1146e072941080df01bc7b38245048e09247e48e251fd2291407280850bd23f847f5817d1de64b4c29f8f0505123f5c01f845504d20e1c3e090b5117e3a7a096c04502fe04b2225c06d089501be7f5851b1c4a01bc74f48cb8b0e45cc042406f91963fa4041806e9197237428dcfeb0a3609dc7cf82691e7a3f5c74f83e91df643546df451b91963fa428d88dd84aa389228dd1c711963fa429c822300060954712806124024afc288851b0ace263c46e830b1e0a3fac144803f0b9e3e7c74f859301062bc42158fd691bb05f490748d98c9a32a2465ce9f2406389403780831fd501be2af88cb047a47f4037806904ba31da465cfeb11961e343e485e91df61d1c7eb406f80de0d84967406fa1763fac29f822304ee47f4037808d1f3d01be00e801b002203445fa806f1fad232e13488bf9b7e3e7a45ac315252a43cc5e248a7a1e64a545da48718a8e1a0443891b4858307ac2c292570581227691880b9181d22668e384f891173c2c1558fbe908f0c7442348718da61b342d28d2c909309e48fe443da65210f2423ca0f158612940444749871a42cc2888bd08e8f152442e4743a172346c2e5891b10c900ce01981588e7f0fac8db470792261b6a372c56525290406185821d02011ab6022818e8d533db41298ac08cd7456c186429d836625cc14e81588c73000c18946219a36106a2f2ceed0201140e28a85110a05175680892af250910ce1ba84328b93000c20e45c5833a4742297ccf5054a008c06744cd850a02121dac3b523c113269ea8b8480df171414280e500de5002132c59304c90b6616c8a0e88f31ad49ba447788f248cc23b448585fa417a23fd3b31139117e44e91d723cd085610a8b39041a28aa10ac2151405112e2ae8fdc87a71a242f28586875303fc6d2439583d60b24360434b91ae3aba18dc189238d020600a801d0101033e02e80ce820f07bc0834233859a08f2117c63712ca07b4a13421b84aa117a0f8c9eb159e2b5451b8aca817f02fc4f9820d157d069650092b31655063600180868283000c25140bf841e08544f440bd90c6211a03dc64b0ba500ce23689428007039405e807b050a000c6b28e6900f600cc05e400380f602f40018be700f60a1410d81f7017a0d2c019c003006606dc06881cd26aa024c98f931114fe2efc51e40bd80f60d441a9800324f60d3c14280bd02fa05fc47985871602366c6738d21055a2b4a05ec07b15be01ec12d822b069e000c381835106a649ec4658659017a0c6c118815301a232b40498195046502f6001807b06a60d3c5fe92c516022b6c03d4003800601ec0fb821b01ca0632001c0e500f600cc0f8888b03ee457c98e828503a2096c1158353069e06dc0688315093e421c05e83e1114a0fc40498849117639bc1b78003011a0a6c2c98747168242d421f826301d208bc47840bd86a60d3c18a849f05c2120405e8ccd2166395428a801522b6236460340bd84b608ac1a78093109239bc1f48a2908963304249407b81ca0a140a08587052222fc019821b034a4da405e80bf0322064c03d910504ee0cec1a08129195a0734a238943113e18e418683b30752103c555839516d22bec54d910f16e50ea61428f271c1502fe10d8033050a050445f81a5017a069c0a082850522161c9b4821b1d1a1a0c45f80bd0066054c0688be52572452ca218d551286059c0ca84cc817b00cc05e80bf0a5e481a0d2c14100660a142c3868d1cb2086c45f80e102b2127c6aa89191116) (ReplayFast.packedGroup 6 0x144766496780a2259a35cc0510d7128b60288a2c8873014421c45bd80a216f251ac0511b3d24b6028892c94430144672424d80a209324b7c05112dd27be0288cf493bb01446aa49d580a234aa4b2c051196925460288bc0928b014466c494380a2250a4a0c05119a1166e028859a91c30144470402d80a200b249ac0511281003e028800e9233014448c482180a22082492c05112a1248e02889249217014449148df80a22592467c051121511ce02884729087014442146f580a21bd22c2c0510b091b0602886c082570144095465d80a2197234cc0510d31196e028865a87f701441fd455580a21552313c0510c4d189602886248bf701442fd45f580a217d22d2c0510b49142e028850a918b014462644f780a213da460c051215905ae028816a89eb014427a44f380a213ca07fc05101fd0ee602883b8873301441cc42f580a20bd214cc051053107fe02881fe83d701440f5415980a20562433c26f27f104ee4df8b71164a285c5b6841902751ff602889448067014401947f9878e42e23f7c0510e461abc27a479b98a246d23bfc209250e44248ed477b80a24de42fa463385520ac478041af8046495c31981af07bd1da615985788eb7014466880231c751cee0fa91f68e6b011484e446180a2085c230448d891a2302381c05119311bde3c688248be710542f7840a885b011c28d435580a2000c0c2850a86a70f1c205435188a611542bc434f88b237d21a2c05119ca0c0218bc5e90e8d0bbe29e83e325d6209212dc7c110a907de0288b1083d32ee43bc41b184de47f2049c0490ed10146049835505de014412d82ef068a07dc18b81e903610d160498e4d00a10c5e02887e30125096e9648cc28363062c24a8b4e80a30d3c177809303ee07a468a825b00a20c5c96e81b080a30d3c64a82ef06aa024c1a886f706a61c0c51a8cc3182a014431482a084b70d3c64a835505de024c37b870304b628d46618c15068a014212dc093062e152c2f992dd04b6305218bc34f192a0d546d482ef1a2a0c5c6da434f81260bbc1aa935519860d4c1a78b011a290bbe177809325ba10b212dc09326aa3254028c73b19ee317407782ab0a72024ca3e825b00a20dcc39a8d6c8e770d546d492c901250bbe3ad82ef012642cc1aa809307e236a2177c3550e76471c0c482ee8e771d6c39d8093144a30523adc093008e10b61aa825b049210b239ac3eb0125080e101939713a906c60c592f881270d5439a8c1f1836024c64d80c9193d024e0498c1f06aa319494c8dc1068a33ec15589d9036236a498e8c9e8e77093c12d4735848e096a37ec003259d0d562f486fd15be0d541a78e808dfb0d4c45b80030e75174e2c986088b4f4b9c68540bb882a101420380bb0b4e128425188650ba61a0434285c909f2327c41040bb882a101c202888f08d211c423785d30176336437e86d92259174e7e892e88aaf1b3436982c287df157c69343c5856e0ab473c86311d310e9645891651a8d0de627a869684d7231476e42319122059a0f9c2072595078649a843b20ed06c60498455046105561f680e521a631c208fc37103e5043e165896482031c6c0cd810e81db000c51040eb8b6a09aa069c7150ff102d636e837880a7451414d8ecb2601013e8be85d28063007400a90d6801b023429e836f0b2606ec0dc80312196182441c8bf50e1e1f0406990b51b7e16d42ed883b03c203ac027848c80170fbc66640098a7e4b643f7400180120f8c1f38eb3001a14fc2c880010fc63a12000c3e100a63b2400092c91da900066318c67056e201c22b81b10ef21e0476290b70eb61ff40aa925b1bba056c4338001001603b40778e9d08824e8422d84ad078a125c3bd82130169014e666925b259242cc72a84150a2214546ee8ed50022005476283f522b6201c22d84690ef23adc85c87cd00a60e942ab91031d25003600483e71d9d002600490051d7a39ec1f0925b119d002682e800923663cac0048ebd20ba39ec1f0800d20aa496c728810120b2333496484152166128c288906307ea004422d8469100e413485c877900a61f341d2855722063e0a080cebd1cf60f8482e8f2b24b63944004815b2592418c22b82b713dd00361f08e5480133af473d83e124b63af482e8e7b0fc6000c75e905d1cf635cc1f08009199a42cc72a8415083a145400a90550b7e456c221846b097217ac0f540099d7a39ec82e8e511e5614fc018800302a6416490392c920c6115c40382b722821e6c3c0905500160034004875b0e6a047c305809f0202277239acf2b1fb6237c07792348bdf178c20e455189ce39244a041b18efe208c3c0803f056e17bc39a8550804b00940d845058a7a14124b8c35112e11d0610e874086571bf4195492b8dfe24aa447c3ed086913fe03291568417223c105424d8a8e093215fc4ff057d1ae635c896e945b0fb4516492d8daa24b2304c53d15e106c600d81b082cb0bf40b2432b8c120caa290c5211cc12abe41a943094ff0ecc8fa4a0b892247124cfc5651ac10d2610784910691260602490988407080c102820713011c7e24092148e2f1c7c38b871916551c7e5c3871f165d190e4cf8643132d23d6250818e90fb0adc82447c390fa3cd2398d1532116167a2bcc5791e922aec3e18df88af315e412a82531bf23c5c39891c706c229fa398c7311e4a23d47a5853d1d12)) (q (ReplayFast.packedGroup 6 0x4b24623404197d60024227804108aa314c62c812d18ce1b64664412d8a6e028c1f083ed18d6313c5e181de814700242ff80bb18964b6c3e887db18d6077c6278da5096e4c3401184dd08d61b4c4b240098386002462f83f12886496c633825517bd002600481c318bd00260e180a3188e002415a8c2e8013070c0048c53025a070c05184ef09d6114c0e48bdf221a1f1c3fd849702a646ca0e4c1c30146114c0048c5318d614ec0648c410cbe0acc0e487c10f8e42dc41181df0c46257c62741c98146114c60240098086070c63580a3089a517c00490ab05661f1c62083bb18b244340648bde825b31640e183bb039a3104096825117bd070e5f58541014613c40e181c9139251b469c91b707d60ec46b741c98386150405181c9039607a43f180fb089234a41f68a8507ae323c29186031aee49dc3b7444989e20ec61e087df0f0614eca3141e9839607a422b8c8107e2510c92d8c9d04aa2f8a0f4c4f11a660fc48db800b192235a40f48806839714ec22981cb07da226c6b441cb88a60fa401e837f0a7613c427684eb174251dc6b483c10fbe1d348538ded258d07260e581c9007a114c6c083e91081072e1f891b71caa0ec422b8d80839334cc2248d2e8387028c2a0853b09e2129c59a844b0392070c0e58d2f08a232045d68aeb039213b427583ed080610046798ba7174224644ff8550975b15040e483e11562100c2008cf3123207342a841cb975a0f8455884b70806137c0e58554975b13c45ec8aeba14e34a20e1cb350896028c2a0853b007a0fa4420845915d62f640e1889b190d2bae1f48aeb15df13ac5b14aeb89e20fb45fe41c3966a112c0e181c901462bac56f840917592bae00184ef09d617ac20e8aeb093e1c845e34aeb89d62bac26a8bcd15dd2bae27684eb15d6186c5e54bad89da13ac48c84bb1705070e0e484a3038611b455d8086839313c427684eb082a2ec426a8bae838712ac275840915be1c845c4407f808a07240e1839900fd112e25380a30a8214ec69c844b007a0fa44208d8517a20fa401e889b070a35bc3e08bad0f9a17cc6ac4be787e613b42758be717db0f1c5c14be789e213ac5b54b35814618742758ace95630f9c1f48d288e7f20848e344a78a82028c39f86bf0c3a2fb41f88ccd288642cc92d8e550a2a00542538ab10ef246ea558d25b09e213bc3e690b70782300c6b38d7515622cd461b8be6894f002c6c58255094d2fb627891bb0ef21f3485b83c1181235ba39fc0a30a8214ec278873f180e2fb464b8807214e1de46b787cd18130fac7f18aa524b635646d59333182d2fb629d873f09e20fc46669443001642cc92d8515002a456c2348bed0a7613c440390a70ef235d46a78e1d1805301e2a080a30a761cfc27884ef076211446c283f12886201c859925b1b16429c3bc84a71ace1f347f18ab11aa50ec664b83b119151cfe27887e30e7e429c6b74bfda14e359a5f6d0a7190d15062a08d451b620fc4a21925b1b7a09546104beb89d62dc25d6c46907fe2eb22a0c03d0146150444d94611af2363c6d884ed09d612dc5c14be79a9e002c6ac43d787fe51dc54283ed07ad2f6627684eb096e0fb45d04033897600ca56fc5f515be45bc23584b903d52f5642e8cb297a331a460b49c988a6365a253c4a71811257e2f68a848897116464b40a38146371a1cfc39f009a435a090c53d2271028e05181211a9631bc1f4844b1ac6386c2f9444b98de04846a580a30a7e226c12382551af6333c2258dc28be713c4277945883bf0f8ca2e41218242370c2a480a30bd221741238cce82430954051cc2901ca028c0908d4b07e236da090cc6f0a7e36dc1f6889b1af5028e0518e231b85028e6148c6f0be6352c1f481df0dc613bc90f85f70492094c6678d2300c2028c18d83610af22c84155943700de272488881208be732e46e18f3d0492333a195c6f906560b6a215c42b177e388a215c42b05c22cdc2f9828312be2cf22f9cbbf247110ae5df9467010a32c421582170a2601741cc908d0be52f0600182811eed2efe140800317ad2ee6286826f053107de0fb8300976b4794a4349e7842250521a2c80506890bce16b89e705520bcc77f401b802e004400d8143157623ea59bcb3712ed2e5e4bf8d7e95330a443238a988bfb19bc44f85470cf617f4a3a81ea8d5b051c10b84610d5a441256bc277153524be5ea81588c5f18bc56b41f7925e1c8c0fb4b958bd20cb25bcc6cf03d51f0e79a87c31e6615e2463c8c70af22dbe155806e918f0ab4463432183360c821e2c3c51d591ea65928b6f0f522c5252bc2c50d6d22c65a788b092ef25dc52b4b6787c20c6c5b38b7924b625de4bb8f7c96f32d9c1f0831b24b6295a5b3c31b166d2d9612282531f252d3e12282531d252cde59b87a507d222c259bc24504a63a4c1f48f92821f39d41248e8480a30144087455180a215421bcc05106f1241e028890681ef014407b463f80a218fa599c0511ded0b0602882c081c70144071487180a221c248dc051123514be028852e853b014414e474380a21d0a1cac05107290c160288304895f01442574b1d80a2338a117c051045d0ea602883a8834f01440d34b1180a235f24a7c051129d2c160288e0295e7014459b4a8180a22a023b1c0510ec52a3e0288a8e95e301445ec4adf80a23aea442c05111092b060288dfc9577) (ReplayFast.packedGroup 6 0x1e8c515444b87da100420a443b87c210542e58481050216b42b6843b27822cac224c56d276a11fc8ee85a314a20d04556443b850a12041408fb688634f048ba8b3a88270a1413b8fca87ab0f5420a4409881642e469a43b78d22244c1cac64d15690cce81388251f5d0c162f181ea85a71be4325830485934b7434a42c18ca63822138c05d081508961b783712049087e01a93c2835f100c06741a385621da2097c4150b86137a07ec681112a23442c6887081c7442c3d3928101d5008e30086d90daa1b3c11280230c5610c428383b70c0e0cdc15281af002a426c1f98412804710c430092c104e24a3c2a3802307760b4c16481a3066e0cf45db82a501c603f4040819081fb2b0c507808881c7000c56180e30f15008e13880fd08760d0430092c10db2110409783370c020a94011830707e6216458989bd16be29b45628b610eca2d7207ec2710daa000c30086cf043e0cdc37f82a5003a03f416182dd06c2256a10fc0030c0203040068847043e0ccc4f742718346432419b90f28347068c1ee8337148d068e3008337054a068c36c9309067a0d0421886d50d9e0894160822112a220fc60e827107760e542cf82d10caa072470442718bc61024138875a8583180419b82a5002a068c00e80230db24c2419e92c10daa1b3c1128355058211241448743082d11262f18279072a0b0c27c43dd81ce03844a842c187ba4eb428982c08347068c218c337194d068e218862b08761b641f98601258211247ec83ff2742068a224c43b0db20fcc19b81af8db21b5430082a5261206ba218c43b0db20fcc36a86cf0c0208942248431251e141c1db841a889310ec36c83f30c021b543678225054617540118307058110ee3008337054a005491644378a8e13d42c142c38586440a0d7c02307be324c28981ae8863181c1e48960885f425495143e5802e0eda006c2690d66149a002c00500190f5e0029112877f001439e43bb8daa2de21d4c12908c107a68e1898683c340741568fc283bf10ec0f08f3883b7120465e41d5922623820e4c5470b4a01f20dec21d2571028e1f684b7107e0ea201cc681117d00264968cc8800b07a40de80a309d62dc4002800909aa1ba40ed81d50dc613ac5c49323159d00260ef8005837a13ac0e48009000a29ca004c28509d62702002c005007213ac04f8b990012045c56c40098012325a01cc03906fe2f9a0e4c3bb09d607221ddc3bb09e213ac2078b6a877710741dd83c7083506f61df9465037a0efc01c837f09da13ac5f683f2877f13ac0ef81c983922d8a0efc4eb03d22d8c004803906fe001427583e507d235e465084b729022dc20dec415001206f41f68c9709d613c45d584ed175e002496a8a3102262b720dec4ed09d613c45d7803906fe06f420a4009807200140ef83bf001106f626b83f280132bbc0ef803906fe0fcc0f484d7014607a426a81090012183c37481db03aa1b8c27581bd0ed6217c3628b88877f0f941f48d78877700e41bf83f283bf13ac0ef84f116d50e7e9ae929483bf077c0e484eb03d20f1c5b141e989da13ac5c141df89de13ac5bd81e9073e0ffc0048c2d03bd07a61f68cf3073e100c200891903d10e7e1f6841483bf200489a41c9807200141f48db083872edc19a909c81e7071c0ac40bb860a11bc0f540418d9e248a01cc4ef09d62dec05d84eb007201046408a7316e2045c56740bb808200e46408005001213b427580bb01e62e0c26c8b71060213ac3fa8a1d02262b3a079d46509e213ac5b58b6307fe2ac46a240bb9a7200e60208009259202ec0db8005192e00e40e180f3039235bc1f38db0839300242a58cb1182e09545528daa81e7070c004854b1962305c0798d6f1fc635642f987d70e9a30cc66f41c387c20fac6b780f3877e430496340bb800a02ec1f083eb07e203cc0518db11ade0efc3ef878317d6045c8dd40f387e2325a05dd47d0011028e2758a728083028c0048547008202ec5fc80c91a0e09142f48bd48177010400485e904a2091c6838cb30abe4402051c0411a7e028c12a8bf8814734fc1248cb304a6468c6834041a6aa0022002c009008230bc0029355188d001662f8041185e46cc62f80a309da13bc0798c670a6e02ec3fb87fb216e1f9c3e381c318a6111c1c380050861070e0208c2f001217fc5428c4f03be31aa05dc0f318ce02ec6258009008230bc0a980a309e213bc27584970936111c32c866118a6310492285ff259a11d40bc8a8509760c046278c6b02b213541f18407172503ce05d8c4b0aba4b8c00440bb82a6010461784f109de02ec5ef804501e61fdc3e6839e81e70104617815301762f7c0be8c4101460e5c0048017090213bc27584970936111c3308c5318ce49142ff854724ee2a1441540bb8146002427784eb0be61f4c3fd8497088e314c12882551882193c63340a3808230bc62c81c917be028c0c082511881028e62c80090146298c63340a38012070c1f08c5918be02ec62581c917be17cc3e990ab008230bc0518c530776129494a8b9f187617e40798436877700243428257188107a600484ed09d62e0c25584bd0b0907260e48c58839705fc8d941c398b2070c0e48bde8387316400481c31992319c6358e6d049e1f0461a87cd216e17cc0ef8c4b085e313a0e4c04118d230ba0e1c0090db2317a096c537070d010662f80090082))) (q (q (ReplayFast.packedGroup 6 0x480c151866124064b4c072856d0cbe01ac463432981ca020404285e905220e84340817f25a61a6435386bb0d620cd42708701093e51fc20d868d090215b41948403019a102432f8cdb11de0782194c3290e7d1a9e07280850bd2106c040829107421a34340817f09020a948b991c31a36470c07292d30ada14d4330865f8cbe2a6a330c06b1125197e4ce8ae31a762b9229ac1a3118d05ae064804521ae31a429a8d5100c500d601a803b0c9e00bc86387e31bb504c60b6817902b100be01880170c9e00bc063813102d6070409946558a22147432482ae8433000c043821901ed193e8438c3d1c9a193a01fc03f000d193e01f803b1d0518d65c484fd1661078627681e08c4708442f9461381fe180e3bd84428bff17042df934c8bf3039c46240ab815605622f9c71310c23d7a2eac19b24f917461f584148b1b46e434a4271861e471a031c06304e11606001802d0797106c20e83cb081515460a380dd08f9151630080230c69150e11e827d062915063408ce10f36437c3f785868a771a04670855d0ab64f3a29cc55d23f113c63ab91c1180910a60a2913e85ab087421881e714710aee4df8b71054f438c5924297830213c2112c087000e04460888ca28447021c502800683934ee41788a6682431064044cea50076072471780891f46039400b8121202617a48e392d30102107442e858305223124365940b1fe60f847b5854f1ffa08942a2805b202a088c3bc87c1104e46ec1c08c190c3a1afc44f90168447164c04690b510361cac9978297063e0a9c7e04121839238bc0728fa30ada048475281c91c5e022480a82bb07c2088a15dc5930076072471790db00c223743048ff2824314e42b68ea51f46023401d81c91c5e173c20e83e1202a174486d82490ade018446e8ff31a820dbc0908a430f821f2c85a86130e9a4cbc6df82930d4e24cc42987930641088e1118cb11fe5088e1bf90dc83ef020448e41c980e22b1c0e49013011243aa0e4c56d00e21e2a034c069109207dc56481c905763cc40fa81e504460544251874703a6145442e422380d2511a0e4c1c900d247f413c8746839301a4a2380690362151c03481c90cf610a20e4c2d50abe088c0e4859b01360aec79891c700950aee03491fd04f234042af806923fa09e412082cf05aa054415d826f1e621ddc0fb90bb195a0654863829122ba14ec6568dc9200e073449a8cd68a7708a49ed87791f7a24547f8424d88361fe420e41f78abe01a412082cf1afe47f485d826f03ee231c8d981e083ef157c111824d03ed03ce0e080f28a4f44c427a4513850a33e200fc2b70346007a278c0f9252110163458362871f07ac19385fa871b0e3c1c68e55198a41c492d82551cb90ec605c8e06871f11a43a4438da4b651f472a8cc5071e0fd41c68511216600441d784690a4e11bc8fc91b71fc6101c202852d09e20ec482944f189e2144a296c93515810ec61f383b116b9149e83982551cbd144e7638e7f056e2b12278cec307ce3f8c82944ef99120c72276c2b3155513ae2bc83510f3113664ea8240894b237c0d587628743127c8ad406b9fbe09141d08f5b1dbe01ac7c043a198ee19640d191c702a6010c2a283a100de3b6c5f98f5c874315148e381a302a60e842bc917b1f110e8663b8659094d09ae3cf90e884b7039479e92d31c9a1aa2029d3990899007e80e83f1003e496c71b401fa88609548104007803e3c4c78880071e0e0fc492d82551bd1007e788800728863c1a003cf151cf20dfc2528053007a007c7898f111bd23c2c0aa8f0902421f2c3a687c10f9a42d42a983e90a7a31ec124825b0742001c02b80591486029410280db0e9e0efc0cd932f1ddd096e777920d1b7d014e00f80531e12096c1e083f526ba09aa12dc03d216e1f040904053811e0fa401e853d0242290c3e087cb216e1d341e183c1264e06741fc8388803f17a400f8de906fe136200fc01f0b0e471c1f4837f28fe502c24f85471e1e3494277401f8b0e471c3fa8053003e3c3a029c29101ca020400b837f1e2213c407e90b7128e096a00fc587238e1fd478480e501020fa41bf8f1122424f6c3e090b50f9a144c39384ed00a610dc76e801f09d5144e14482691b7e3bba278cf11083610741fa83ed07823c2a277c4ed13b1129612a84d91e25014e9ed8043002e0dfc433855f240609a477782ef00a63c2c2c0867b094913b60298eee89d7241478644d99e0e13ac73c8eef1e2a0fa426c44eb8bd2151c123885d1db913669ed80538af2150c46380531126375426c880b1e15014e7838043118e0a2c1c087cb0f8a1d344148b3f00a639e226cc61d112628a445444a78be2010c49e44a58cde166c0e4449b86a22f82224c1a31b410446224811113ad11fe36686d303d511d690d90f888c3078c9a3444fa80e4082226cf5904923f12088c111022e27aa224c111022629520a4c43f1be628d400e814927ae0b7a21dc0611b1910c610e814517a5104e20e8adb083503760018017028e44148a7818f00c6434c06e41d39286059a05fc0bf05020a1437d86f30b5a1bfc2b6800304ee104c63b9403086e100420784050d26074c10a81fd090e48949de8449170908566b0863883a714b410a40bf8826103c2008a45050a225424082810b5a15b40019403042a10ec0e99007056602fa10ac003050a08542188b391746) (ReplayFast.packedGroup 6 0x40e09e8dd102060fca01cc547007104f61f88e30827748b429d80150a81040e552810281fb2a94713854707da10d47148e350bd221746ff8dd107d2448449087c101fa1f3404487d9120a116c6218e2c820717a471a8e2722421f043e6854710ba37fc45f88e90b061a040ff855d011238a448287d91c5a116c26192fe81bb0fb471585e90a8e21746ff8e2722421f0485b808f07860f042c887c510521f2c3a687cd0a7a00f41b78bf1117e23a42c181ff0a9e157434d881b1c52290c993850521f60fe41fb805b0fb20674102870f0e5604f432083d6806f037401b833d02060c742be8289017e037419e8103063a00dc1a08831066e15f4144855f12ae1abc0738a8e820700dc19e86fc809b19ac18680fb03bd00de06e855f006e13fc13b827904de2a0406e82cd126a0cf419b85490682161c187841d07e6021c081832d027500de06e8503067a152428a85310682470c1898315288e18dc00e804d0d1a19dc3fa815304de24d43358b71159243c40b48cd5054e00da06ec5e90b0e0cac390816b067a0cdc2a485150abe0d0423d884f22fa50c434986af04ee037415084d9044205ec6ea8535159103762c3806901ba09746ea828b16e24ee43d4447b8b0e0cac39086d1093609dc23d449b8c6e08fc283447b8b0e104c195416b867a0cdc63b832b04ee145424d816b03450cae28a872123fa20c4981801d066e0a92081c1510b0e49fc11081590656040c0e8847a8af7005c2bd81fe85f30be419d8a6e85f30be419e8b7685f32dcc387832f04ea2a6c17c8b1f1356084c97242f984ea2a6c17c85d50ece2dc22eac20516e61c3c9728ae285f3273c3b3899c851b081462b83588273021c4b580068053066c17c820702720a34014835d0dba1b7c3d585d48edf03148af476b8006285c56b8b250bd215b45b985b50f451da636e86e70bb51d96062909c8eb721a406289808eaf2a4427e8a9c8e93275461146b98d72130c4aa47438656141a39fc0c517c90cb60e8832d03bd015639380548e7b12e42794715818a24722ffc5ff0d811c1e2478b768bff0a7c2ff8b048de70314a4341f7818a000c0fb44eb846a4afa064c0c9238e062481182530de50326275804521ae01847cb82450192408a275c4eb0de71bc484144eb8de6412c83e824904a63e5c8118061238e435c0a9801509d63c6403746f3808e4b4c86b908300c22c1a378c5e900d51ba612982511bb904ce07c9291018a04ca208c6a308211b8e16286b717711b5695f82d104691b4e08b80068c43077443f4581981e1282222c41f1f350ea674582491d39069e1a18e0b1b220c7c64641299bb6377c735412784aa37c2063c4671609031619d82170252049c19a8621018e069c0f780c5088a148446f41a7834e188413c821701e6051468441a78c420ea406381270252085c00180171cb60a2413780f302de050c2c040c78c42049c09480c72136144422281a6818f05b431081cd042e005c06383f30da6210c72981308da707bc07940c7834e049c0948017018d188609486210006085c0e0850b039a17a470346218006188414440c7818e1052035c06b0b0d0b76941920485770aec16e464987fe0fca1d4c865028e049c094801700da4d7406383a88c2f25b430b84f189fa2e1a1bcc4ed285507a62af81e8835f111c27840df81be06ba1aac355238d01460f68050804b19241bc40138026009210fc043043d177e2ef94028cdb152c33645ff850a17fa366c1710f211b2e0be8bfa8d8b06cc7c646b389da364a353cb650f49198607288ca85b30b8416c465f8e421c1a04cc59b013108d60a28234834f05e40d34651889e149422c897685a323bc168838e889f113c1298a488a4b001c12982451dcd0eae292849f075517f67a090408aaf100c410449b9572266c8718ace88e707940fa89ee887313b4464440998ea47b21dec33712d10ece38a8eb482b7056c00343a384f2440a199c19125a61a52194ccc505b751f434a42d385a61a3a161c08908aa001a15dd1890ca220220f4c6490aae32a20c9c6cf0daa24944a782c282d7202427640dd8df2257421c82da816f021c87880f90e6a213478c819280d701ac96986870cf60ca405b81df01ca1c9c15d40b781ca021403586f30d0e1a242f4841d08360ca405b81e7005e0fd41f0867b0e421bc49698cd709c2102c256947f2816037410081e902d6068c114cd31011107a607280850d0e1a24256867b03ce1c9c379870b0bd201c42b688f9045605ac0d182590f121e1c40a87b907460d645a540b788c2079c05b88cf07da51fc205416b8a6219ec343872701ca4b4c2f4828904d207a40b589271d823c8c22b904a83d308a43bc90b5216e0aec0f4849b06a2449c4a541e99f5a0ccc1de8aa682d72764791902d20962ef47d9406b8bd2039420d806b086e1b3c2fe406b8bd2039420d806b010a0ca40b58271030607a468d8d9c82d70ca40b585e901ca106c20e806b18920214040801703ce01549db86b50d26144428388ef2392102c1d983ed078e02dc55781e1133a2b8c5728ae114b22b9c102871b1fa90ca60728081008a435c599813282d703942f4841d00d60a44042808125a60ca4064816b117a0fb4335432998c2059c0ef87f50e12110c0c1847280d717a414880e5010a0204969848102fe1a0434681730742106c19485cb19d6)) (q (ReplayFast.packedGroup 6 0xc140831301ce03840138335163a25ea082c02b02ce04060018281061a33ba019c51d0abe2ea2014d485140a2f5c431402780662ba413b8003004e0d0404380330d0a18a4140802b0db20cdc014885907e62d7450985d9020100a619b8027006619cc1dd86d90d9e000c1a080870d0a18a4390802305c20a0401582850b36100444281110052040645c80e101ce250c5f4831280532c945378ac9142e278c58a841900522f1457d40338502000c0198a0f06820a0400182150446125427e4033804e18a43158033001a1bfc0018341050204f408080231eee1bfc0a6856305b100ce01386290e42000c1a0828101c2039c09e803303d61ac44f781011eee43648ef41018e421a5c240814f09fa0852019c64d1eee086410a40278006009c1408a0f02021b44001802705c20a04019810482031c8401382e10502000c142917d0d26128c7bb865f246200dc42e4027850200ac001802702c6103c1a08087066e086431c894d0c9a05744318101140a3d0c78f83e91d05057619b8003010e103c140893510c604042258a0502b9058e013828110c62c941408027082a0d040018219129a218c1428b2d0e36281431c864d010e00ac13d893505b612045308163140109ee390884f07e650c438081df0b361ae210cc863044504061408003050a284c536886306fa2cec0808b0e804f000c1a0821505020d044a680270e42230c5678b711656400c5394027804e2d8a0aec02b1275009e1a08281000608544a68721290a021c140894d0c7219342bc83e100560384073893b0b3608640ac8137058e05440138fcf19aa0fa49a240278502000c1428abf13e62bb4571815d004d086604c83da842b021ca42800683a32b0c2548088829f0d04111413ba24220e46e8412b89ce381a06ece351c4e03746e840c388322bda060c9db1f1e20ec41e88150f7a4c948f78b2a814f431c6d68a3d065500ae015804901c20862019c0bf10d900ae13b80c30056029c574868b00660a140e880030502030418980e5081e124c076c0e701c20a141ee8b1d1281030e05380c100560a1429a83dd018602fc2c386870cea0e3a061c0a7018214d407380e1005600cc2078003094603b49c18159029e030a053c0e701c200ac019840f0006029c916813b0022128c06180ed8aca054465d81588187039413d40c1850200ac2408a26805703b414080c10a26085401980ed0502000c0608b950186276c1e991b9002a32b405f856d05c20fc4142896f0f862b5c5b985b5005607f49e08b4a818303b41408003062604ac01980c1071603b42078285057e0c0433f82770e050afe095803307e2103c0728003004627d420c8b9a825700cc076800302560a0431c840f01c2039c15f8418825703b414086390182012409588d7058a2fba15fd0c913ea054449740c18812111c019909b01da48b41f883eb081e30c428a85110502000c31c864d08ce132c3e18c01057e0864060910288cf43244fa8cb726dd111e076828105c233ba204cae901d90ca6500886314390b6e05f852882570b6c076c281000600cc0768089081e04ac4cf8418825703b4019840f025609dc5958003143a08341ac87b322162a745b58a5d15f904ae07680890066103c095832909220a1456b8b7315f6443c5b44329825600cc2078003050a09dc50f8a1513f6443c4f0412b81da000c50093cb011103b65e0803307e20fac2078285133e03b4140812b0a921d1c2bf81ed03ca07d409e93b709a20ca402481ff0ed50ca68dc812b81ca00cc1f88a7c820b255c7bb40c38a920a14019858307a60fc49a888ff114a0d042934033a8fa04ac1948003020a0a040728313198a00cc618852909de0b8406184091ac2139c6088e068813000c243840911f9030e00184150186041414080330626039c22384190255111e0a8846704ee2fa2095c10500060a04662803301ca0c4c170841501862bdc16582c501ce23140ab88d7009207040954409800607f4431828513b6111c2048b84888f0a142d1886317090ca6574810480673314082848128fa46dc0738003082a030c1c6828101ca0c4c01982db1c0e0b1424942db85020b840ab4033944a333400a851509464a540198442820b3314072800305b60ca408284a28653382413b84c685b70394662800305b60ca4561827705810b6e66282db01da0222082d47d071a10540618cc5000643640a89295020a182c255844310da102c26285f8886f065409e9046886b04f434b421b8436105e0008ed2838701240e143f98eca4d221fbc0490ec90666077808d033236fa1f1c8af23c10f5e81082551c6d0f561f48fd2879f0f3c1ea40699b92401c1e18a3307c217a41eb806904ee169c1f1406987c237241eb83c3200e105c516806907c7347470543d781ce10721e1c5e918910cb615882a91e050cae3748d46861b320c65242a782ee01140be817f002e18fc201802c85372c0418a8228840f33541a888d683ff18943e1413d98ee17a409e41a79446286c2f98a0082d7069c37041699cca38446ec413d8cf6151c2c184370d9e361a081c211040e264a07ecb8722ea2cba06ec29b1c1d00e606e8cc5007203f409e867b0cde040c5ae413d8a8e22fa07ec0dd1c6a331471383e31c6203f471541039c4e022416184471c6238b496684b909e610da06ec1031c6a04f46e883e101b9) (q (ReplayFast.packedGroup 6 0x3b8417080288137059c346816706363d82036c7010b8209f413685eb00da223c04d84a1252a0c5204dc701111e0fb433c890b0136243425e9181266e44c2036c26d0b8209f403690b9014e026c0ba82cb0625026e48586790e024db432d84c10135029e250839f062901b638085c100da15a403383ad08de4604206852c813724d44a284e080d300ac01491af00d6095404d80ab02ce077c06080bf01860b346b080a704de06c40a484bb10860da403492ce8187030405f81671062511c137801d014e25bc33b8319037a0a6a060c55f0bce178405382cd0cee150a055c06b04aa026c2f4806b04aa026c0ef80ab0d120f3205fc689230600dc1b140ab847e01b448b8637222202e403582550136059c0ef81eb112212e40559489061e138401b91828157081c13b935e80d702ac7228deb08ae38f2015c02906361bc404d91af0056444431b820704e22b4c2bb8da715a100ae014831b235e018448b86f110ce01ac01585eb014f059c0ef85f503d612e421e402b863600ac04dcc3f06a23f32015c061122e0c6c0b381df10ce00ac95f916504da147421e84bb120e471a035c1671432081a015c31b03be09c46b08ad3046215dc0f5836b150d00a6115824700d600a4015809b014e1bc49f940a78456091c015809b0492029c3788f20814f115c3788c3e813738f49f28e8e80570924123831b148a3902014c06b0456224c1148dd50ca200a40158acd0bc2179c04080a680d70924123822b01360d440358c3f06360d3c772406b948a17a403580ab86a2375a053c96f0cba11ac39e409b805219447f28c7709f20a14392889901021c242f0896e80531944014825100d6026c1228e0108b2378a04dc251010b091470640298ca23f9404d8291000e08a40158029010a02041d0409b8b0e1942015c00701ca00a656684591a1d009e01e921c8043227425140138502000c5eb801300d2120414089cd00d2120413b80270502000c14284c90eae18d42da85a314764fba009c09b04ee039c07080130042063407981c102a2237a010c01301c2063407982810006026c01492311eee01a400991b3005611b4010813d15461daa014c09b081e01a413b80270502000c14280288027026c207806904ee009c1408003050a029c0098029880a0c4c0768bc48027004c01480ab014e0082055c069004e0a1463b8291189202fc35e8698814f0a0401380290686004c04d840f00d209dc073802b00060a1460888a7014e0c4c7bb84a511be001c394867d038a24dc67740a78136103c034827701ce0384013828521b20e7c20286128053004c04d840f00d209dc0138285066a029c0d68325015600a486c839f080a180a014c3350502000c1898f770052001a055c335014e0c94140800301ca00ac863809b07c2009c06882d9178a0c4c0b540a78502000c072802b218e026c1f0827701ce038401380d102b205441898f7711be05aa009c0e50056012c04d80e701c2009c14088a500260d0c0d9827f0155026e0a0806981ce038404d80c1035605640018281014e0c4c0a8827700a201a409e80e50185029e0538069027a09dc01580e500062efc04482c1090e4e7c12a8bba814f026c0db8069027a00ac07280d107c210dc5df80a68183030413b80ff00d204f407282c081ff0304140800317ae0482060c0c1081e026c0348277004e0a1419a8d87100a17341a240c1850227c417080690c1e09dc1408003050a030443180ff02022a1c5258f1d1791040643185a3020204944f241018ae608343da93e9105e1b9c81f40ff804e2e22060c281004e2cc4034860f04ee009c1408003050a03045aa8a0d16b21a84443820f256903062d1870f0202030454a80ff16a5030610780c082031c3c50489df01ff1a842da88330d8503067788b74813701a409e827701ce038401382810056039400180c10686026c35d8973053a25c49cc82c71c11026e5eb8017005203fc8d984e30096001c1f6809b062503fe53e80511c0d03061408027068601a409e80e701c203940018159064a030414080270686039c07081590366065c00189db00d2183c13b8c1117ae147c0d38029020203fc329831908f90406034813d01ca000c08091b3173504060938f3a81ff07f447e916d09150306704831d062619cc16f4069820a000c1408101062601a44a68cc70e16030407f810904ee039c0708027182201446b08159032e03cc19481f1026e2cac5c4916d14e504de9ab88d2820b03941408101129a000c189864d00d230c407f80e701c2009c08281ed058e1dc40e68e06820b05640798f2d05bd0406001828100d203040ed808881830b8434a8a0e80d309dc1408003050a161c080806905c23ddc16c864d07dd01a614080e504ee0404060814b0c72039c1428587045e0a4401584370ada03440348ad1159e2ae422f8a8280d30f146c985e500d22fd40468d9081830a1407f856d021209dc07080270502000c0828757140e3edc38790fd107a03043de80f3266a04dc0d2410580061062080c285052203fc07380e1000618c44f7832502b205441638bbf024103fe082827701ce0384140802b00060a1408080ff045205347bb82e70522250a07fc02b0202077c07f8104829b1a54507822881ff0394015804b01c2039c07f8277004e0a040018313029a0d0c5f489451286323c295809a829b) (ReplayFast.packedGroup 6 0x3eda067cb731716033c5c2848f0006270c44091750d462cb41988b18819f2e2c50f8309143e4cfc06384ab0111031e1708b8506c2218c59640c380261072051c12114e9001604683e90a7a0014521408188d2392c25184bb123100fe040803f04b617a459b4081807e0f8420a82851e7a0204803840321a637245ee84cd0bd60af40a28944810300fc1f0801b066a1334142808104f213ac900851d12b1020626682850146051404082dc81470a0c580403f850a020401f8335018500fe01f84cd0bd209e427586a8807f00fc2668217018a028c06382831602051486c88f4818f0cd414280810187133414f82a5028a0b7428e80610745028e14280810e4a17a419a80a3148e050a051c01b099a0a14206803f0146434c0618279019e133406285e9038a09e441084eb103e25dc292845513b1028e00d84d7050a020426685e901a21fd421f8725081a030c19a90d3018a052c5239173038a09e4067882105e60a0c3a2403f899a03140db82850b9e028c040813702e6040409a84db09ae103406387250bd20cd406183ed0296291c6c3803f208e24a412e888b131e0e920a5c0810a6a050e43685fa818f13340b982850102085c0628301015614d49d086e50546031c28e86050e7504d60518101026e0a1404090d304b610342668217018a005c19a83410dea03b41f988eb060e0f7c29182a50a6a161488d4101826e120426680c5020204d412d8dd5028104d626681370902050426b8101018a0cd4142808104b61034449843f0886127c439851d18a245943284101899a0314038813709020d0419a828302e60a14040860f25ba05045238301093e097413c840d026a135c080414195c613f41418abc826f0a1404090d3099a0314003821702a606dc00b846103ce063c04488fb073221e43568d19008e2dfc26b87250bd20cd434a891b21be411c4bb82d703f62422051c4cd042e031400d812f08c2079c051412f8506187a080c12f026e13f408089ae826f2cac09b89ad185504de55492930c6904be0978b2b05d62c2c4d38623161104be0809175135d040610984fb10261d4c87c80db01660db2072cb2f02022e1a068c4cd239210343ac849f1bcd028e41088c109120222017cff90faa3e8200dc5e924b610542668143003605cc0c2802f09be028c1e88a2c81470a1439285ef0036050c01784df09ce1abc2c280a303d500be266801b02861c9420a834125d22084201802f0d22028e2a68d5e805f105414284cd0036050c1a092e9005e2084066840302fe0cd40978b5d093e17bc2c28891050a020452384eb208e06dc2e7842b0d4e48f4072824901a1006e0a1812f099a1c9414285ef082a1d6434a91c9026e079c20581410036085c48d80a31a362d7421582d6826f1a5468280c5248a04da0a1c72502861d64326915302930af43544143825e13345ae849f02fe1c9414285ef010225bc09a82530bf904be2668725082a04bc42c84030286208404c86f90c9a0af45b341438e4a050a097c725025e050e3ac91530c9a0af459b412f899a10540b981850286155c20a840307fe1554516812f06824ba20a1c41704a6401a0a0c4df096e04de8a98725004a1a5400b84df0b8620d417d41359baa4c5c2b5413385062cf2093c049026504969128b8482432e2c14089c3067a2e343868205065e2c64568884516e5043e1978b18820f066c351871109064c8c28092731022203440787f30f4e441c954919f051611448b98645156502d6a12821105c24b2c3da882f0f6e212c4988acf1da218ec20880b50d3e1a742998b170ae215dc40d882704aa16a4146833514e504164d7923104562c8c4cf8d1309021e5440a8d948203484453b40ff818a391a076c0c525a9039e6308b5c8197114c24e40bf801e05e40bd80be8183500c294400f801e0c44065917300061074076841a801f01f400780bf195a05fc53e40bfa6aa01242c6400f8182000c20e83eb0836032c05f800f25ba039a007c49f001e21940c585391c11003e0658003083610741f580bf2172102c2e3800f00124b7428c8e08801f01f4001841d07d6106c06580bf08161bec24f8017001e039c306917109a2189205fc49f00fa005c446804707264b7496981070a2a02fa065c3f7019503b61f58e7c81970a2c03e80cb01da496407f833305c20c445829011066a3e6c3e18b7316e248949dc9129168e04d457a40ffa4b228e2076c0ed0a961512076c5c907d6000c20d80ed06220c3c73e40ed81961724001841b01ce0fac24f818b22e203b44ee85df0815007e00f800681db000c20d814310da102c1d7851d0851003e2e480030836039c8b8849f0a2215241c5800f10da0f2c28440e787d6127c0c4839325a621b4288840b00c60eba065c0030836032c06681f5140623740c5407d8186039c07683f100fa05d433c852d027e105203ec0170186039c03e80ed288630c4a348e4d0e4a0fc48598e5500220054470896f0dda372c12a82471f0d01f6339867f0a9611fc2d288051b0e01f2076c3f10b91039e00183f10bdd03962c8898f051e038608782ab075103467488f8504d63d4a061d4430006393451283f12592004420e85ef0e4a075470440c183224b4c16440bf9226132a055cb7f09420222053ce571bde095c5a082331125026e00982888053059c13c80290466369c04d93ce8053))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc9bb40cf84464ee406781c885770d9c1c741f186ce0a920a1c4210285071e0bd8365038e07c2152c26f05a1025604a8e968547503c95142a183b2499a14fc7270869082e325820a853b035c15d429b853e108c150428f9e8e0924774428d944601dc0d2428985fe15dc06986eb17650a164a4814b01060fa41558f1e82973a6c1558e82820709bc04d40cf8422052a000c00120f1004e00980ce80ab004c0814017802e0152140c0131a1909fe00982f880f3005c03c41c98026072213ec013269909ee0098412849b004c1264277802648e212ec0131d7109460098642849f004c297424b802e1b3211fc0170d9508c60098af0845f004c4b342298026434a016c017005907e600b81f8844b004c480422380260bc200cc0170031088600993428433005c3f64215802e1d82107c0130a15083600993868417005c9b24203802e181a0fec0170771046600b811883eb004c43741f38026106a0f8c0130441079e009899883b7004c4d141d58026265a0e0c013134106f600989a88367004c4ca41ad802626fa0d3c013135d069600989c6832f004c4c1418d802626920c5c013137905d600989c082d7004c4d84165802626e20b1c0131395057600989c4829f004c4c5414d802626320a5c0131321050e00989b28277004c4dd4139802626d204ac0951d4504de15b8ffa806f217409e8036824b14f409d40859c1204f49f080851c6d048e196892882432e2459585f3170503ee07d80450e2a0b8a087c453179d041e392875922a609e41ca4105a0460ab47e340d7a1e2148488140b580da143a051cd4d015501b614180a305c2035c6d1864d00da004c4d78b2b016a280410585e9068201dc13c875916622a44240871101662f6a06bc0a305c201b42e78013026e0a0c48789af165629840e48d4d0c9a45cc0828143101a127c3ff8b25164e110406b8b310b6e474c58686c51651035e2f488d90b7616f2051c06d01ae0a0c05183411661028e06b828300da041c5008137061e2cbc00980a3135d041e03680d70506004c4d780c7165601dc1a08b31020e036c3a9881306922c92083c013021e26ba06bc28300da004c5958a61039202d406b87531026041438b8122820b19341878143090213ea06bc0b5002601b40e48b2b02422c8c09280d70c9a336c0a1822b090213ec406910b0271035e090812500da29840098b2b1646072406b8717165e052c0828106829701b45308123101a442c408884b165e4e2c593863d049604e66898106824b01b453080131656048459181c901ae02d41878717165e2ae413c8a91024620348858d13049e23545924123973a4612090c06d14c2004c59589af081a2c8404f9377021f02cc083c2791521035e00980d7135d02d6009806d039229844d78a0100ee02d406bc0d721f22c842068b22816b01b45008a611656004c4d787510ebe2ae49e5816480db004c1ab922502720b8403680b50406270450e80770c5a053a05ac139061e489400989c1170e041c05a8b88820f04e41879225159e2dc4391922500da004c4e08211170e04e41708a7303e61eec3aa814f06ae1c5c174861b02462dec5c186570d5e09540f586690b7e12040908b6a80db04e417092250026049418780c5170e2b3c4e0821125961eec3d987b10f4e041c2df840d021e2e243918339162e2dc41748b7b0cae07ac3578b8321da4d9c145841f1caa2f148a78aa1077601b2087c30f170e004c08789c0820f004c912812513820d5c09c830f0e2e2e1c0a282e116d61fac03886f30902041c087c6bf016b02d45b8410786ae1c5c5c4810f020d049691280131382287403b813905c20d045c48125252504e6912814b0e3204e409b80131382287436481258166049209cc357029619646a6871902724894009814d240a483c4e0822b0516084496587b322161e9c539815d16d6344c092415d842216fc2068b63013e279c0ec930b17121c8c27481eb162e1a6c190414fa1f229cc5b580d7081a2d8a0a5d2250026270409c92250422052c09b8b87143a0d0418180770bd22e2494987590e26077438f414b827248940a5814da44a2b3c1ab89110449052e5c38acf02860bdc539814b0da62dc20a5d20f0e4a48140bd85e90d2209e45db8e15064a25fc57941438e4a522a09bc145026d04e61ab864d1a9a195c0554137807e1dba09ac2e110c504861ab8d4d04220d74090812584f22a72090c7b322161eec3f2921328820e5c6b08afc821f08441ab8d4d06ba1ecc88587bb0fca13f45b58d4d04f21d5c90994411a260e5c57e822b24620cdc45a410786ae35345bf84fd170e2dec5b882e902ad040608082f715a904064318b88819f0d6c1ac82111389031e1098b2a81472cac40b8b248007033c5c281210006270c10980a3018e2dcc068810116fa29d419e8b8d020e043a090c121170a031c50f813502722dcc19f833115a204945c6413582422dcc5c28a1f09224f52090c12115a20bf450f412594162c62090cb850242033c080cb7300060d045c6833516321a8c4e1821302024ec45684121970a033c56880a316e629d400189c30426045c1728aff22e60cf4197828b171a1eb458c40d1843a127c0684101843a028c0638b730902120c5be80d18c961542067c1251659028e5b98b8b01462cb49f58b848147028c5b98b8b170a123c0678b8d067e) (ReplayFast.packedGroup 6 0xdbc755900705de0e1430482690f820cac2b785cf013642d485b881b238e08748a480950bda13ac18f83f5049d00ee0218ea91d2e00ec75585930186173c03685eb0c1209546e2800b04522f7415e403b9d520954017c3eb07da0f84017800300760fd41ff9047002a010c1c287cb0e9a1f0485a901b1d4e3ffc39680eb1f4900ee0f9802f87da1aa4005806d04f24afa016c6f10015005600586f1007a002c7fc8c7f1fee00b4750803b005e001c0dd8fa1011a164c00a80591b7e09a403f8fbd01de0aac8dd87790f021df485b874b1052022c7f79007264e0f04868809706e6016c6d9408b9fe23fd40aa84b71fda0dc42a987391036016c2f88f691ff64afc62a941280ff00f47fc8ea1002a3fc401780071f42164c02c8eb1063e43ca02ccff11fea1e3485a87dd0ef246ec1558fbd2742202c25680dc802b00f40058ff9005a06dc750802f000e3e840468ff5037206ec01d8d0306ea03c403f83e107da3fbc4bb822b012e46ec09b82ab0db23ef400a831f04ca27dc646878d07ea022c87c873926ba1d3c7f68059077d005630092c10686291c00a8bf706aa0b5204bc08d0ef21e0485a90b70e9636fc1e080a50b7211d4429407fa38e06dc0038ff502a645046b58ffa805f00f4005843b12ed00b601e8ea1007a002c7fa803b1ff2025c7d08593005a0f8401782ed063e09a408c8976805b07340e5804500fe25dc030877702ee18fc153802d04da08ba03fd00700fe29b204bcc7f000e035c01d8fa101c6105406183f5007e133413c82191ad6054c0b98185006208a404b8ffb023628b40ac855527fe0f4447b40e39ff20f841f6826b0432173c1fa81f281af001c01d8ff918fe3fdc07487df105a047c1f083ed1fde16444db80d7258e16ac12486a10e961e048dd88070556454442b8fa1005e038c17640e9800e00ec3ae878f0f0646ec09b82ab1f7a3e84997831f21e6291c16b80e917ee054c08e411f800e00ec7fc8c7f1fee3e842c9841507ea08640aa811f1fda1f5c3e783710aa61e3c3c1881d265e46ec149831f026e3ef40188a4684333fe47f7900707824304619411f882a0fd47fb81551fda154c04487bf073a3da422d845d15963fc400a8c8e81bb035c7f7403d84b6002a01cc2b7000d002e71a800b0072389c9648e308017374401d853f0072389c71b803d000e112440387790f021df485b874b105203747198e091c1e449c1348e3101720fc471485530866002a06ec0391c4e510c718403d8072389c0248e371ba214fc656803d1c6638244f6877907f2386470785f10b26449c13480b9258638a2005ce2d0016139471540d787ce167201ec3f902cd00e671a837f01ae38dc01c803d1c11035e6e88e0f0b26389c29e8bbb0c1e38c406b800701ba114c7a88089007a085427c8dff04d2026c1b3833b065e2b7c3cb90f11c32059c2f885f70ef2047c67f8e2881bb035c7078e271ba2023442a914501ba0f543e0819b216a36fc059838881af2eec94c8e26807b2eec6e8803d01ad08566df91270f1a42d43e488270702187459f403d8456389c01e853d070a1f043e590b50e9a383c075cdbf1266216c05980eb040a352206bcbbb1ba2389c707803d0a7a0234874826b1b9a37ec41381b7022e42d40038dbf04ca021c8788269063e035c11d420f89ce29f2106ce4f1bb20f9c7324203801a1a520fdc09f054221420f6cd37264a1bac14a41e5801a197a0e7c481067a289a020c1f301860fac85c400d827a00340f982150b7a0854006862b0e421b3c49181eb04321cc41e480c2801b0104314862b07ca15ec0068c851246041e08384f8808318a431583e50b79003600685bd0c5618a410183e503e5003602081cf008218a431583e5001a280c8e341e38306003a020c13d00821b64314862b055e195432691650d51073e09e908a8287050c09c41c583c607b40f7818f0c4e450a0d6c28304fd06a64a283f282eb085c9c940df828a0b72063c211018d034618880d080732e5401c4097812e037a028c1e500a101fe062807e8193032473941679b3217920a0ca9918a1046611f8776814f06b45b888971649012e0628bb4805302d40a081c5042e00a4483820f04f204fc1064029818a0d840a0807d0e4a071410b802909ae105409f85bf0cb6233c3fe84150b7e0b844f88cef02ce1a0c49184bd043500a62f481410682031419a807d00521a1437985e30096092c51083cf023100a60a08217061e0d040628361066a09e439285ff00fa0b8426e840d014e481c13e849f087e00a424989d0814f1c940a080c506c20cd413c807d061e071417082170cb6233c3478625014e07ec28f414184f205020a5c5eb060905060a0830f016905060a0831b01da0d042f481a90a1e1c943b18e06828303b41a081a906c20b840a0873f061e09e4038814b085a496c20681cf02ea2ae20e7c7f5081a10940bac863171205d45549292829706a42f480c5042e073c0a0872504f21cfc076830f06821d8c118836105c206dc2f182c1146e052c51080788297052c40281de8297162c3278725058e192c2cd8859208e173c0a58949179e09ac52042c7850a18ba160c72505c210341f991cb11d6166c491864b03be2e020a0c5eb01da0314232821706c20c540d4827917d20d04170830116fe07fc0a088d70bc612ba0d4c0c503510afe06281908393)) (q (ReplayFast.packedGroup 6 0x3a6000827a81cf000412640dd800209da06bc0012719030e0008478816b000433040a380023dc2050c0010799026e0008cf081330004148408b8002088203cc001110d01b600081f280cb0004394405980020592028c00114d100be0008b5a8053000404d402580020a02008c0c3000300a413c802f002212ac01780010022194c1418024805f00a4141801100b20c042f4805100b200bc240801100ca3534045861707ad0196032815680b309e42f5805100b200bc240800100220cdc0368b011cc62ad414d81c70d9e14d40ab406d805e09e419b8001017200442c040658022016a02cc01100b207340ba40518bd600040188a3f04f21b52017c28304f20004329801101450006000802909f100b601783f2800301c40148051005a0002028c28300223532000c6a700e200041f085cf002a010c2e988b2807f076c0e0814f0646079a014c0110169009650781d080230a0c0128011007e0d042f4872500521dbc5cb8e08804b004439285e900da09e401f8341062638241db8d870479004613c8011004a17a42f1872500f20edc33c805100da08ec1898065030e398c545407980220094392800d0d0a01b44bf823c802300942f485e300da004403c8e0912163824170848102ae49a435b849280f3004401285e90bc61c948e380310636127c66d896f1226026403c86c507f625ec2674099839e23bc04c407989c21aa2008c0250bc617a400887250002003434285850ce23824133822914a616140068376804b00942f480a1020e19cc006860f0bc61c941a190c501b901367cd936a804b17a4392868f0c8e009434a82e128d230c42f1807919de000402683ed0b3d028601285e9238e035c34a82e102fa028206bc0010bd2178c06b83ed0062471c39280e71a0a454c074896f038a134a074c00d09c1039e00680d704e200c49cc897a81af08a401285e90bc60044392800107e6013c06b80e706ee238a073c5071246052206bd1c7004a17a401887250b9e1a546188cc70d1e01e4170817d057a24ac2c58069234a3dec564834b289a043c466404f801a013a012c5e90e4a00041f8802501ae03a4073868e81d3009400083f100221744307800d068647c406ec2e1019e048404588631722298206bc5e90bc6237401291c7030608a4216804704160174392817d02e20b8400083f10022174406b8c310db60d0c8f881ff19dd035e0068673151500962f485e300221744392869522a616942a580251309016601f80588133080c006877302fe19c429a401d8fd23b9200dd3530e090046206800181ae0d8406b80e9000251f400d80990bd2004410d400181ae02d400e801101ba01f43928001090217a434780d701cf381c13c823281bb17a400d821a803b10542f1801101ae0004240801b00520374903840b003a039c28784890cae052c4be85e904f20ec2073c5eb000212042f4807d1862126c703401d8036178c000848100220374903840b0bd617a42a680e728d21a3c16986470039039e06b80290bc617ac1b080010902143c24489d31526195c2fa8bff03f20bd41a140dd81ae17ac06e80b50bd2153400084810036357c34740dd81ae05b40bc8001090221ea000c0d7016a035c000867901ba006c20a85e30296039c014813f0816196c1c6822d10b1039e07380d701d301b4189400181ba17a400d80010022095410640e786c2035a071c19b12f1035e00d801109f210540368ed6803717a413c85eb01ae004427c80e300da006a071c0d7002229f206ec2831159035e03680d70bd202d4141827900220c4c263807d1c0d035e04c85e9082a16fc05a8725050609e4170801100da0c4c014851f01ae006c3768e6f02560fa4392800d066e4fcc36082ad0105035e2f48011014b04a412a8f7481330a0c4f840638ace480200ec01d01cd00ee12e812880372ad46d7823a802301c4114803f00c6011c0088099003600548038dc9005a2f7401d83e900da1a9c2f582bc80370a0c008801b1a99026604c8011003602941418b20814b12248ba8b62813300fc008801b00c601148e38071028e026406b818f043a02944318b2081af04bc04cc011003604ca04bc2c3002900468e38229007e018c02280470636105404b801101320d8406e409983061c9409f890718e202643fa86470ce6074c5ae4011882a16fc8e38361063600fc031801101ae038c392813f0bd20b4c8e481eb120e003443a40e386c2025c06ec2e100e20374052cb2102c6029405988e681bb0d8404b81351641035e8e38361012e2c8420a85bf05c201c420580ad027e0294143818a814b2e943338162812f00fc0318047012e17a420b85eb008a24ec20a806d04923b5c05a85bf238e060c1b082e1027e12bc28f82ab18f902860348cee812f471c20a8403120e01b411485bf007e00c42f588ef012e0d84170803f00c6011c02282850a3d025e25f85170369025605880da80c717a414190d700c2018c8598b3713e1018e86b841500c601742f591c7120e026404a86730169025620a85bf21ae01742f591c7030612bc0318907013205f41b0831b05c242cc1148031012e139c04a81df050a2d7204bd17d066e028204ac4e703be2742031c5bf00c500fe8e38029007d022e0808b3080ff27d44fc405b95f22ae202cc02901fd00f6750803b916200ec74b8ea30b32010c754853706fe) (q (ReplayFast.packedGroup 6 0xf5c053861b01f9025603c805b02fe06044b18d4d07ad016e06290f104ea016c11d408f89fe1a1c878944703621d0a03cc0d3030205fc01f8029067a06b4080861d010901d6203938080e703140bd8b1080b705141858275065e0a7202cc0c9056e37da00fc1a3003d01462d98dac806b2c9459581a7013600bc01a80510006120c8df880d0ffe016c02c810114c22c9c22290f680b72cac0d3809b005e014400191bf101a1ffc24193cd066a016c9b38b0c80b7107c7cd8b2680a3000c0288b2100b601640768b2880b72cac01a80ff1656069c01a91bf101e204c4178753106e2c94530821300f200fc09587f103b21da412a80da80b300bc9e68b2a80a32cac01a80ff1656069c109805a806b2cac1a08035029a0cdc01f81bd0336016438d811b02d500d604d8341165600d40018a610e3601440fd8b2080a3003439088c3066e2d2401f80e3023500d61a08b2b019e2c9401f8003237e203c883858914c100be0178341019e2cac01a8059029a4c9419b880f007e06f488388a102d500d60178341019e02545958035011e014427d880f220e00fc2c48b2480a3014445592a30546072419b880d00ea01cc52f8a650f4e1ffc9b3920b084e123204ac02f068229840178b2b068200d405780b10166076406784fb037e2034407809d0f4e1ffc8838341019e0cdc01f810b121e2c3439c92090dee482a01ac02f01360d040678b2b006a00343908b2911862c84047c4fb10261d4c06c809f14c100d604d802f0682033c59581d91652003439088c3164213ec407910725762982017c117165601e401a80cf022a14044098753101a1f8404d8121005e247c535812f16ae2d340998a11011e2d447cd87f527420e5c8b983fd0c6e346c5a2408f90261d4c04a8837101a1ffc2e284b102521da435285970aea15bc04787748243045459486a1165601e401a80cf0a02203c4178120826701dc3109250822f2cac03c8035019e0454280880f220e20343ff809b027604e40a690f7033a107c0b581431f3617740cb4035836e045459580790136069c001890f018e03fc59486a1002201b408b85a1006a069c00192a3101a1ffc06381c91686076403b919b1402107c19a8f9b161a2c941cd8b26806b0fd41f092a310261d4c04a8133096a34f43ef874d006a4b1a099c1d90342067c15180750e65045e0d38b2b018e29ea08acb2b022a069c03b8a01022e0044076c4d701d9045e1098079000614049178813106e203c4179107101a1e9c408879d01fe243c039807514c204cc5868973007e0a2c59287f10c3a045c3b48257057104ce441919f06464aa40cc877e825f01e4017813b152e3a1c9514115825e2984008806d034e2cac03c82130a02204c3a984d701da471c01481ab01b6077405688110fe61d7c2e591ff06a6107c1cb846314022c9c2428469022904be0d38223165601e428088130ea6036c0ec8b25025701e408d803e82432c943f8803e811f10848df88130ea6025441b880d0ffe1f8438d90f9249a0f8c1da8ab700ea023c09585c50966067c399409b96562cbc0d38213007e0bfc04d8003173a07b208ac02904d205a2086c06d0c920042082c4ed020900e60d180392045034e68d806c81a314d401f405ba5e61b9c8b5405787c2004201fcac9146e015c01f833b04ea293202bc269005200fc02b833b029d015e0018acf0e3648ea01fca37067a2b3c0698003041244a438d922f02422b3c02d8ad301a628dc10480032252203c4179107101a1e9c88588110fe606dc0fa81db007e079c0cd86a3254e1dfc8cf86c722a20a2c112810d022a115c8b980d111e207541288057069904861978a3681a72a0c069827515722b3c1048003225220643de90e3157242bc0ed40d3867a2b3c1048003225220643de91e715710256039809480b72b3c10480032252204c41b805b27d60ecc0908ab880b72b3c10480032252016c1f08acf091e20643de8813106e000c6b885770bae034c55c86630b6216bc30a86110c321cdc19e88ec80b72b3c247812f157213f402d812f867a2b3c2478133026a04bc55c413589fa2b3a099c12f00b7196402d412f836e2b3c2738209000644a4409883704ea04bc1d98a88825f196418080030c2a31dc2bb90808257163c35086a50e6d04a621081d6824309d40d9411f9a36009208ecd1b0051046e08b8dba820716d499e40ef9d56001c0388015180a1f2c3c187c1216a201c9258fa90d4e0324091808d01de0c7c197810304bd03be0118ca7148e0b3c5fb80ef08620d0a08ccf6f05623b9a089c87d1e41043e0628938820f08448f58358820709a40144101971203fe07f828d01fe288c00181a50426040499282a3102207743af816116ee044c56a410199ba03fe07f8481140e03fc0808a79034a084c0018481264a203c8838b77065e2c6c8978ad482030cec07f848113f903fe0d280ff00e2000c43b8a9f020e040458140ff820603fc17083111ec903fe001810716061c6c15f819114f2042407f832f13122c6a083c103020e48945984107861e193414f88da82072e3c38381a500062e3c10981030aee07b2081cb8f05fe2b52080c27501ff21ac59840f18aee0572077c217018a063a000c00103c503ae0008102808300040204037800200da001c0010005030600080c0817f000405f400f8002003a02ac00100a9) (ReplayFast.packedGroup 6 0x44c371802c806303ac2868a57121500b67c082b71dbd00ae0008deb056e3912013c001007e11240d1800700720adc09b8ead1a3e001c12a80051f5500860008050803719b4006890280330adc5b740158c6624fa000c6f1003600a4000843b01a5000601f8021005600b40448071002a010c0008031003600a41348035238e054c003809708c20adc1558019006600ec0878dc9054a009c1c0870b0f6e1f1c001884b0ff6218c0234019807e0084015800705560adc038802d012e0054018801b005209a4019803b054a1b5c00c403b82463e643d78e9880330084018802b00e200540168097007e001c15b82ab003600cc030822b0112010c0148035238e054c42682a5031e006438582010076009c09687b70f76000c08080ef0f8e212c40a85a30ff644a4023403391621a9c227844d00660e44523402d805600c4010801b0002471c0bf8007007e0adc155802d089e11349cc802319b60c02016c17f02e600a4038806110ce09b45658821008a015c240802d13990116014826d0456120401a894512ea13f401d80a311c216143908cbf01a100ae00d803505ee00fa010c0210036471c02280210036471c000850d00a604740154053804200c452383370601011e1c184970aee18f4332402b82fa0b84015808a808b00a41389383120e00f6066806c804300fc00d8029238e05c40be82e1000201c4010803d027a01540709419015a011c01a802900a609a4083804480ab471c0c1818902fa008492c803f007a01840c9830080a7304c02a82490d55011e1478ce91fcd01166df878d0e961f24499912101060aac9f8403da38e060c0c4817d24b2089c00d802904d2000461e82e1006a00ac66a8fcf070e22243e08593216a36fc131809100e202d406b8003195603540784021807e089c00d802904d200048e3817d187a0624170803502a601c418a8659004200ac66a8fcf11ae22242c98003070e1c7499a87c10f8e1edc85a87fb0f4236fc1308263093202449bf80d50319008600d8315001a27a400d811d00d9006e1b08031007e471c00d856d0492094c0fb8007056e0aac010803d00a63dca01ed1c7004200c401e913322c900f68e3827509d5006e0188229007e471c10e803d008a07f421d851b03de1d049c186f1008e091400d4047821201c400a805b1f8a40040d780fb201900f601f803d000e0adc15580471f8a04f4037404780621bc4810832f148d00f6018803f238e091415482b1034604f41b38ee71e02219c0f886d480370aa4276813d1ec5000601f800100e223cc004837f06c20054129824505660aa408c844f03863d8a000c04700120dfc8e38071006a435c479805f00ba00a41398269007a00540c1800100360c5202acf4d04923e7201ec2e105ee2d3c5b29127006500ee12c8785004f0d6499a8054804309d400b400f8676008413a803b00c600cc046803d06ca01c419e91c7001e005c8238b3712ee04040018a43004e1c3c102922f1ab64a1c57e403ba57e005c8e34021865e0cf4393827506ca38243a4820f0076350c00b802080c70d84458405b811200bc00340499dce091c6fa403d805200fc19e833b065e2a7454f8a4f0ece2a32019c8b304a609147aa4017828a005c397823519d600c40198063057500ce19780de802f00bc877823506761cd2004c13d002e31dc01986770d1200242a480c10091005e63b80330d12005c0048317195a15249698025213e030413984f5240e08e4189403398ee002465680d1276e1ad401981010e420cdc4ab86c08067000c00b8cad00124b4c0c8803d00b600cc500871d032e031c1af87b9106e1ed4417856d007e28743b48c0b142d016e65692d3089200fa01ecc77195a002401e86890a92030433b803f11ae012667e838e807b02240d1803e8067057c0ad40178012152409e80168013152484f8a45195a0024068851d0ab200cc193869918ed00ce2ad84730065005e1b08c770786005a01dc06d1c120f1c76b402f807600f4043802f094611c455d840700d900f601e80c521e200bc03a85610ad2157402484070755012625083a700d900f6008806d018a43c40178cff007600bc0408919018a05ec27b90f112ea01e4270948306ce02ea01dc03b021a00ba01dc02f009201b42038073038e03da017c05b010e016c017875b252203d49b6402f807e016c8e381b7011e00f404a8a450006431c0ca82e10902042419d834101ba00bc0808269266a1edc3dc879d106e00ec15c828b014a027412a8dcf0136385a04ed0c7032a3b5404d8fba8077000c8e390c70c3a3d3c01d809b1f720954709409b811a0bb452185930b2a09547214095807a023c04a8099007e0cd440481e0812b016c8e38341007a00fc080809500160f5c30e825c812b0cec5eb403d811e06dc02d813d226e0cec5eb91c70016411c6e4803d1b5a0954521808d1f4d023e02d91b280f30cdc26a92a080b705ec0b78181018a01e402d855f011e31da02dc07903020314878805b012a026c04e81e503d22364120409d813a09d41a1409da1e2090c39380288137060403c805b012a0314197833701360c9448c826d0051026e01f897b03c1025606290f1001a361c1209173176e0c9427f891880b7060403c80c521e2016c18083d90942090419b8c0e80b7000c03c817f030200fc240805b012a0cdc2508c0f1602)))) (q (q (ReplayFast.packedGroup 5 0x24d44a783430d7602f2015c00522e600b2011c023116e432400dc75b0035008e05f8f9b0037006c015400d801a01ea00ec03f002600940008031003a00cc01d833501ce03a403683f30e7e047c06685cb079222dc1658a2101e6008a01dc2e106c200940188013003a00cc01a8003266a1eec3d88005068625cc01cc10101d248941f98a7314fe2e0a019c0e9009d00761b0803505c200040098003266a1ee441b87b7109600fc18a831d0096007408080030512039200ecd61004a01b408f823703262dfc00e40318082009200ec0050002388412a801c805b18dc069401389020d8401a82e1005e00ac34280130006228c278402b807e008e00280010925007e6df8fa6803b001452d4015800a14d409e8014802f00142768cca800b008c00e803f000a0d8400f833b04ea0cbc049801724f5007600e80238c02001470f800d248100760158023003a00d4170800520220c5418980bf00fa1f0c4318b7080470014015803f052e00b4000800900660024011402b807e0014093801e804f43bc46f40238002012412a8ee2800f00044728e090172254c11d4005800a001c1b0802900464e0c45b803d0261008e003801d86c200a416280d2800f001401780f90002001c1b3832f04ea0cec5db880924f617ec00b851d0a2a030c47291031c11001e0028035000e2e7c318927b066e00bc01f800102821a5417b896307ad001e0148035000a00bc01f80f902120a2c003826d04de0a94167870b0dde03cc05b820106be1edc3ce801d12ae0bdc15c81010c3a33ba00ec035007e0bdc03283bd0155001e0148007027a31dc35a837a800f00047044005800a0d84003850d023e01b2003c00506c200a400e80070d6e248c2e5806c800f00141b0802904d200745ca802300020b1418786ed1cde22ec0468dbf0f1a1d2c3e491210002087c9f88003020204442d180a8800b007409e80010c024b04011860f000a0d940078275010a28bc5794005803a04f4000803f006a0cac0108001068e0bdc005800704aa407c0028fa6803b009c1b0802b007e00742b68a45005200d401c8269068e091c018850321d500c601885791ba639d477482151db100c615b8e951f2e00147ab401d8006009c1b0802b007e0b841458031007209540348247005200d499a87b70f42007440182c5222209b423b8afb24de2db200ec001003a0ad47734039800201ac0148269007500c6013802b007e0004016803104aa00e2018c00100ae00c4733403b8002016453888550f8242d46df8de5056e385a01cc04900670adc00e4031803a092494c8de2805700ac013402d86c200c2015c361007e00ac12a82470052) (ReplayFast.packedGroup 3 0x407a004c00d007e0024005c00104a609540054009801200549aa8016801b0d840068c770cb229145ca8009004a09a41f0803f0032004c012800d18ee0d8401a82e100064cd43dc88370e3a02641e1856d0bb616b414c801b06820cd407386bc80370d8401a82e1001a000c99a87bb0f62002401280e700da00e401b811e8033001400c8cd511123f3c1038579042a129c73b40138aba019c03a804d285203cc0158086801b004c1b08025000a0074033801b001a008c01588b700fe054406683ff021a06a44bd401b804a0074033801306c200d4170800500020c5418e807f21922f1432b804b0b96107c00d810d0142)) (q (ReplayFast.packedGroup 2 0x3064102810300ee066c351870f01961db2009c00509da3eac1568f98801f002c1138001218e0084195800f070a00d401487c105ee09a485a8012800f00fc0058015005e089c00090c718ee0084704832b0f160e143e090b5002e09d400c833b000d00660009143043a009a00bcc77005235341348013803e) (q (ReplayFast.packedGroup 1 0xf840028003044e002c00a8109005e001c32c800f027a13b40b3810508721acc1bc81250f821f2c3e387c5216a1d343fd8829002636fc6198933265e) (ReplayFast.packedGroup 0 0x1100020024863803f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31603 : (runProg 6 (evenMask 217) (s31603,get4 s31603 0) p31603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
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
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h46 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7657,(R u1 Z3 1)⟩,⟨Z758,(R (R Z5002 u36 36) u100 100),Z758,Z758⟩,⟨(R u104 Z2006 104),Z5998,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2947 113),Z6769,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4034 u112 112),(R Z7850 u46 46),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5420 u90 90),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2242,Z6131,Z2242,Z2242⟩,⟨Z3111,(R Z6896 u70 70),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z449 65),(R Z4456 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,(R (R Z5615 u36 36) u100 100),Z1410,Z1410⟩,⟨(R Z2479 u40 40),Z6448,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3258 127),Z7104,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z607,Z4740,Z607,Z607⟩,⟨(R Z1733 u36 36),(R (R Z5778 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2695 u84 84),Z6655,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3495,Z7361,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3773,Z7686,(R u65 Z27 65)⟩,⟨(R Z810 u112 112),(R (R Z5019 u36 36) u100 100),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2084,(R Z6023 u118 118),Z2084,Z2084⟩,⟨Z2987,Z6813,Z2987,Z2987⟩⟩,⟨⟨(R Z268 u22 22),(R Z4136 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1283 u90 90),(R Z5477 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6163 u118 118),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3127 63),(R Z6972 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z483,(R (R Z4554 u36 36) u100 100),Z483,Z483⟩,⟨(R Z1470 u30 30),(R (R Z5708 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2533 113),Z6490,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),Z7134,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4822 u90 90) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1788 u36 36),(R Z5807 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,(R Z6682 u118 118),Z2755,Z2755⟩,⟨Z3575,(R Z7424 u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R Z7763 u46 46),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z5043 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2133 u106 106),(R Z6055 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3030 63),Z6845,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4336,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R Z5539 u90 90),Z1364,Z1364⟩,⟨Z2331,(R Z6278 u46 46),Z2331,Z2331⟩,⟨Z3188,(R Z7022 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z539 79),Z4600,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5725 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2549 49),Z6560,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z7167 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z703 94),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1894,Z5855,Z1894,Z1894⟩,⟨(R u127 Z2841 127),Z6706,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3632,Z7573,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R Z7815 u118 118),(R u65 Z117 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5138 u36 36) u100 100),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2210,(R (R Z6088 u46 46) u70 70),Z2210,Z2210⟩,⟨Z3091,(R Z6874 u46 46),Z3091,Z3091⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4394 u90 90) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1394,(R (R Z5567 u90 90) u106 106),Z1394,Z1394⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6336 u46 46) u85 85),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3234 63),Z7062,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z587,(R Z4668 u106 106),Z587,Z587⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5756 u36 36) u100 100),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2632 113),(R Z6596 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3436,(R Z7328 u46 46),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4956 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1924,(R Z5956 u70 70),Z1924,Z1924⟩,⟨(R u88 Z2892 88),(R Z6730 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3680,Z7626,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,Z7673,(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z5007,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2013 104),Z6007,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2956 113),Z6776,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z194,Z4072,Z194,Z194⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5430 u90 90),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2248,Z6140,Z2248,Z2248⟩,⟨Z3115,(R Z6900 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z459,(R (R Z4476 u36 36) u100 100),Z459,Z459⟩,⟨(R u20 Z1414 20),(R Z5643 u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2515 49),Z6456,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z7109,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z611,(R Z4747 u112 112),Z611,Z611⟩,⟨Z1737,(R (R (R Z5785 u36 36) u100 100) u112 112),Z1737,Z1737⟩,⟨(R (R Z2699 u84 84) u100 100),Z6662,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3514,Z7387,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R Z7744 u46 46),(R u65 Z31 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5024,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2095,Z6027,Z2095,Z2095⟩,⟨Z2992,Z6820,Z2992,Z2992⟩⟩,⟨⟨(R Z272 u22 22),Z4146,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u18 Z1290 18),(R Z5484 u112 112),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6242,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u63 Z3140 63),(R Z6979 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z496,(R (R Z4566 u36 36) u100 100),Z496,Z496⟩,⟨(R u94 Z1483 94),(R (R Z5712 u36 36) u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2537 113),Z6539,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u112 112),Z7144,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z647 79),Z4838,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),(R Z5817 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2776 u22 22),(R Z6690 u46 46),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3591,(R (R Z7432 u85 85) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7767,(R u65 Z70 65)⟩,⟨(R u20 (R u18 Z974 18) 20),Z5050,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2139,(R Z6064 u70 70),Z2139,Z2139⟩,⟨(R u127 Z3049 127),Z6853,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4352,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z1371,Z1371⟩,⟨Z2341,(R Z6286 u118 118),Z2341,Z2341⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z7028 u70 70),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4624 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6566,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z7171,Z3375,Z3375⟩⟩,⟨⟨Z710,Z4870,Z710,Z710⟩,⟨Z1900,(R Z5863 u112 112),Z1900,Z1900⟩,⟨(R u127 Z2850 127),(R Z6712 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3639,Z7577,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,Z7836,(R u65 Z128 65)⟩,⟨Z1129,Z5145,Z1129,Z1129⟩,⟨Z2217,(R Z6092 u70 70),Z2217,Z2217⟩,⟨Z3095,(R Z6878 u46 46),Z3095,Z3095⟩⟩,⟨⟨Z406,(R Z4412 u90 90),Z406,Z406⟩,⟨Z1398,(R (R Z5573 u90 90) u112 112),Z1398,Z1398⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R Z7066 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z591,(R Z4680 u112 112),Z591,Z591⟩,⟨(R u88 Z1649 88),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2636 113),Z6611,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,Z7333,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z745 79),(R Z4968 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1943,Z5968,Z1943,Z1943⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6736,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3699,Z7631,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R Z7678 u46 46),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z5011,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2066 104),Z6011,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2968,(R Z6788 u85 85),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z206 1),Z4086,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1241,(R (R Z5454 u36 36) u100 100),Z1241,Z1241⟩,⟨Z2255,Z6151,Z2255,Z2255⟩,⟨Z3119,(R Z6924 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z472,(R (R Z4516 u36 36) u100 100),Z472,Z472⟩,⟨Z1439,Z5658,Z1439,Z1439⟩,⟨(R u113 Z2525 113),Z6474,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z7114 u46 46),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z615,(R Z4764 u112 112),Z615,Z615⟩,⟨(R Z1761 u100 100),(R Z5789 u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6668 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7394 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,Z7754,(R u1 Z36 1)⟩,⟨(R u20 Z924 20),(R Z5032 u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2105,(R Z6032 u70 70),Z2105,Z2105⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6825 u46 46),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4164 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u18 Z1302 18),(R Z5510 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2317 u46 46),Z6254,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3154 127),(R (R Z6997 u46 46) u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z4575 u36 36) u100 100) u112 112),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1529 94),(R (R Z5716 u36 36) u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2541,Z6548,Z2541,Z2541⟩,⟨Z3320,Z7158,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R Z4852 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,(R Z5834 u112 112),Z1817,Z1817⟩,⟨(R u63 Z2811 63),(R (R Z6695 u46 46) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3613,(R Z7450 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,Z7795,(R u1 Z91 1)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z5098 u112 112),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2146,(R Z6078 u70 70),Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z6860,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R Z4371 u90 90),Z353,Z353⟩,⟨Z1382,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1382,Z1382⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨(R u94 Z3213 94),(R (R (R Z7032 u46 46) u70 70) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4640,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5742,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6572,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3394,(R Z7297 u85 85),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z727 15),(R Z4890 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,Z5890,Z1911,Z1911⟩,⟨Z2860,(R Z6719 u70 70),Z2860,Z2860⟩,⟨Z3645,Z7592,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,(R Z3996 u90 90),(R Z7840 u118 118),Z141⟩,⟨(R u88 Z1165 88),(R (R Z5151 u36 36) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2224,(R Z6100 u70 70),Z2224,Z2224⟩,⟨Z3100,Z6882,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z415 1),Z4422,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1402 20),Z5589,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6428,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7077 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z599,(R Z4710 u112 112),Z599,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2656 20),(R Z6616 u46 46),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3463,(R Z7341 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),(R Z4973 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1961 104),Z5981,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2921 49),Z6743,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3718,Z7646,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R Z7682 u46 46),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R (R Z5015 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6016 u46 46),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z2979,Z6806,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z238 65),(R Z4106 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1259 u17 17),(R (R Z5464 u36 36) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2266 u36 36),(R Z6156 u46 46),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3123,(R Z6959 u70 70),Z3123,Z3123⟩⟩,⟨⟨Z479,(R Z4538 u112 112),Z479,Z479⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5669 u36 36) u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2529 113),Z6482,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z7129,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4814 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1782,(R (R Z5798 u106 106) u112 112),Z1782,Z1782⟩,⟨(R u49 Z2719 49),(R Z6676 u46 46),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,(R Z7411 u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7759 u46 46),(R u1 Z40 1)⟩,⟨Z961,(R Z5039 u106 106),Z961,Z961⟩,⟨Z2125,(R Z6050 u70 70),Z2125,Z2125⟩,⟨Z3018,Z6840,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z318 15),(R Z4316 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1311 u30 30),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2327,Z6270,Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R Z7011 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4584 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1536 94),(R Z5721 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6555 u46 46),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3325,(R Z7163 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z676,Z4856,Z676,Z676⟩,⟨Z1885,(R Z5841 u106 106),Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R Z6700 u46 46),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,(R (R Z7483 u46 46) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,Z7809,(R u1 Z103 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5108 u90 90) u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2156,(R Z6083 u70 70),Z2156,Z2156⟩,⟨Z3071,(R Z6870 u46 46),Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4382 u36 36) u90 90) u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1389,(R (R Z5555 u90 90) u112 112),Z1389,Z1389⟩,⟨Z2384,(R Z6316 u85 85),Z2384,Z2384⟩,⟨(R u94 Z3222 94),(R Z7053 u85 85),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z579,(R (R Z4658 u106 106) u112 112),Z579,Z579⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5747 u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),(R Z6587 u46 46),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7320,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z732 15),Z4915,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1919,(R Z5938 u46 46),Z1919,Z1919⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6726 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3661,Z7604,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4024 u106 106),(R Z7846 u118 118),(R Z163 u36 36)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5156 u36 36) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2237,Z6120,Z2237,Z2237⟩,⟨Z3107,(R Z6889 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z440 65),Z4436,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R (R Z5608 u36 36) u100 100),Z1406,Z1406⟩,⟨(R (R Z2475 u40 40) u46 46),(R Z6436 u46 46),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u127 Z3253 127),Z7097,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z603,Z4724,Z603,Z603⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5774 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6623 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3488,Z7357,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z753 79),Z4980,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1990,Z5991,Z1990,Z1990⟩,⟨(R u49 Z2932 49),Z6747,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3726,(R Z7650 u118 118),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z7662,(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z5003,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2007 104),Z5999,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2952 113),Z6773,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4036 u112 112),(R Z7852 u118 118),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2243,Z6132,Z2243,Z2243⟩,⟨Z3112,(R (R Z6897 u46 46) u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),Z4458,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1411 20),(R (R Z5616 u36 36) u100 100),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2509 49),Z6453,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R Z7105 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z608,(R (R Z4741 u36 36) u100 100),Z608,Z608⟩,⟨(R Z1734 u36 36),(R (R (R Z5779 u36 36) u100 100) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6656,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3496,Z7374,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7687 u118 118),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5020 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2086,(R Z6024 u118 118),Z2086,Z2086⟩,⟨Z2989,(R Z6814 u46 46),Z2989,Z2989⟩⟩,⟨⟨Z269,Z4138,Z269,Z269⟩,⟨(R Z1285 u90 90),(R Z5481 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z6164 u118 118),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),(R Z6974 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z484,(R (R Z4560 u36 36) u100 100),Z484,Z484⟩,⟨(R Z1471 u30 30),(R (R Z5709 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2534 113),Z6491,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z7135 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4825 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u36 36),(R Z5811 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2767,(R Z6684 u118 118),Z2767,Z2767⟩,⟨Z3578,(R Z7429 u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3848,(R (R Z7764 u46 46) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨Z969,Z5045,Z969,Z969⟩,⟨(R Z2134 u106 106),(R Z6056 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),(R Z6846 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4340,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z5540 u90 90),Z1366,Z1366⟩,⟨Z2338,(R Z6280 u46 46),Z2338,Z2338⟩,⟨(R Z3198 u46 46),(R (R Z7023 u46 46) u70 70),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z543 79),Z4604,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5726,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6562 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3353,(R (R Z7168 u46 46) u118 118),Z3353,Z3353⟩⟩,⟨⟨Z704,(R (R Z4865 u36 36) u100 100),Z704,Z704⟩,⟨Z1896,(R Z5857 u112 112),Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z6707,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3633,(R Z7574 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,Z7816,(R u65 Z118 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5139,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2211,(R Z6089 u70 70),Z2211,Z2211⟩,⟨Z3092,Z6875,Z3092,Z3092⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4396 u90 90) u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1395,(R (R (R Z5568 u90 90) u106 106) u112 112),Z1395,Z1395⟩,⟨(R Z2398 u112 112),(R Z6338 u85 85),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3235 63),Z7063,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z588,(R Z4672 u106 106),Z588,Z588⟩,⟨(R u94 Z1645 94),(R (R (R Z5757 u36 36) u100 100) u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2633 113),Z6599,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,Z7329,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),Z4960,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1930,Z5959,Z1930,Z1930⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6732,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3684,(R Z7627 u46 46),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7674 u46 46),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z5008 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,Z6008,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6777 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4078,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1235,Z5435,Z1235,Z1235⟩,⟨Z2249,Z6147,Z2249,Z2249⟩,⟨Z3116,(R Z6919 u70 70),Z3116,Z3116⟩⟩,⟨⟨Z465,(R Z4486 u106 106),Z465,Z465⟩,⟨Z1426,(R Z5649 u112 112),Z1426,Z1426⟩,⟨(R u49 Z2516 49),Z6460,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3264,Z7110,Z3264,Z3264⟩⟩,⟨⟨Z612,(R Z4754 u90 90),Z612,Z612⟩,⟨Z1757,(R (R Z5786 u36 36) u100 100),Z1757,Z1757⟩,⟨Z2700,Z6663,Z2700,Z2700⟩,⟨Z3517,Z7389,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,Z7745,(R u65 Z32 65)⟩,⟨Z917,(R Z5025 u112 112),Z917,Z917⟩,⟨Z2096,Z6028,Z2096,Z2096⟩,⟨Z3002,Z6821,Z3002,Z3002⟩⟩,⟨⟨(R Z273 u22 22),Z4147,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u18 Z1296 18),(R (R Z5490 u106 106) u112 112),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z6244,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3151 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4568 u36 36) u100 100),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1492,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6540,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R Z4842 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),(R (R Z5819 u106 106) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2778 u22 22),(R Z6691 u46 46),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3593,(R Z7433 u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3860,(R Z7768 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨(R u20 Z978 20),(R Z5051 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2140,(R Z6067 u70 70),Z2140,Z2140⟩,⟨(R u127 Z3050 127),(R Z6854 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4356 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1375,Z1375⟩,⟨Z2342,(R Z6288 u118 118),Z2342,Z2342⟩,⟨(R (R Z3203 u30 30) u46 46),(R (R Z7029 u70 70) u118 118),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z551 79),Z4628,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5734 u106 106) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z6567,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,(R Z7172 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u94 Z713 94),(R Z4872 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1901,(R Z5864 u112 112),Z1901,Z1901⟩,⟨(R u127 Z2852 127),(R Z6713 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3641,Z7588,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,(R Z7837 u46 46),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),Z5147,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2218,(R (R Z6095 u70 70) u118 118),Z2218,Z2218⟩,⟨Z3096,(R (R Z6879 u46 46) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z408 1),(R Z4418 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1399 20),(R (R Z5577 u90 90) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6410,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),Z7067,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z593,Z4684,Z593,Z593⟩,⟨(R u88 Z1650 88),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2645,Z6612,Z2645,Z2645⟩,⟨Z3456,Z7338,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4969 u36 36) u90 90) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1951 104),(R Z5970 u85 85),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6738,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3703,(R Z7632 u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7679,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R (R Z5012 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z6012,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z2972,(R (R Z6789 u46 46) u85 85),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z207 1),Z4088,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1242,(R Z5457 u106 106),Z1242,Z1242⟩,⟨Z2258,Z6152,Z2258,Z2258⟩,⟨Z3120,(R Z6929 u70 70),Z3120,Z3120⟩⟩,⟨⟨Z475,Z4522,Z475,Z475⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5663 u36 36) u100 100),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2526 113),Z6476,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z7115,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z616,Z4765,Z616,Z616⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5792 u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2707 49),Z6672,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z7395 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R Z7755 u46 46),(R u1 Z37 1)⟩,⟨Z935,(R Z5036 u106 106),Z935,Z935⟩,⟨Z2107,(R Z6038 u70 70),Z2107,Z2107⟩,⟨(R (R Z3015 u90 90) u106 106),Z6826,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4168,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1303 18),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2318 u46 46),Z6255,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3162 127),(R Z6998 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z4576 u36 36) u100 100) u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1530 94),(R Z5718 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2542 49),Z6551,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R Z7159 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z660 79),Z4853,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,(R Z5838 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R (R Z6696 u46 46) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3614,(R (R Z7451 u85 85) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R Z7804 u46 46),(R u1 Z92 1)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z5104 u90 90),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2150,(R Z6079 u70 70),Z2150,Z2150⟩,⟨(R u127 Z3061 127),(R Z6861 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z354,(R Z4372 u90 90),Z354,Z354⟩,⟨Z1383,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1383,Z1383⟩,⟨Z2347,(R Z6304 u85 85),Z2347,Z2347⟩,⟨Z3215,(R (R Z7034 u70 70) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z565,(R Z4650 u106 106),Z565,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5743 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6579,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R Z7299 u85 85),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R Z4894 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,Z5906,Z1912,Z1912⟩,⟨Z2870,(R Z6721 u70 70),Z2870,Z2870⟩,⟨Z3647,(R Z7593 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3998,Z7841,(R u20 Z147 20)⟩,⟨(R Z1181 u85 85),(R (R (R Z5153 u36 36) u100 100) u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,⟨Z3101,(R Z6883 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z426 1),Z4426,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1403 20),(R (R Z5598 u36 36) u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6430,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7079 u85 85),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z600,(R Z4712 u112 112),Z600,Z600⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,Z6618,Z2658,Z2658⟩,⟨Z3464,Z7342,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4975 u90 90) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5982,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u49 Z2926 49),(R Z6744 u46 46),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3719,Z7647,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R (R Z7683 u46 46) u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z789 79),(R (R Z5016 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6018,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z2981,Z6808,Z2981,Z2981⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4116,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1260 u17 17),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2267 u36 36),Z6158,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3124,(R (R Z6967 u46 46) u70 70),Z3124,Z3124⟩⟩,⟨⟨Z480,Z4542,Z480,Z480⟩,⟨(R Z1445 u84 84),(R (R Z5671 u36 36) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2530 113),Z6484,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z7131,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,(R Z5803 u112 112),Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6678,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R Z7413 u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3831,Z7760,(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z964 u84 84),(R Z5040 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2128,(R Z6051 u70 70),Z2128,Z2128⟩,⟨(R u63 Z3023 63),Z6842,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4320,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R Z5533 u90 90),Z1341,Z1341⟩,⟨Z2328,Z6272,Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R (R Z7012 u46 46) u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4588 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5722,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2546 49),(R Z6556 u46 46),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7164,Z3326,Z3326⟩⟩,⟨⟨Z682,Z4858,Z682,Z682⟩,⟨Z1886,(R (R Z5843 u106 106) u112 112),Z1886,Z1886⟩,⟨(R u127 Z2834 127),(R Z6702 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,(R Z7487 u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z7810 u118 118),(R u1 Z104 1)⟩,⟨Z1037,(R (R Z5111 u90 90) u112 112),Z1037,Z1037⟩,⟨Z2189,(R Z6084 u70 70),Z2189,Z2189⟩,⟨Z3085,Z6871,Z3085,Z3085⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4384 u36 36) u90 90) u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1390,(R (R Z5559 u90 90) u106 106),Z1390,Z1390⟩,⟨Z2394,(R Z6330 u85 85),Z2394,Z2394⟩,⟨(R Z3224 u118 118),Z7055,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z580,(R (R Z4660 u106 106) u112 112),Z580,Z580⟩,⟨(R (R Z1628 u24 24) u30 30),Z5751,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2622 113),(R Z6588 u46 46),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7322,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z734 15),(R Z4917 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1920,Z5942,Z1920,Z1920⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6727 u46 46) u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3665,Z7609,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z172,Z4026,Z7847,Z172⟩,⟨(R u88 Z1216 88),(R Z5172 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2238,Z6121,Z2238,Z2238⟩,⟨Z3108,(R Z6891 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),Z4440,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1407,Z1407⟩,⟨(R (R Z2476 u40 40) u46 46),Z6438,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u127 Z3254 127),Z7098,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z604,Z4732,Z604,Z604⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5775 u36 36) u100 100) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,Z6627,Z2678,Z2678⟩,⟨Z3489,(R Z7358 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4981 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2001 u40 40),Z5992,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6764 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3729,Z7651,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7664,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z5005 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2009 104),Z6000,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2953 113),Z6774,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4042,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5424 u90 90) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2245,Z6136,Z2245,Z2245⟩,⟨Z3113,(R Z6898 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z452 65),Z4460,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1412 20),(R Z5618 u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2510 49),Z6454,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),Z7106,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z609,(R Z4744 u106 106),Z609,Z609⟩,⟨(R Z1735 u36 36),(R (R (R Z5783 u36 36) u100 100) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6659 u46 46),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3510,(R Z7375 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,Z7736,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5022 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2089,Z6025,Z2089,Z2089⟩,⟨Z2990,Z6817,Z2990,Z2990⟩⟩,⟨⟨(R Z270 u22 22),Z4140,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1286 u90 90),Z5482,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6168,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3136 63),(R Z6977 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z485,(R (R (R Z4562 u36 36) u100 100) u106 106),Z485,Z485⟩,⟨(R u94 Z1479 94),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2535 113),Z6492,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),Z7136,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4828 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1791,(R Z5812 u112 112),Z1791,Z1791⟩,⟨Z2774,Z6686,Z2774,Z2774⟩,⟨Z3579,(R (R Z7430 u46 46) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R Z7765 u46 46),(R u65 Z63 65)⟩,⟨(R u20 (R u18 Z972 18) 20),Z5046,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2135,(R Z6062 u70 70),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6847,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4344 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R (R (R Z5542 u36 36) u90 90) u100 100),Z1369,Z1369⟩,⟨Z2339,Z6282,Z2339,Z2339⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7024 u70 70),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4608 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1553,Z5731,Z1553,Z1553⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6563 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3359,(R Z7169 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4866 u36 36) u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1897,(R Z5858 u112 112),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z6708,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3635,Z7575,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R Z7817 u118 118),(R u65 Z126 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5141 u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2212,(R Z6090 u70 70),Z2212,Z2212⟩,⟨Z3093,(R Z6876 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4398 u90 90),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u20 Z1396 20),(R (R Z5569 u90 90) u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2399 u106 106),(R Z6340 u85 85),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3237 63),(R Z7064 u46 46),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z589,Z4676,Z589,Z589⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5758 u36 36) u100 100),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2634 113),Z6600,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R Z7330 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R Z4962 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,⟨(R u104 Z2902 104),(R Z6733 u85 85),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3686,(R (R Z7628 u46 46) u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z7675,(R u1 Z16 1)⟩,⟨(R u15 Z764 15),Z5009,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2059 104),Z6009,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2961,Z6778,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4082 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,(R (R Z5444 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2252,Z6148,Z2252,Z2252⟩,⟨Z3117,(R Z6920 u70 70),Z3117,Z3117⟩⟩,⟨⟨Z466,(R (R Z4514 u36 36) u100 100),Z466,Z466⟩,⟨Z1427,(R (R Z5653 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u49 Z2518 49),Z6464,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z7112,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z613,Z4757,Z613,Z613⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5787 u36 36) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2701 49),Z6664,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3524,Z7391,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R Z7746 u118 118),(R u65 Z34 65)⟩,⟨(R u20 Z922 20),Z5027,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2099,(R Z6030 u70 70),Z2099,Z2099⟩,⟨(R Z3012 u106 106),Z6823,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z300,(R (R Z4152 u36 36) u100 100),Z300,Z300⟩,⟨(R u18 Z1297 18),(R Z5505 u112 112),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2295,Z6246,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6981 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4572 u36 36) u100 100),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1499 u85 85),(R (R Z5714 u36 36) u100 100),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2539 113),Z6546,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,(R Z7150 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),(R Z4845 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),(R Z5824 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2806,(R Z6692 u46 46),Z2806,Z2806⟩,⟨Z3595,(R Z7445 u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7773,Z88⟩,⟨(R u20 Z979 20),(R Z5088 u90 90),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2144,(R Z6068 u70 70),Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z6855,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4360,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1376,Z1376⟩,⟨Z2343,Z6290,Z2343,Z2343⟩,⟨Z3209,(R Z7030 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),Z4632,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6568,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3380,(R Z7294 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u94 Z716 94),Z4877,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1906,(R Z5871 u112 112),Z1906,Z1906⟩,⟨Z2855,(R Z6715 u70 70),Z2855,Z2855⟩,⟨Z3642,Z7589,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3994 u90 90),(R (R Z7838 u46 46) u118 118),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),(R (R Z5148 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2219,(R Z6098 u70 70),Z2219,Z2219⟩,⟨Z3097,(R Z6880 u46 46),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z411 1),(R Z4419 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1400,(R (R Z5581 u90 90) u112 112),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6412,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7069 u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z594,(R Z4696 u112 112),Z594,Z594⟩,⟨Z1659,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1659,Z1659⟩,⟨Z2647,(R Z6614 u46 46),Z2647,Z2647⟩,⟨Z3458,(R Z7339 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R Z4970 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1952 104),Z5978,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2912,Z6740,Z2912,Z2912⟩,⟨Z3704,Z7643,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7680 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R (R Z5013 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z6014 u46 46),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z2977,(R Z6790 u85 85),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z213 1),Z4098,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,(R Z5460 u112 112),Z1247,Z1247⟩,⟨Z2261,(R Z6154 u46 46),Z2261,Z2261⟩,⟨Z3121,(R Z6931 u70 70),Z3121,Z3121⟩⟩,⟨⟨Z477,(R Z4526 u106 106),Z477,Z477⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5665 u36 36) u100 100) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2527 113),(R Z6478 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z7116 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z617,(R Z4799 u90 90),Z617,Z617⟩,⟨(R Z1763 u106 106),(R Z5796 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2713 49),(R Z6674 u46 46),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3542,Z7396,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3828,Z7756,(R u18 (R u1 Z38 1) 18)⟩,⟨Z936,(R Z5037 u106 106),Z936,Z936⟩,⟨Z2108,(R Z6039 u70 70),Z2108,Z2108⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6827 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4176 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1304,(R (R Z5514 u90 90) u106 106),Z1304,Z1304⟩,⟨(R Z2319 u46 46),Z6256,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3163 127),(R Z7000 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4580 u36 36) u100 100),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5719,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2543 49),Z6552,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,Z7160,Z3323,Z3323⟩⟩,⟨⟨Z669,Z4854,Z669,Z669⟩,⟨Z1873,(R (R Z5839 u106 106) u112 112),Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R Z6698 u46 46),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3615,(R Z7480 u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,Z7805,(R u1 Z100 1)⟩,⟨(R u20 (R u18 Z986 18) 20),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2151,(R Z6080 u70 70),Z2151,Z2151⟩,⟨(R u127 Z3062 127),Z6862,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4374 u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1387,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1387,Z1387⟩,⟨Z2382,(R Z6310 u85 85),Z2382,Z2382⟩,⟨(R u94 Z3216 94),(R Z7035 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z569,(R Z4651 u106 106),Z569,Z569⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5744,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6580,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R Z7304 u85 85),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),Z4910,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1913,Z5918,Z1913,Z1913⟩,⟨(R Z2881 u24 24),(R Z6722 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3649,Z7594,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4006,(R Z7843 u46 46),(R u20 Z153 20)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5154 u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2230,Z6108,Z2230,Z2230⟩,⟨Z3105,(R Z6885 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4430 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5601 u106 106),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6432,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7081 u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z601,(R Z4714 u112 112),Z601,Z601⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2660 20),Z6619,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3465,Z7354,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),(R Z4976 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z5984,Z1977,Z1977⟩,⟨(R u49 Z2929 49),Z6745,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3722,(R Z7648 u46 46),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R Z7684 u46 46),(R u65 Z25 65)⟩,⟨(R u79 Z790 79),(R (R (R Z5017 u36 36) u100 100) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z6020,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨Z2984,Z6810,Z2984,Z2984⟩⟩,⟨⟨Z258,Z4132,Z258,Z258⟩,⟨Z1274,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1274,Z1274⟩,⟨(R Z2268 u36 36),Z6159,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u63 Z3125 63),(R Z6968 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z481,Z4546,Z481,Z481⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5673 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2531 113),(R Z6488 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z7132,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4819 u90 90) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),Z5804,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),Z6679,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,(R Z7420 u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R Z7761 u118 118),(R u1 Z42 1)⟩,⟨(R Z965 u84 84),(R Z5041 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2130 u106 106),(R Z6052 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),Z6843,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4330 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R (R Z5535 u90 90) u106 106),Z1343,Z1343⟩,⟨Z2329,Z6274,Z2329,Z2329⟩,⟨Z3175,(R Z7013 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z525 15),Z4592,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5723,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2547 49),Z6558,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z7165 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z4859 u36 36) u100 100),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1892,(R Z5845 u106 106),Z1892,Z1892⟩,⟨(R u127 Z2837 127),(R Z6703 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,Z7568,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R Z7812 u46 46),(R u65 Z115 65)⟩,⟨Z1038,(R Z5112 u90 90),Z1038,Z1038⟩,⟨Z2191,(R (R Z6086 u46 46) u70 70),Z2191,Z2191⟩,⟨Z3086,(R Z6872 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4388 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1392,(R (R Z5562 u90 90) u112 112),Z1392,Z1392⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6332 u85 85),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z7056,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z581,(R Z4664 u106 106),Z581,Z581⟩,⟨(R Z1629 u30 30),(R (R (R Z5754 u36 36) u100 100) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2623 113),Z6590,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7326,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z735 15),Z4918,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1922,(R Z5954 u70 70),Z1922,Z1922⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6728 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3668,Z7620,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4028,(R Z7848 u118 118),(R Z188 u84 84)⟩,⟨(R u88 Z1217 88),(R Z5175 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2240,Z6124,Z2240,Z2240⟩,⟨Z3109,(R Z6893 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z446 65),(R Z4442 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1408 20),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2477 u46 46),Z6440,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3256 127),Z7101,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z605,Z4733,Z605,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5776 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6628,Z2684,Z2684⟩,⟨Z3491,Z7359,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z755 79),Z4985,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2002 u40 40),Z5994,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),Z6766,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3730,Z7655,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R Z7665 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z5006,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2010 104),Z6006,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2955 113),(R Z6775 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4068 u90 90),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 Z1228 88),(R (R Z5427 u90 90) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2246,Z6139,Z2246,Z2246⟩,⟨Z3114,(R (R Z6899 u70 70) u118 118),Z3114,Z3114⟩⟩,⟨⟨Z455,Z4466,Z455,Z455⟩,⟨Z1413,(R (R Z5634 u106 106) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2514 49),Z6455,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z7108,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z610,Z4745,Z610,Z610⟩,⟨(R Z1736 u36 36),(R (R (R Z5784 u36 36) u100 100) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6660 u46 46),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3512,Z7385,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,Z7743,(R u65 Z30 65)⟩,⟨(R u20 (R u18 Z879 18) 20),Z5023,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z2090,Z6026,Z2090,Z2090⟩,⟨Z2991,Z6819,Z2991,Z2991⟩⟩,⟨⟨(R Z271 u22 22),Z4142,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1287,Z5483,Z1287,Z1287⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6234 u85 85),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3137 63),(R (R Z6978 u46 46) u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z486,(R (R (R Z4564 u36 36) u100 100) u106 106),Z486,Z486⟩,⟨(R u94 Z1480 94),(R (R Z5711 u36 36) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2536 113),Z6536,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),Z7142,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4834 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R Z5813 u112 112),Z1808,Z1808⟩,⟨(R Z2775 u22 22),Z6688,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,(R Z7431 u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7766 u118 118),(R u65 Z65 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z5047 u112 112),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2138,(R Z6063 u70 70),Z2138,Z2138⟩,⟨(R u127 Z3045 127),Z6851,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4348,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1370,Z1370⟩,⟨Z2340,Z6284,Z2340,Z2340⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z7026 u70 70),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z545 79),Z4612,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5732 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6564 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R Z7170 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4867 u36 36) u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1899,(R Z5859 u112 112),Z1899,Z1899⟩,⟨(R u127 Z2849 127),(R Z6711 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3637,(R Z7576 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7833 u46 46),(R u65 Z127 65)⟩,⟨(R Z1049 u17 17),(R Z5144 u112 112),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2214,(R Z6091 u70 70),Z2214,Z2214⟩,⟨Z3094,Z6877,Z3094,Z3094⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4408 u90 90) u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1397,(R (R Z5571 u90 90) u106 106),Z1397,Z1397⟩,⟨(R (R Z2400 u106 106) u112 112),Z6402,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),Z7065,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z590,(R Z4678 u112 112),Z590,Z590⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5759 u36 36) u100 100),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2635 113),Z6607,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,Z7331,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R Z4966 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1934,Z5966,Z1934,Z1934⟩,⟨(R u88 Z2903 88),Z6735,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3697,(R Z7630 u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3759,Z7677,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z765 15),Z5010,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2060 104),Z6010,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2965,(R Z6781 u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4084 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1239,Z5446,Z1239,Z1239⟩,⟨Z2254,Z6150,Z2254,Z2254⟩,⟨Z3118,(R Z6922 u70 70),Z3118,Z3118⟩⟩,⟨⟨Z471,(R (R Z4515 u36 36) u100 100),Z471,Z471⟩,⟨Z1430,Z5654,Z1430,Z1430⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6472,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3266 63),Z7113,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z614,(R Z4761 u106 106),Z614,Z614⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5788 u36 36) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2705 49),(R Z6667 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3525,(R Z7392 u46 46),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z7747,Z35⟩,⟨(R u20 Z923 20),Z5030,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2104,(R Z6031 u70 70),Z2104,Z2104⟩,⟨(R Z3013 u90 90),Z6824,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4162 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1298,(R Z5509 u90 90),Z1298,Z1298⟩,⟨Z2312,Z6248,Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R Z6996 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4574 u36 36) u100 100) u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5715 u36 36) u100 100),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2540 113),Z6547,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,Z7151,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4849 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),(R Z5828 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2808 63),(R (R Z6694 u46 46) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3596,(R Z7448 u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3863,Z7786,(R u1 Z90 1)⟩,⟨(R u20 Z980 20),(R (R Z5092 u36 36) u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2145,(R Z6071 u70 70),Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6858,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z349,(R Z4370 u90 90),Z349,Z349⟩,⟨Z1381,(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),Z1381,Z1381⟩,⟨Z2344,Z6291,Z2344,Z2344⟩,⟨(R u94 Z3210 94),(R (R Z7031 u46 46) u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4636 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5740,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6571,Z2594,Z2594⟩,⟨Z3392,(R Z7295 u85 85),Z3392,Z3392⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4885 u106 106) u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1907,(R Z5879 u70 70),Z1907,Z1907⟩,⟨Z2859,(R Z6718 u70 70),Z2859,Z2859⟩,⟨Z3644,Z7591,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,(R Z3995 u90 90),(R Z7839 u46 46),Z139⟩,⟨(R u88 Z1162 88),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2223,(R Z6099 u70 70),Z2223,Z2223⟩,⟨Z3099,(R Z6881 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z414 1),(R Z4420 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R Z5583 u90 90) u112 112),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6416,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7070 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z595,Z4700,Z595,Z595⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u20 Z2654 20),(R Z6615 u46 46),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3460,Z7340,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4972 u90 90) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1955,Z5980,Z1955,Z1955⟩,⟨(R u49 Z2920 49),Z6742,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3706,Z7644,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7681,(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R (R (R Z5014 u36 36) u100 100) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z6015 u46 46),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2978,(R Z6792 u85 85),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5463,Z1254,Z1254⟩,⟨(R Z2264 u36 36),(R Z6155 u46 46),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3122,(R (R Z6934 u70 70) u85 85),Z3122,Z3122⟩⟩,⟨⟨Z478,Z4530,Z478,Z478⟩,⟨(R Z1443 u90 90),(R (R (R Z5668 u36 36) u100 100) u112 112),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2528 113),(R Z6480 u46 46),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z7117,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z618,(R Z4813 u90 90),Z618,Z618⟩,⟨Z1765,(R Z5797 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2717 49),(R Z6675 u46 46),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,(R Z7397 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,Z7758,(R u1 Z39 1)⟩,⟨Z960,(R (R Z5038 u106 106) u112 112),Z960,Z960⟩,⟨Z2109,(R Z6040 u70 70),Z2109,Z2109⟩,⟨(R (R Z3017 u90 90) u106 106),Z6828,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4180,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u18 Z1308 18),(R Z5519 u90 90),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2326,Z6260,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z7006 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R (R Z4582 u36 36) u100 100),Z512,Z512⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5720,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2544 49),(R Z6554 u46 46),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7162,Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4855 u112 112),Z671,Z671⟩,⟨Z1879,(R Z5840 u106 106),Z1879,Z1879⟩,⟨(R u63 Z2824 63),(R Z6699 u46 46),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3616,(R Z7482 u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,Z7807,(R u1 Z101 1)⟩,⟨(R u20 Z990 20),(R Z5106 u90 90),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2152,(R Z6082 u70 70),Z2152,Z2152⟩,⟨(R u127 Z3063 127),Z6869,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4378 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1388,(R (R Z5552 u90 90) u106 106),Z1388,Z1388⟩,⟨Z2383,(R Z6312 u85 85),Z2383,Z2383⟩,⟨(R u94 Z3219 94),(R (R Z7036 u70 70) u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z576,(R Z4652 u106 106),Z576,Z576⟩,⟨Z1606,Z5746,Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6584,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z7306 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4911 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1918,Z5934,Z1918,Z1918⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6723 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3651,Z7596,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4012 u36 36) u100 100),(R Z7845 u46 46),(R u20 Z158 20)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5155 u36 36) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2236,(R Z6112 u85 85),Z2236,Z2236⟩,⟨Z3106,(R Z6888 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4432 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1405 20),Z5606,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6434 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),Z7095,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z602,(R Z4716 u112 112),Z602,Z602⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2665 20),Z6620,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3467,Z7356,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z752 79),(R Z4977 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1989,Z5990,Z1989,Z1989⟩,⟨(R u49 Z2930 49),(R Z6746 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3725,Z7649,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R Z7685 u118 118),(R u65 Z26 65)⟩,⟨(R u79 Z792 79),(R (R Z5018 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2083,(R Z6022 u118 118),Z2083,Z2083⟩,⟨Z2986,Z6812,Z2986,Z2986⟩⟩,⟨⟨Z262,(R Z4134 u90 90),Z262,Z262⟩,⟨(R Z1282 u90 90),(R (R Z5472 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2278,Z6160,Z2278,Z2278⟩,⟨(R u63 Z3126 63),(R Z6970 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z482,Z4551,Z482,Z482⟩,⟨Z1447,(R (R Z5689 u106 106) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6489,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R Z7133 u46 46),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4820 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1787 u36 36),Z5805,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6680,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3572,(R Z7422 u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3842,Z7762,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z966 u84 84),Z5042,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2131 u106 106),(R Z6054 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6844 u46 46),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4332 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1362,(R (R Z5538 u90 90) u112 112),Z1362,Z1362⟩,⟨Z2330,Z6276,Z2330,Z2330⟩,⟨Z3177,(R Z7015 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R Z4596 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1542 94),Z5724,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6559,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3351,Z7166,Z3351,Z3351⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R (R Z4861 u36 36) u100 100) u106 106),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1893,(R Z5853 u112 112),Z1893,Z1893⟩,⟨(R u127 Z2840 127),(R Z6704 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,Z7570,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R (R Z7813 u46 46) u118 118),(R u65 Z116 65)⟩,⟨(R (R Z1044 u17 17) u22 22),Z5127,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2204,(R (R Z6087 u46 46) u70 70),Z2204,Z2204⟩,⟨Z3087,Z6873,Z3087,Z3087⟩⟩,⟨⟨(R u104 Z386 104),(R Z4390 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1393,(R (R Z5566 u90 90) u106 106),Z1393,Z1393⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6335 u46 46) u85 85),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3233 63),Z7058,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z585,(R Z4666 u106 106),Z585,Z585⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5755 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2624 113),Z6592,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,Z7327,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z739 15),Z4955,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1923,(R Z5955 u70 70),Z1923,Z1923⟩,⟨(R u104 Z2891 104),(R (R Z6729 u70 70) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3670,Z7624,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4032,(R (R Z7849 u46 46) u118 118),(R Z189 u100 100)⟩,⟨(R u88 Z1218 88),(R Z5418 u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨Z3110,(R Z6895 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),(R Z4444 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1409 20),(R (R Z5614 u36 36) u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6444 u118 118),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3257 127),Z7102,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z606,(R Z4737 u90 90),Z606,Z606⟩,⟨Z1712,(R (R Z5777 u36 36) u100 100),Z1712,Z1712⟩,⟨(R Z2694 u100 100),Z6654,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3493,(R Z7360 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z757 79),Z4989,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2004 104),Z5996,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2946 113),Z6767,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3733,(R Z7656 u46 46),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31603 ok31603)
