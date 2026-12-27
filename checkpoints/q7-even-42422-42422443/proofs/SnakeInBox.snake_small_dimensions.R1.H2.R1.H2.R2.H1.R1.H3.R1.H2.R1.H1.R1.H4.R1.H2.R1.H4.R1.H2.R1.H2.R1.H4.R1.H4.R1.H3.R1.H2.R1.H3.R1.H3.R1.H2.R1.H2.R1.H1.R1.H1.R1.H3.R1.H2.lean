import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864793393975787578) (lf 57349) (lf 57349)) (node (lf 58827831894059) (lf 138551887888436) (lf 58827831894059) (lf 58827831894059)) (node (lf 925793) (lf 1004400584578973734) (lf 925793) (lf 925793)) (node (lf 113643749955258445145505848) (lf 8117540246923703418892) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476787339) (lf 102258474123280) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 8043744292016778559552) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 909832140437930040) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 765702103586127908) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 109961632186396) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 9298276037806919712880) (lf 68723570860061) (lf 68723570860061)) (node (lf 843843) (lf 1062964973599031378) (lf 843843) (lf 843843)) (node (lf 3506479) (lf 8707854088174666743850) (lf 3506479) (lf 3506479))) (node (node (lf 1319067) (lf 117661166649388) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 945860934504169484) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389500973) (lf 7969660049559096819724) (lf 8389500973) (lf 8389500973)) (node (lf 3375485) (lf 7748542345840383574084) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335435) (lf 131954818023459) (lf 1335435) (lf 1335435)) (node (lf 59927477723179) (lf 1135030259721961524) (lf 59927477723179) (lf 59927477723179)) (node (lf 981902380672499858) (lf 1004423674323501094) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599003) (lf 7969741118750436147220) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771370446980) (lf 109964048203792) (lf 85771370446980) (lf 85771370446980)) (node (lf 135801968320663) (lf 123158724870228) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 990896933999181884) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018097) (lf 7969840206738331500580) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378251) (lf 1080973872201596956) (lf 1946378251) (lf 1946378251)) (node (lf 105565801365660) (lf 105014366601224) (lf 105565801365660) (lf 105565801365660)) (node (lf 8929278100447367282850) (lf 801717702841434120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 8117513246216660074546) (lf 3506497) (lf 3506497))) (node (node (lf 6509830173) (lf 1135026961187029036) (lf 6509830173) (lf 6509830173)) (node (lf 7181295691) (lf 1004393986301149204) (lf 7181295691) (lf 7181295691)) (node (lf 16040911023) (lf 6567788564747913576460) (lf 16040911023) (lf 16040911023)) (node (lf 100066497314832) (lf 8117540285406610391122) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 13221601413) (lf 85764859985936) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 1116992771199762486) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 990896932791222314) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067180221) (lf 7231970434992514236436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10134659219) (lf 1008919572671741968) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1135039060915486832) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 990899676537126980) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 6936741474914936373286) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 9298239962830412316700) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 111063492804616) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 1062939679260966920) (lf 7047274567) (lf 7047274567)) (node (lf 3539285) (lf 7969876246530466807864) (lf 3539285) (lf 3539285))) (node (node (lf 1368227) (lf 1135017068938100782) (lf 1368227) (lf 1368227)) (node (lf 7315480645) (lf 990873288258060308) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 6789203536828359393292) (lf 16577880275) (lf 16577880275)) (lf 981874339434151964))) (node (node (node (lf 891803995751956615) (lf 113254932512784) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 63225878470707) (lf 8265105217603160948794) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882133) (lf 1004418177570586674) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 8117540251321749930004) (lf 974959) (lf 974959))) (node (node (lf 10182981059645083369476) (lf 1117024657037197328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001260109995) (lf 1080983764853276756) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 1062972120894373958) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 6936804527508742930474) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682637) (lf 1008906378532012076) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 860280996711710732) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 909830483788398600) (lf 7315742763) (lf 7315742763)) (node (lf 3309929) (lf 7969876248729490063420) (lf 3309929) (lf 3309929))) (node (node (lf 10847144912192639614982) (lf 864793387331960884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 1004410480049553444) (lf 5302214727) (lf 5302214727)) (node (lf 16712130803) (lf 846753702739410956) (lf 16712130803) (lf 16712130803)) (lf 136350381572140)))) (node (node (node (node (lf 155655) (lf 1080966176089964602) (lf 155655) (lf 155655)) (node (lf 129205167055019) (lf 1008919572671742004) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 1004406082137194534) (lf 1728595) (lf 1728595)) (node (lf 17249018073) (lf 8707854071681992327180) (lf 17249018073) (lf 17249018073))) (node (node (lf 13624500363) (lf 123151745187856) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 8855446067257749012544) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 1062954527768805432) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067553) (lf 7969795170742057713700) (lf 8658067553) (lf 8658067553))) (node (node (lf 12416458901) (lf 8855274910680699322396) (lf 12416458901) (lf 12416458901)) (node (lf 35738221912093) (lf 105015306608690) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 1004423677678944344) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 7305739413381651562546) (lf 3424567) (lf 3424567))) (node (node (lf 1826977) (lf 138551887888428) (lf 1826977) (lf 1826977)) (node (lf 7896134315035445444742) (lf 1004421473555382284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416036) (lf 6125057699778824273932) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473789) (lf 8707773037675025088580) (lf 3473789) (lf 3473789)))) (node (node (node (lf 872488965) (lf 113255335444515) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 837769591886659638) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133264076883) (lf 860285396771553322) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846250203) (lf 8707628896098669903892) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 1080969471201902608) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 981902379933450326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 1062954528037240892) (lf 8389369947) (lf 8389369947)) (node (lf 17248821441) (lf 7453367401470543560740) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107389979) (lf 8855364982673246896156) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550108) (lf 105014769303560) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315693637) (lf 990868890009567240) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 8707854092572713254962) (lf 3195205) (lf 3195205))) (node (node (lf 1319069) (lf 864786790262145070) (lf 1319069) (lf 1319069)) (node (lf 120410416439435) (lf 860290892853379092) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211049) (lf 8117315066942334484492) (lf 7584211049) (lf 7584211049)) (node (lf 13423370256) (lf 8707854113463434182744) (lf 13423370256) (lf 13423370256)))) (node (node (node (lf 882795696851353733) (lf 109961631989776) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 96218744414351) (lf 8855446061760190873654) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748119) (lf 1062972119015325738) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653501) (lf 8707709960891962720276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013723795) (lf 117653516222480) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 1008919572671791182) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 122608700686404) (lf 139103322218653) (lf 139103322218653)) (node (lf 3277077) (lf 7969795171841569341478) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 109962840096812) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 122610042732552) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 882803388063301640) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 7969885253729721565240) (lf 3359067) (lf 3359067))) (node (node (lf 29140078338053) (lf 8855446057362144362542) (lf 29140078338053) (lf 29140078338053)) (node (lf 7315480589) (lf 1062930883168428052) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 801717706465624076) (lf 16309182643) (lf 16309182643)) (lf 10939170860))) (node (node (node (lf 145136138895364) (lf 136347495268368) (lf 145136138895364) (lf 145136138895364)) (node (lf 92487031319405306755432466) (lf 927851487286640704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101272279) (lf 1004423675128807474) (lf 15101272279) (lf 15101272279)) (node (lf 2105591) (lf 8707854076080038838292) (lf 2105591) (lf 2105591))) (node (node (lf 85771907383428) (lf 837755296490553372) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 1135039055815114836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 990902975072010314) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 8707691958588081111082) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730829) (lf 102260219002924) (lf 121508719730829) (lf 121508719730829)) (node (lf 125357748953282) (lf 860288693293219852) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906726091) (lf 909834881834975240) (lf 15906726091) (lf 15906726091)) (node (lf 3441009) (lf 8117459208518689669180) (lf 3441009) (lf 3441009))) (node (node (lf 12282290311) (lf 1080966172666970164) (lf 12282290311) (lf 12282290311)) (node (lf 131405532684431) (lf 1004413778584485924) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 7969876222341210996748) (lf 16577880279) (lf 16577880279)) (lf 837765199141748782)))) (node (node (node (node (lf 1106053) (lf 981890282822516800) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 123151745450036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63228026200147) (lf 1004411579695415334) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153058410315055288) (lf 6789140490831622602772) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 24740957921293) (lf 864791188308672528) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772796967) (lf 113263120121934) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 891817742196850748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 6936804524210208047140) (lf 8658034753) (lf 8658034753))) (node (node (lf 101165808402580) (lf 8043645193033766928412) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723570810925) (lf 122608834625599) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876131) (lf 122610311299164) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 8707691962986127622194) (lf 3391803) (lf 3391803))) (node (node (lf 1826971) (lf 119852807913516) (lf 1826971) (lf 1826971)) (node (lf 119310502125765) (lf 105012756545548) (lf 119310502125765) (lf 119310502125765)) (node (lf 138554371817700) (lf 6936714439023520940044) (lf 138554371817700) (lf 138554371817700)) (node (lf 3383707) (lf 8117540277710028996676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 123156241842260) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 8265006136212335362102) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995624981) (lf 1004406082405629994) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227553852) (lf 8707664924895688933396) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13892968591) (lf 117661166649360) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136309) (lf 1008926176720978010) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057749) (lf 1004411581708681284) (lf 68725987057749) (lf 68725987057749)) (node (lf 3195139) (lf 8707755005684329529380) (lf 3195139) (lf 3195139))) (node (node (lf 14698127515) (lf 1134992876326518812) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 122607894986760) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 801722100888010760) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 7453331383668640809016) (lf 3162439) (lf 3162439))) (node (node (lf 1843361) (lf 8264961095818015064110) (lf 1843361) (lf 1843361)) (node (lf 1053955576127045770) (lf 1004410478975811604) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 6789167508031340363788) (lf 17248952557) (lf 17248952557)) (lf 119857706909712))) (node (node (node (lf 2617319431) (lf 1008892084880637968) (lf 2617319431) (lf 2617319431)) (node (lf 1974447) (lf 8043645209526441345082) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 1004406082942500914) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104127525053) (lf 8117450179329202356244) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161436819) (lf 136347495596048) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 8265123242996786741326) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232520860) (lf 1004413780866187334) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3391773) (lf 7231970444888118886438) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186389) (lf 102258474123308) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545760) (lf 129755190755336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720617126) (lf 1062947375842476040) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490145) (lf 8117513249515194957880) (lf 3490145) (lf 3490145))) (node (node (lf 10773348927598900822020) (lf 9298239972726016966702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 893021) (lf 860280998322323492) (lf 893021) (lf 893021)) (node (lf 138555110080740) (lf 7969822179145682452492) (lf 138555110080740) (lf 138555110080740)) (lf 102265520603180))) (node (node (node (lf 2885787659) (lf 109962840096784) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322978) (lf 1117002671636545600) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136904298930377) (lf 1062947375842844722) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056439) (lf 8707610890496253411364) (lf 2056439) (lf 2056439))) (node (node (lf 1237139) (lf 1080949679992438812) (lf 1237139) (lf 1237139)) (node (lf 35738222026797) (lf 8855446079352376918102) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564942040) (lf 1062960575552520266) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 846770195413827626) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615939724) (lf 109964048203820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125357547602052) (lf 1004406080392364044) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 1062970465587003400) (lf 16846250187) (lf 16846250187)) (node (lf 3252619) (lf 8707773033276978577468) (lf 3252619) (lf 3252619))) (node (node (lf 1368229) (lf 1008911876090232884) (lf 1368229) (lf 1368229)) (node (lf 1071978770998018190) (lf 1004421475165995044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 891789699013197836) (lf 16577650871) (lf 16577650871)) (lf 1116988376039227438)))) (node (node (node (node (lf 1138823) (lf 113263120769102) (lf 1138823) (lf 1138823)) (node (lf 33538124898341) (lf 1008923970718318644) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361377491) (lf 1004418176765280294) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 738671709728833556) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771370446980) (lf 109963645501456) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107957927) (lf 1080977173689270350) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 945860937725395004) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 828752498369429540) (lf 17249050873) (lf 17249050873))) (node (node (lf 118759605141654) (lf 927851484870721564) (lf 118759605141654) (lf 118759605141654)) (node (lf 106115557187741) (lf 105012755791880) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 129757338239080) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 846774593460338738) (lf 3375425) (lf 3375425))) (node (node (lf 1564815) (lf 138546787287084) (lf 1564815) (lf 1564815)) (node (lf 118760746303684) (lf 1062972117002059788) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194319) (lf 7969732107153134878732) (lf 16175194319) (lf 16175194319)) (node (lf 89620666875920) (lf 1062957271447568452) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 4630683653) (lf 1135026963804553306) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 1117002670965456950) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972254741) (lf 909832139498405930) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020102025498287898684) (lf 7453313349478921994260) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1204243) (lf 136352864600080) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1080987069293920352) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 945863680263340100) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 972867686445547556) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 9298140883638609985564) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 107764957872136) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 765702099425329160) (lf 15369543845) (lf 15369543845)) (node (lf 3162451) (lf 846777891995222072) (lf 3162451) (lf 3162451))) (node (node (lf 319523) (lf 109962840408110) (lf 319523) (lf 319523)) (node (lf 761931) (lf 1004413777510744084) (lf 761931) (lf 761931)) (node (lf 2023667) (lf 7969759128750899150860) (lf 2023667) (lf 2023667)) (lf 89620667007004))) (node (node (node (lf 13355835527) (lf 95660598984720) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 1008916280176803898) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061472918) (lf 1004411580500721714) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056863) (lf 7969939277134040809492) (lf 1056863) (lf 1056863))) (node (node (lf 46731190509573) (lf 1117010363385823248) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399648923) (lf 9298239990318203011150) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 990900782491205702) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 8707854085975643488294) (lf 3359007) (lf 3359007))) (node (node (lf 88521223348365) (lf 138546787024940) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 860277698176778252) (lf 680003) (lf 680003)) (node (lf 1621361844068098150) (lf 972878680487821320) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3195235) (lf 8707854095871248138296) (lf 3195235) (lf 3195235))) (node (node (lf 30239724199943) (lf 109963377033268) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241689613) (lf 1004403882979688484) (lf 6241689613) (lf 6241689613)) (node (lf 16913465572) (lf 7231970430594467725324) (lf 16913465572) (lf 16913465572)) (lf 117658683621420))) (node (node (node (lf 9597722763) (lf 1080959575597105168) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 981890277923520576) (lf 33538930286643) (lf 33538930286643)) (node (lf 1117015867454570696) (lf 882810542673657912) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023663) (lf 7231889378995314442276) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 8855220867485170778140) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 9298167939321234718810) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564909216) (lf 1004421478253002834) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375405) (lf 8707755008982864412714) (lf 3375405) (lf 3375405))) (node (node (lf 778273) (lf 1116998268757737516) (lf 778273) (lf 778273)) (node (lf 118211393167559) (lf 891817738975625228) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 6789068428839538032652) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 8707836083671761879100) (lf 3506553) (lf 3506553))) (node (node (lf 12349391012) (lf 13422460980) (lf 12349391012) (lf 12349391012)) (node (lf 647185) (lf 1062954526426628132) (lf 647185) (lf 647185)) (node (lf 66527500640313) (lf 8117477196528920117260) (lf 66527500640313) (lf 66527500640313)) (lf 119852807651363))))) (node (node (node (node (node (lf 90117) (lf 102265520816186) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 113255335444532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 794641) (lf 860288695038050342) (lf 794641) (lf 794641)) (node (lf 16712130777) (lf 972854492306014220) (lf 16712130777) (lf 16712130777))) (node (node (lf 13624270987) (lf 105557411659792) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 8265105220901695832128) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139091) (lf 1004413779926663224) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 8707628904894762926116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416376981) (lf 1134992876326256668) (lf 12416376981) (lf 12416376981)) (node (lf 35738221977645) (lf 105013293342740) (lf 35738221977645) (lf 35738221977645)) (node (lf 843811) (lf 1062964968028889170) (lf 843811) (lf 843811)) (node (lf 3162419) (lf 1062942977796407338) (lf 3162419) (lf 3162419))) (node (node (lf 1319063) (lf 123158724870188) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 1004418175020449804) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630956) (lf 8117234002149041668108) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391869) (lf 7969903274725300846660) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1335443) (lf 131954818441328) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 1117024657037197364) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089988771729391762) (lf 105014501376038) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980598971) (lf 8707610881700160389140) (lf 16980598971) (lf 16980598971))) (node (node (lf 10470137988) (lf 927847081589604368) (lf 10470137988) (lf 10470137988)) (node (lf 7010591510958326464662) (lf 131954818023508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 990895278490615868) (lf 6241869909) (lf 6241869909)) (node (lf 17249018081) (lf 8117414159328276348964) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959660571) (lf 1117002669220626460) (lf 3959660571) (lf 3959660571)) (node (lf 138551351550138) (lf 122606552645640) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315726437) (lf 828739301008310280) (lf 7315726437) (lf 7315726437)) (node (lf 3522881) (lf 8117540267814424346674) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 1080987063388209196) (lf 4362346513) (lf 4362346513)) (node (lf 7181393995) (lf 860280997248581652) (lf 7181393995) (lf 7181393995)) (node (lf 16040714415) (lf 6789149493632830849036) (lf 16040714415) (lf 16040714415)) (node (lf 102265520603152) (lf 8707836095766389784658) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 11074183301) (lf 783712100156669968) (lf 11074183301) (lf 11074183301)) (node (lf 11745419407) (lf 8043744286519220420662) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215052822) (lf 1004423674591936554) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249050861) (lf 7453331363877431509012) (lf 17249050861) (lf 17249050861))) (node (node (lf 10403094675) (lf 1080977167783411728) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 1135043458961997944) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 1004423676336767044) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326217) (lf 8707628905994274553894) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 95661001654316) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 122609103093768) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 846770192460890120) (lf 7047274535) (lf 7047274535)) (node (lf 3359063) (lf 8117450199120411656248) (lf 3359063) (lf 3359063))) (node (node (lf 1400995) (lf 1008901980485746734) (lf 1400995) (lf 1400995)) (node (lf 5033730061) (lf 1004423673115541524) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 6936777489418304241676) (lf 16577880243) (lf 16577880243)) (lf 1008895937198424092))) (node (node (node (lf 1188959098322862084) (lf 5637505040) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92484965266054652776169490) (lf 8855446063959214129210) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526963769431) (lf 972882534818578482) (lf 66526963769431) (lf 66526963769431)) (node (lf 974943) (lf 972858890352525332) (lf 974943) (lf 974943))) (node (node (lf 83418980840616371454885892) (lf 1135039055815114768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7010609527555859234970) (lf 1080987063388209236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 1004418179181199434) (lf 1827035) (lf 1827035)) (node (lf 3195173) (lf 7231952432688632627242) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 1116992771199516716) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 1004396184787566604) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 972880879511109640) (lf 7181262891) (lf 7181262891)) (node (lf 3342697) (lf 8117450201319434911804) (lf 3342697) (lf 3342697))) (node (node (lf 12282355879) (lf 109963645501492) (lf 12282355879) (lf 12282355879)) (node (lf 131405532717255) (lf 891817740586237988) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 8707709956493916209164) (lf 16712130791) (lf 16712130791)) (lf 138549404860460)))) (node (node (node (node (lf 286727) (lf 1116994973108994106) (lf 286727) (lf 286727)) (node (lf 129204361715851) (lf 1080977167783411764) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 882810541465698342) (lf 50033618231379) (lf 50033618231379)) (node (lf 17249018041) (lf 1062926485121990668) (lf 17249018041) (lf 17249018041))) (node (node (lf 7453250302387237781643) (lf 131948911951888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 9150593972437638709312) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855771) (lf 1062972119954849848) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067521) (lf 8117369123332002562084) (lf 8658067521) (lf 8658067521))) (node (node (lf 14563942549) (lf 9297996768450533867548) (lf 14563942549) (lf 14563942549)) (node (lf 68723839311917) (lf 105015709261880) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 1062968272133914712) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 7748461271151486107698) (lf 3506487) (lf 3506487))) (node (node (lf 1269911) (lf 1008919572671741996) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 990896930777956364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399416036) (lf 6272631652368769122316) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506557) (lf 8117513256112264724548) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409359877) (lf 1008919577168183374) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723149) (lf 9297996782744185028662) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933972369477) (lf 860288695306485802) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846250171) (lf 7305712375291212873748) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 1116998268757737488) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1008923977697722454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 1062952873400983612) (lf 6241869853) (lf 6241869853)) (node (lf 9482761497348356702400) (lf 8117450188125295378468) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10537361555) (lf 981870486714220572) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 105015306240008) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 76972793364488) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 1062947375842918450) (lf 3260741) (lf 3260741))) (node (node (lf 12953329821) (lf 95663149187118) (lf 12953329821) (lf 12953329821)) (node (lf 129206509461643) (lf 846758100181942292) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194665) (lf 747674510937079820) (lf 7584194665) (lf 7584194665)) (node (lf 113260637044752) (lf 1062970465587101788) (lf 113260637044752) (lf 113260637044752)))) (node (node (node (lf 1105927) (lf 927827290380009488) (lf 1105927) (lf 1105927)) (node (lf 131403384971407) (lf 9150593966940080570422) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 1004403883919212594) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980484317) (lf 7453367392674450538516) (lf 16980484317) (lf 16980484317))) (node (node (lf 14161207443) (lf 119852807913488) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 8043744299713359953998) (lf 2039993) (lf 2039993)) (node (lf 138553499295962) (lf 1062957277017636932) (lf 138553499295962) (lf 138553499295962)) (node (lf 3293461) (lf 8707664934791293583398) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663780156267462668) (lf 1008901980485435436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559201) (lf 120959097602056) (lf 12953559201) (lf 12953559201)) (node (lf 16577781959) (lf 945853783786012680) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 7969903268128231079992) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 9150593962542034059310) (lf 55528894341157) (lf 55528894341157)) (node (lf 761925) (lf 1062972117538930708) (lf 761925) (lf 761925)) (node (lf 16980582643) (lf 8707664920497642422284) (lf 16980582643) (lf 16980582643)) (lf 4496719916))) (node (node (node (lf 145136608681990) (lf 138546786959376) (lf 145136608681990) (lf 145136608681990)) (node (lf 102816619585683) (lf 109964048367680) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043081) (lf 105015306682418) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105583) (lf 1062930883168501780) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 864776894657429532) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 8265123247394833252438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321753) (lf 1004423676739420234) (lf 6510321753) (lf 6510321753)) (node (lf 3326245) (lf 7231970447087142141994) (lf 3326245) (lf 3326245))) (node (node (lf 6936696433977169445004) (lf 981886979388424236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 109964384813188) (lf 1004403881369075724) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906726059) (lf 990899676335603720) (lf 15906726059) (lf 15906726059)) (node (lf 3457393) (lf 8707755018878469062716) (lf 3457393) (lf 3457393))) (node (node (lf 15503646887) (lf 1135009369000722484) (lf 15503646887) (lf 15503646887)) (node (lf 1071978770998051014) (lf 945860936114782244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880247) (lf 8117450174931155845132) (lf 16577880247) (lf 16577880247)) (lf 109962841055278)))) (node (node (node (node (lf 1138821) (lf 1008911880586788928) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 131948912214068) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026216531) (lf 909832139229970470) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 7231862348601457147924) (lf 2056315) (lf 2056315))) (node (node (lf 1946296333) (lf 109963377033232) (lf 1946296333) (lf 1946296333)) (node (lf 30239992635415) (lf 963883583377424462) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1004411581171810364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969249) (lf 7231952429390097743908) (lf 8657969249) (lf 8657969249))) (node (node (lf 118757994446996) (lf 8265006121918684200988) (lf 118757994446996) (lf 118757994446996)) (node (lf 68723570810909) (lf 115461539487826) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 1062970465587028060) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 7231970451485188653106) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 123151745450028) (lf 1237135) (lf 1237135)) (node (lf 118760746303684) (lf 122604942589964) (lf 118760746303684) (lf 118760746303684)) (node (lf 138554573168868) (lf 7231862344203410636812) (lf 138554573168868) (lf 138554573168868)) (node (lf 3506559) (lf 8707836088069808390212) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483134469) (lf 1008923975214694486) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 109963377279030) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 46734814781461) (lf 882810541734133802) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227422780) (lf 6936804515414115024916) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 927837190347636870) (lf 119860189937680) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524816023607) (lf 1080983770759037018) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767837) (lf 909834889686761540) (lf 53332555767837) (lf 53332555767837)) (node (lf 3219847) (lf 8707773020082839044132) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 8043744272225569259548) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 105015977410568) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 828743699054886920) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 7748479288848530505784) (lf 3211591) (lf 3211591))) (node (node (lf 15101075617) (lf 8855256906177794457646) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173196812426) (lf 891817739512496148) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541484) (lf 6936741460621285212172) (lf 140753663541484) (lf 140753663541484)) (lf 123156241842192))) (node (node (node (lf 4764803079) (lf 1080949679992307728) (lf 4764803079) (lf 4764803079)) (node (lf 1974465) (lf 8265006138411358617658) (lf 1974465) (lf 1974465)) (node (lf 9076798002144061571270) (lf 882810542271004722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 882786897804951572) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220629) (lf 138546787287056) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 8855446074954330406990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 1004418178912763974) (lf 138553297944732) (lf 138553297944732)) (node (lf 3440925) (lf 7969840207837843128358) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230805) (lf 105557411659820) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 129757338238984) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 846777889042399240) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3514795) (lf 8117540271112959230008) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044026257412) (lf 9298276001523035996206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 761869) (lf 860285396368900132) (lf 761869) (lf 761869)) (node (lf 16913465586) (lf 8117396131735627300876) (lf 16913465586) (lf 16913465586)) (lf 102259078152236))) (node (node (node (lf 5033271307) (lf 95663149137936) (lf 5033271307) (lf 5033271307)) (node (lf 1089971177395601554) (lf 1135017070146060352) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101272265) (lf 1062972119552196658) (lf 15101272265) (lf 15101272265)) (node (lf 2056431) (lf 6567806592340562624548) (lf 2056431) (lf 2056431))) (node (node (lf 1237127) (lf 1134992876326191132) (lf 1237127) (lf 1237127)) (node (lf 35738222026781) (lf 9150593984532266614870) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714764448) (lf 1062960569982378058) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 8707709972986590625834) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 105558753935404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 882810539720867852) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 6051198665889813790732) (lf 16846250155) (lf 16846250155)) (node (lf 3375481) (lf 8117513251714218213436) (lf 3375481) (lf 3375481))) (node (node (lf 12416508069) (lf 1080969471201902644) (lf 12416508069) (lf 12416508069)) (node (lf 8781650092016033906830) (lf 990896932388569124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150697582724241866934) (lf 8707754992490189996044) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135002774548742190)))) (node (node (node (node (lf 1204359) (lf 113263121031246) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 1008926169741606964) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953375891) (lf 972882534013272102) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255135803) (lf 8707601874500905631764) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771370446980) (lf 1008908577555300368) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802102669491) (lf 1117005970708299854) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817045) (lf 1004418178241675324) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050865) (lf 8707691955289546227748) (lf 17249050865) (lf 17249050865))) (node (node (lf 118759605141652) (lf 109961632448540) (lf 118759605141652) (lf 118759605141652)) (node (lf 139101174472891) (lf 122604941836296) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 666609712007053320) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 8707709977384637136946) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 1008923970718318636) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14497161414) (lf 860277698713649172) (lf 14497161414) (lf 14497161414)) (node (lf 16040943823) (lf 8117306059743079727116) (lf 16040943823) (lf 16040943823)) (node (lf 10939105296) (lf 8707836091368343273546) (lf 10939105296) (lf 10939105296)))) (node (node (node (lf 4630814725) (lf 1080987063388209187) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 927841584434233398) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 1004413778987139114) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599021) (lf 8117396136133673811988) (lf 16980599021) (lf 16980599021))) (node (node (lf 3422724115) (lf 138551887888400) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 1117015866312949856) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 1004418178778546244) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 8707836070477622345764) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 8855446047466539712540) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 122608700391432) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 846766893925957640) (lf 1892455) (lf 1892455)) (node (lf 3277139) (lf 8707709980683172020280) (lf 3277139) (lf 3277139))) (node (node (lf 352291) (lf 1008916279371497518) (lf 352291) (lf 352291)) (node (lf 893003) (lf 945860935041040404) (lf 893003) (lf 893003)) (node (lf 2056435) (lf 8117333081340843999244) (lf 2056435) (lf 2056435)) (lf 89620667072540))) (node (node (node (lf 11208417415) (lf 100059182366736) (lf 11208417415) (lf 11208417415)) (node (lf 30240126951443) (lf 1080973874214862906) (lf 30240126951443) (lf 30240126951443)) (node (lf 9076798001593970114710) (lf 909832140035276850) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 8117513229723985657876) (lf 1007735) (lf 1007735))) (node (node (lf 46732801187861) (lf 1080987063388209168) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 1008923970718318676) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 1004423676470984774) (lf 778331) (lf 778331)) (node (lf 3408159) (lf 6789203553321033809962) (lf 3408159) (lf 3408159))) (node (node (lf 103914654638229) (lf 837769590141796396) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 1004392886252634124) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098148) (lf 990893079265738760) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3342691) (lf 1062950674377801784) (lf 3342691) (lf 3342691))) (node (node (lf 56628540203047) (lf 100061195714612) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315431437) (lf 860290893927120932) (lf 7315431437) (lf 7315431437)) (node (lf 8121147479) (lf 7453331359479384997900) (lf 8121147479) (lf 8121147479)) (lf 119857706909740))) (node (node (node (lf 10403029131) (lf 1116988373152940048) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 1008911876090396736) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794139) (lf 1004410481391730744) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 7305676355290286866468) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 819740897712701468) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 9150666047623862812768) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 990907373118521426) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 8117513241818613563434) (lf 3391789) (lf 3391789))) (node (node (lf 221207) (lf 1135012667535654956) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 1004411577950584844) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 6936642381429482881036) (lf 8389533805) (lf 8389533805)) (node (lf 3539321) (lf 990895279094595644) (lf 3539321) (lf 3539321))) (node (node (lf 1400875) (lf 123158724870196) (lf 1400875) (lf 1400875)) (node (lf 7584096335) (lf 1062972118612672548) (lf 7584096335) (lf 7584096335)) (node (lf 13872528070710259417176) (lf 909804097522712588) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 138549404860468))))) (node (node (node (node (node (lf 155653) (lf 981886984287633466) (lf 155653) (lf 155653)) (node (lf 90068884532266470469812234) (lf 963883575726948404) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 925713) (lf 1004403883113906214) (lf 925713) (lf 925713)) (node (lf 16712130745) (lf 8707836057283482812428) (lf 16712130745) (lf 16712130745))) (node (node (lf 11476885643) (lf 13422198800) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 9150548936441364922432) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139083) (lf 1004418177973239864) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 6789203550022498926628) (lf 8658067577) (lf 8658067577))) (node (node (lf 14563860629) (lf 7084387479601361141788) (lf 14563860629) (lf 14563860629)) (node (lf 35738221977629) (lf 122606687084582) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 990910678095855704) (lf 942187) (lf 942187)) (node (lf 3227955) (lf 6936804531906789441586) (lf 3227955) (lf 3227955))) (node (node (lf 1319055) (lf 131954818023468) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 972882532268441612) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 666609717644263436) (lf 139104396091627) (lf 139104396091627)) (node (lf 3416479) (lf 8117477227315245695044) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 131954818023491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1135039055815114804) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970752647314) (lf 1062954526560845862) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315739) (lf 6567806583544469602324) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154255887) (lf 105558753935376) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 136352864600148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 1004423675799896124) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018049) (lf 846766896878944292) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107144219) (lf 1135017067730141212) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 105014500835336) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 846753699786227720) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 972875383026942002) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 1117015860944044076) (lf 6509830161) (lf 6509830161)) (node (lf 58829979607051) (lf 860285395295158292) (lf 58829979607051) (lf 58829979607051)) (node (lf 8855513644349823500462) (lf 6936723446222775697420) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 105564055535632) (lf 990907373722501202) (lf 105564055535632) (lf 105564055535632)))) (node (node (node (lf 13221666949) (lf 837755296490422288) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 8265105215404137693238) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 105014769811498) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050845) (lf 8117414150532183326740) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013707411) (lf 1117005965339246608) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 963883575726997582) (lf 1581241) (lf 1581241)) (node (lf 123709890977949) (lf 107764958167108) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490065) (lf 6936777503711955402790) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 819750793317302316) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 115461539381256) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 1062942977795899400) (lf 6912794663) (lf 6912794663)) (node (lf 3424599) (lf 882806689014251576) (lf 3424599) (lf 3424599))) (node (node (lf 1466531) (lf 1080959575597416494) (lf 1466531) (lf 1466531)) (node (lf 7315628107) (lf 122605479460884) (lf 7315628107) (lf 7315628107)) (node (lf 16846315731) (lf 7969795157547918180364) (lf 16846315731) (lf 16846315731)) (lf 1134996726765027356))) (node (node (node (lf 1188959098322862084) (lf 123151745122320) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92487031319406406334308386) (lf 9298167921729048674362) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526963769429) (lf 1004421476105519154) (lf 66526963769429) (lf 66526963769429)) (node (lf 115457138689183988937637950) (lf 8707836061681529323540) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537312403) (lf 1135043453861691408) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 1117015860944044116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 972888583004946506) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 7969822195638356869162) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 864793387331960876) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704818693) (lf 860285394758287372) (lf 5704818693) (lf 5704818693)) (node (lf 16040960235) (lf 990895278289027080) (lf 16040960235) (lf 16040960235)) (node (lf 3244397) (lf 882808888037507132) (lf 3244397) (lf 3244397))) (node (node (lf 11745419399) (lf 102260219002932) (lf 11745419399) (lf 11745419399)) (node (lf 113813078204559) (lf 1004411579561197604) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 7453367388276404027404) (lf 16712130775) (lf 16712130775)) (lf 95668450787374)))) (node (node (node (node (lf 155659) (lf 1135009371618508858) (lf 155659) (lf 155659)) (node (lf 129205167022219) (lf 117653516222516) (lf 129205167022219) (lf 129205167022219)) (node (lf 63227757764691) (lf 1004410480183771174) (lf 63227757764691) (lf 63227757764691)) (node (lf 16711884985) (lf 6272631656766815633428) (lf 16711884985) (lf 16711884985))) (node (node (lf 1155085) (lf 136347495333904) (lf 1155085) (lf 1155085)) (node (lf 11363464596172608782356) (lf 9298167925027583557696) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003407790235) (lf 882810542942093372) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034801) (lf 801730900605157412) (lf 8658034801) (lf 8658034801))) (node (node (lf 14564139157) (lf 900825489059872796) (lf 14564139157) (lf 14564139157)) (node (lf 68723839311901) (lf 105015977697340) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1062968266563772504) (lf 1990885) (lf 1990885)) (node (lf 3277113) (lf 8117396152626348228658) (lf 3277113) (lf 3277113))) (node (node (lf 1269903) (lf 1080977167783411756) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 990868890211549196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957302051044) (lf 6567779557548658819084) (lf 131957302051044) (lf 131957302051044)) (node (lf 3539325) (lf 945863680867319876) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483101701) (lf 1008919579315667022) (lf 2483101701) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 900825490804703286) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933972369429) (lf 1004403883382341674) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846119099) (lf 8117369114535909539860) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222791) (lf 113263120072720) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 1080981571735781462) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1062972120223285308) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 882795693897973796) (lf 3162371) (lf 3162371))) (node (node (lf 10537361547) (lf 1008892084881096732) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 122607492284424) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 1062926485121237000) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 7231970454783723536440) (lf 3293509) (lf 3293509))) (node (node (lf 15100813469) (lf 1135002771930906670) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212802) (lf 1004406080929234964) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 8707610877302113878028) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 10939432976))) (node (node (node (lf 1006706695) (lf 85767544340496) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 900825491073138746) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 860290894866645042) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980484285) (lf 7748515297854340235284) (lf 16980484285) (lf 16980484285))) (node (node (lf 12013756563) (lf 123151745450000) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 8265105228598277226574) (lf 1531963) (lf 1531963)) (node (lf 123160135155868) (lf 1062957271447494724) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326229) (lf 6936804525309719674918) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 1116988373152940076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248559293) (lf 122610311200776) (lf 17248559293) (lf 17248559293)) (node (lf 16577781927) (lf 972875381952888840) (lf 16577781927) (lf 16577781927)) (node (lf 3408225) (lf 8707773031077955321912) (lf 3408225) (lf 3408225))) (node (node (lf 10773132750418740527108) (lf 9298167915131978907694) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 892997) (lf 860278799299035172) (lf 892997) (lf 892997)) (node (lf 16980582629) (lf 6936804511016068513804) (lf 16980582629) (lf 16980582629)) (lf 100066497314860))) (node (node (node (lf 145136608681988) (lf 837765192095219728) (lf 145136608681988) (lf 145136608681988)) (node (lf 133603213631667) (lf 1008916280579457088) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564384969) (lf 97863514972210) (lf 14564384969) (lf 14564384969)) (node (lf 2105567) (lf 6272640672762163413028) (lf 2105567) (lf 2105567))) (node (node (lf 5838659603) (lf 109961632120860) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 9150566962934502342742) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 111063493050442) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162407) (lf 7969840210036866383914) (lf 3162407) (lf 3162407))) (node (node (lf 8117288054694580748428) (lf 1008908577555300396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026930679425286276) (lf 860290892316508172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 1062957271447273480) (lf 16040943819) (lf 16040943819)) (node (lf 3482023) (lf 7969903270327254335548) (lf 3482023) (lf 3482023))) (node (node (lf 15503515783) (lf 109964048203828) (lf 15503515783) (lf 15503515783)) (node (lf 999912930287337614) (lf 1004418176631062564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781975) (lf 882782499758440460) (lf 16577781975) (lf 16577781975)) (lf 1008901984982138926)))) (node (node (node (node (lf 1204357) (lf 1080969474624847936) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 138546787287092) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438002440724053245970) (lf 1004413778718703654) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615723) (lf 7969732111551181389844) (lf 8389615723) (lf 8389615723))) (node (node (lf 3020038157) (lf 963870381587218448) (lf 3020038157) (lf 3020038157)) (node (lf 65424633258023) (lf 981897981886939214) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 909832140706365500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 7969822192339821985828) (lf 8657969217) (lf 8657969217))) (node (node (lf 972878685320429716) (lf 8855301932278463594524) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723570745373) (lf 120959097626716) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 1062972122370768988) (lf 1990887) (lf 1990887)) (node (lf 3277117) (lf 7969840214434912895026) (lf 3277117) (lf 3277117))) (node (node (lf 1564823) (lf 131948912214060) (lf 1564823) (lf 1564823)) (node (lf 118760746303684) (lf 1062954524816015372) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194347) (lf 7305649320498383061004) (lf 16175194347) (lf 16175194347)) (node (lf 3539327) (lf 990899677141106756) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630618117) (lf 1008923977362178134) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1008916279908368438) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 891817740988891178) (lf 51133264076869) (lf 51133264076869)) (node (lf 114852675792889672121417788) (lf 7231952420594004721684) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1140957193) (lf 123158724870160) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023605) (lf 1117012567778066522) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389402717) (lf 909834883244310596) (lf 8389402717) (lf 8389402717)) (node (lf 3285391) (lf 8117513238520078680100) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 8265105201110486532124) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 103360468844552) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 882786895388639240) (lf 1876165) (lf 1876165)) (node (lf 3293511) (lf 7969840217733447778360) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 8855274920576303972398) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 1004411578487455764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 7231889365801174908940) (lf 1990771) (lf 1990771)) (lf 131952334995472))) (node (node (node (lf 4765048839) (lf 1116978477548142608) (lf 4765048839) (lf 4765048839)) (node (lf 16107700398) (lf 9298023806540972556346) (lf 16107700398) (lf 16107700398)) (node (lf 8191327264458147414166) (lf 1004410480989077554) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056891) (lf 8707745989688981749780) (lf 1056891) (lf 1056891))) (node (node (lf 29139004465171) (lf 1008923970718318608) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558541550600218) (lf 9150593980134220103758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295900) (lf 972886383981690950) (lf 138553499295900) (lf 138553499295900)) (node (lf 3490077) (lf 8707709970787567370278) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 13422198828) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 860268902083624972) (lf 581699) (lf 581699)) (node (lf 1621357445551800420) (lf 882806686598234120) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3539297) (lf 972878681561825336) (lf 3539297) (lf 3539297))) (node (node (lf 125355399856260) (lf 837769590141796404) (lf 125355399856260) (lf 125355399856260)) (node (lf 892941) (lf 1004400584444756004) (lf 892941) (lf 892941)) (node (lf 16644980964) (lf 828739304229896204) (lf 16644980964) (lf 16644980964)) (lf 105564055535660))) (node (node (node (lf 2885902347) (lf 981880382318559248) (lf 2885902347) (lf 2885902347)) (node (lf 1089973376418857106) (lf 8265069192104676802624) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711950553) (lf 860290895269298232) (lf 16711950553) (lf 16711950553)) (node (lf 2056415) (lf 6789167521225479897124) (lf 2056415) (lf 2056415))) (node (node (lf 1499287) (lf 900815593455075356) (lf 1499287) (lf 1499287)) (node (lf 68723839311931) (lf 9298167937122211463254) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005191840) (lf 1062972121162809418) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244331) (lf 8117450191423830261802) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615890572) (lf 981890277923356716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736546106338197510) (lf 882782499154460684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 6124985642184786214924) (lf 15772246187) (lf 15772246187)) (node (lf 3424633) (lf 8117540273311982485564) (lf 3424633) (lf 3424633))) (node (node (lf 1515687) (lf 1135012667535654964) (lf 1515687) (lf 1515687)) (node (lf 794703) (lf 1004423674189283364) (lf 794703) (lf 794703)) (node (lf 2039929) (lf 7748542315054057996300) (lf 2039929) (lf 2039929)) (lf 102265520603188)))) (node (node (node (node (lf 1335431) (lf 123158725419104) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 1080987063388209204) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092909203) (lf 1004421475300212774) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599027) (lf 6567788569145960087572) (lf 16980599027) (lf 16980599027))) (node (node (lf 9463480452) (lf 1080966172666970128) (lf 9463480452) (lf 9463480452)) (node (lf 100617327796375) (lf 117661166649428) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 972882535489667132) (lf 6510321755) (lf 6510321755)) (node (lf 17249050849) (lf 7231970443788607258660) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269787) (lf 981894680399265820) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 81370235961352) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 738667307118723080) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 8117450195821876772914) (lf 3440961) (lf 3440961))) (node (node (lf 2214830097) (lf 1117010363385823276) (lf 2214830097) (lf 2214830097)) (node (lf 14497161412) (lf 1004392886789505044) (lf 14497161412) (lf 14497161412)) (node (lf 16040943791) (lf 738667311682322444) (lf 16040943791) (lf 16040943791)) (node (lf 95668450738192) (lf 8707854105766852788298) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 10000375941) (lf 1080987066810892384) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 981884780365381686) (lf 11745452199) (lf 11745452199)) (node (lf 12544200349672429731860) (lf 945860936517435434) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980599005) (lf 828743702276407316) (lf 16980599005) (lf 16980599005))) (node (node (lf 5570207763) (lf 113255335444496) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 1135030264822464608) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 972885278027612228) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 8707854084876131860516) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477269) (lf 9298167905236374257692) (lf 33537319477269) (lf 33537319477269)) (node (lf 11806208975238779568160) (lf 108864469516296) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 882795691481792520) (lf 7449944167) (lf 7449944167)) (node (lf 3342675) (lf 7453367412465659838520) (lf 3342675) (lf 3342675))) (node (node (lf 417827) (lf 1080973873409556526) (lf 417827) (lf 417827)) (node (lf 614413) (lf 972882532805312532) (lf 614413) (lf 614413)) (node (lf 1990867) (lf 765688909446594572) (lf 1990867) (lf 1990867)) (lf 837759151358033948))) (node (node (node (lf 13355901063) (lf 105557411594256) (lf 13355901063) (lf 13355901063)) (node (lf 32439150206995) (lf 1008908577555513402) (lf 32439150206995) (lf 32439150206995)) (node (lf 1777753) (lf 1004413779524010034) (lf 1777753) (lf 1777753)) (node (lf 1007727) (lf 945837292588253204) (lf 1007727) (lf 1007727))) (node (node (lf 10182836931262867980292) (lf 1117015860944044048) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001394393259) (lf 1080981565829988436) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 108864469794886) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 6936777505910978658346) (lf 3440927) (lf 3440927))) (node (node (lf 121506840682645) (lf 864791188308672556) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 860278797688422412) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1062950674377408520) (lf 1925227) (lf 1925227)) (node (lf 3178857) (lf 7453367414664683094076) (lf 3178857) (lf 3178857))) (node (node (lf 10847144912193109418018) (lf 1008906378532012084) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7315628045) (lf 1004406082002976804) (lf 7315628045) (lf 7315628045)) (node (lf 8121147447) (lf 7969840193544191967244) (lf 8121147447) (lf 8121147447)) (lf 123156241842220))) (node (node (node (lf 11476770955) (lf 1135002771930857488) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 1080969471202066496) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278219) (lf 891817741928415288) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 7969759141945038684196) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 837755296490618908) (lf 12282159239) (lf 12282159239)) (node (lf 33539064438813) (lf 9298240000213807661152) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 1004423677276291154) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 8117540263416377835562) (lf 3457325) (lf 3457325))) (node (node (lf 778267) (lf 113263120072748) (lf 778267) (lf 778267)) (node (lf 113812943986823) (lf 909832137485139980) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930605) (lf 7231790286609372577804) (lf 68727060930605) (lf 68727060930605)) (node (lf 3187075) (lf 8707854098070271393852) (lf 3187075) (lf 3187075))) (node (node (lf 32438747504683) (lf 131954818023476) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510206993) (lf 1004396186532397094) (lf 6510206993) (lf 6510206993)) (node (lf 13872528070710259417144) (lf 8707773006888699510796) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 864791194952532022))))) (node (node (node (node (node (lf 90119) (lf 1008908582051905594) (lf 90119) (lf 90119)) (node (lf 102816082649227) (lf 981897974504865844) (lf 102816082649227) (lf 102816082649227)) (node (lf 7584096273) (lf 860290894061338662) (lf 7584096273) (lf 7584096273)) (node (lf 136905775325369) (lf 990868890815528972) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13624369291) (lf 113254932578320) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286613) (lf 8265123235300205346880) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 1004423675531460664) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 6936777502612443775012) (lf 8658067569) (lf 8658067569))) (node (node (lf 14564139159) (lf 900822190524940316) (lf 14564139159) (lf 14564139159)) (node (lf 68723839311925) (lf 105014769737770) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 990910671653404760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 7231952437086679138354) (lf 3424565) (lf 3424565))) (node (node (lf 1564833) (lf 136352864600108) (lf 1564833) (lf 1564833)) (node (lf 8486466157489772093634) (lf 972854491702034444) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091621) (lf 8707529812508821061644) (lf 139104396091621) (lf 139104396091621)) (node (lf 3441021) (lf 909834883848290372) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1089541) (lf 131954818703472) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 7084387493895012302902) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056095482002) (lf 1062972118746890278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 8117333085738890510356) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301739535) (lf 1008911876090232848) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 138551887888468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 105015977771068) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952545) (lf 8707709969688055742500) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959644179) (lf 8265069172313467502620) (lf 3959644179) (lf 3959644179)) (node (lf 138551150198940) (lf 122606686879752) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 882782497342062600) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 8707836078174203740210) (lf 3178821) (lf 3178821))) (node (node (lf 6510092321) (lf 1135030259721961516) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 1004403881905946644) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 7231871351402665394188) (lf 1974385) (lf 1974385)) (node (lf 13423108112) (lf 990910672257384536) (lf 13423108112) (lf 13423108112)))) (node (node (node (lf 13221798021) (lf 864776894657298448) (lf 13221798021) (lf 13221798021)) (node (lf 16040452239) (lf 9150548930943806783542) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415315) (lf 1062954526829281322) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249050813) (lf 846758100785922068) (lf 17249050813) (lf 17249050813))) (node (node (lf 14161191059) (lf 1135020364117164048) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 981897974504915022) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 107759119622212) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195157) (lf 7231925408891845099558) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280084) (lf 837765192095219756) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559225) (lf 122609640030216) (lf 12953559225) (lf 12953559225)) (node (lf 16040911047) (lf 846774590507466760) (lf 16040911047) (lf 16040911047)) (node (lf 3490135) (lf 8707746009480191049784) (lf 3490135) (lf 3490135))) (node (node (lf 1351717) (lf 8855401021365870575662) (lf 1351717) (lf 1351717)) (node (lf 6241738765) (lf 1062954525352886292) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 8117369110137863028748) (lf 16846315699) (lf 16846315699)) (lf 95668450738220))) (node (node (node (lf 1188959098322862084) (lf 131948911886352) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92487031301390908245950482) (lf 9298239979323086733370) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709622509769) (lf 990896933328093234) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105595) (lf 990873288862040084) (lf 2105595) (lf 2105595))) (node (node (lf 10537312389) (lf 85765396987932) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 1117024657037197396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 1004421477716131914) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 8117396148228301717546) (lf 3260709) (lf 3260709))) (node (node (lf 121508719730837) (lf 109963645501484) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940565910645915652) (lf 1004400582834143244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 1062952873400696840) (lf 16846266603) (lf 16846266603)) (node (lf 3285391) (lf 8707746011679214305340) (lf 3285391) (lf 3285391))) (node (node (lf 15503581351) (lf 1008908577555300404) (lf 15503581351) (lf 15503581351)) (node (lf 131405532717199) (lf 909832139095752740) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130743) (lf 7748515293456293724172) (lf 16712130743) (lf 16712130743)) (lf 819750800632234030)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927847087293972544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 119852807913524) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 47834460741651) (lf 891817740720455718) (lf 47834460741651) (lf 47834460741651)) (node (lf 141303956054201) (lf 6567779561946705330196) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1946263563) (lf 138546787024912) (lf 1946263563) (lf 1946263563)) (node (lf 1499191) (lf 9150666030031676768320) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1004410481660166204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034785) (lf 8707664933691781955620) (lf 8658034785) (lf 8658034785))) (node (node (lf 14564139169) (lf 7600923335263932383260) (lf 14564139169) (lf 14564139169)) (node (lf 33538661785629) (lf 107764958093380) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876163) (lf 1062972122102333528) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 828760194950823986) (lf 3359035) (lf 3359035))) (node (node (lf 1564827) (lf 117653516222508) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 1004423672578670604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554573168874) (lf 6789140486433576091660) (lf 138554573168874) (lf 138554573168874)) (node (lf 3359103) (lf 8707809066472044118084) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630585349) (lf 1080977171206242382) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059428) (lf 864791189650931766) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51132995625029) (lf 860290894329774122) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072701) (lf 801722104512135188) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 13422460944) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 1117010368754810966) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 891820491177246788) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 8707745998485074772004) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 1080949679992766492) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 105015708942344) (lf 516151) (lf 516151)) (node (lf 1941733) (lf 738671705165299720) (lf 1941733) (lf 1941733)) (node (lf 3342661) (lf 7305757431078695960632) (lf 3342661) (lf 3342661))) (node (node (lf 1581217) (lf 819750795330633774) (lf 1581217) (lf 1581217)) (node (lf 981897982089117834) (lf 882810540257738772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 6567806579146423091212) (lf 16175194349) (lf 16175194349)) (lf 13086916624))) (node (node (node (lf 1543577607) (lf 963856087935844368) (lf 1543577607) (lf 1543577607)) (node (lf 1581231) (lf 864793388674187322) (lf 1581231) (lf 1581231)) (node (lf 135804250415255) (lf 846774592856358962) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980353213) (lf 7969876226739257507860) (lf 16980353213) (lf 16980353213))) (node (node (lf 14161240211) (lf 131948912214032) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 8855401038958056620110) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 1062972120760156228) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3375389) (lf 7969822193439333613606) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 100059182432300) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559289) (lf 12818645000) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 990889780730806280) (lf 15503777959) (lf 15503777959)) (node (lf 3440993) (lf 7969939296925250109496) (lf 3440993) (lf 3440993))) (node (node (lf 10773348923200854310916) (lf 9150666020136072118318) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565261) (lf 1004393987374891044) (lf 565261) (lf 565261)) (node (lf 138555110080740) (lf 7231952416195958210572) (lf 138555110080740) (lf 138555110080740)) (lf 100060054863916))) (node (node (node (lf 1138699) (lf 864786790262095888) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 1080973874617516096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885015) (lf 1062954527366152242) (lf 16711885015) (lf 16711885015)) (node (lf 2105535) (lf 6936723459416915230756) (lf 2105535) (lf 2105535))) (node (node (lf 5838921751) (lf 1008892084880769052) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026805) (lf 9298140915524447191126) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345474265) (lf 122609103339594) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211559) (lf 8117414162626811232298) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939732) (lf 1135009369000722476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026930679425286276) (lf 846753702135431180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 1062960569982205960) (lf 16040943787) (lf 16040943787)) (node (lf 3539313) (lf 8117477222917199183932) (lf 3539313) (lf 3539313))) (node (node (lf 8486322024707295297670) (lf 105558753935412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 972882533879054372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 8707745985290935238668) (lf 16577781943) (lf 16577781943)) (lf 1080959579020197934)))) (node (node (node (node (lf 1335429) (lf 1135012670153392192) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 981902372551442484) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 945860936248999974) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615707) (lf 8117306064141126238228) (lf 8389615707) (lf 8389615707))) (node (node (lf 3020136461) (lf 1116992771199516688) (lf 3020136461) (lf 3020136461)) (node (lf 93696104730989123407757334) (lf 1008919579651211342) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1004413780195098684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 8117396144929766834212) (lf 8657838145) (lf 8657838145))) (node (node (lf 118759605059732) (lf 9298023790048298139676) (lf 118759605059732) (lf 118759605059732)) (node (lf 95509714816837451367415836) (lf 129755190755423) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892515) (lf 129755190755432) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 8117414167024857743410) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 136347495596076) (lf 1826967) (lf 1826967)) (node (lf 13490503876) (lf 1062926485121916940) (lf 13490503876) (lf 13490503876)) (node (lf 16175194343) (lf 7453223273088327909388) (lf 16175194343) (lf 16175194343)) (node (lf 10939293740) (lf 8707854102468317904964) (lf 10939293740) (lf 10939293740)))) (node (node (node (lf 2483200005) (lf 1008926174237950042) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810471) (lf 1080973873946427446) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076821) (lf 1004411579963850794) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020088513050138345532) (lf 7305739396888977145876) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10035172900632860393480) (lf 131954818023440) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1405189058262908980) (lf 1135026966287581274) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510321693) (lf 1004413780731969604) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 8117540260117842952228) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 8265123215508996046876) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 122608163454984) (lf 1564855) (lf 1564855)) (node (lf 1876133) (lf 1062930883167813640) (lf 1876133) (lf 1876133)) (node (lf 3342663) (lf 8117414170323392626744) (lf 3342663) (lf 3342663))) (node (node (lf 303139) (lf 8265006131814288850990) (lf 303139) (lf 303139)) (node (lf 614469) (lf 909832138022010900) (lf 614469) (lf 614469)) (node (lf 7718199347) (lf 7305676342096147333132) (lf 7718199347) (lf 7718199347)) (lf 138549404860432))) (node (node (node (lf 11208351879) (lf 1134992876326060048) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 109963645714490) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 891817741525762098) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056879) (lf 8707773011286746021908) (lf 1056879) (lf 1056879))) (node (node (lf 29139004465157) (lf 1080981565829988368) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916399648939) (lf 9298167932724164952142) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 1004421477447696454) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8707745999584586399782) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 5637570604) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 1004384090159480844) (lf 614467) (lf 614467)) (node (lf 1621361843598311524) (lf 909828284765110280) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162467) (lf 8707836081472738623544) (lf 3162467) (lf 3162467))) (node (node (lf 1368103) (lf 864791188308672564) (lf 1368103) (lf 1368103)) (node (lf 7315628101) (lf 860288694903832612) (lf 7315628101) (lf 7315628101)) (node (lf 16913416420) (lf 8707691942095406694412) (lf 16913416420) (lf 16913416420)) (lf 10939433004))) (node (node (node (lf 5033517067) (lf 1008901980485435408) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 8855365002464456196160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711885001) (lf 1004406083345154104) (lf 16711885001) (lf 16711885001)) (node (lf 2056383) (lf 6936741473815424745508) (lf 2056383) (lf 2056383))) (node (node (lf 1761431) (lf 8264925057125391384604) (lf 1761431) (lf 1761431)) (node (lf 33539064504365) (lf 9150593986731289870426) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564941984) (lf 972892981051457618) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309867) (lf 8707746001783609655338) (lf 3309867) (lf 3309867))) (node (node (lf 270363) (lf 1008911876090232876) (lf 270363) (lf 270363)) (node (lf 12027736550504384708614) (lf 1004410478438940684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023324234301610) (lf 6272559594774731063308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3449251) (lf 972880880585080892) (lf 3449251) (lf 3449251))) (node (node (lf 1515685) (lf 113263120072756) (lf 1515685) (lf 1515685)) (node (lf 925775) (lf 105014367158308) (lf 925775) (lf 925775)) (node (lf 66528440295513) (lf 7969903243938975268876) (lf 66528440295513) (lf 66528440295513)) (lf 105564055535668)))) (node (node (node (node (lf 1204363) (lf 123158725681248) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 1117015860944044084) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970954113218) (lf 990896932522786854) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599019) (lf 7231871355800711905300) (lf 16980599019) (lf 16980599019))) (node (node (lf 10470137994) (lf 1135009369000722448) (lf 10470137994) (lf 10470137994)) (node (lf 135801968418983) (lf 119860189937748) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1004421476776607804) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050817) (lf 7305757420083579682852) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946378259) (lf 1008916278163537948) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472861) (lf 122605478772744) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 765688905285599240) (lf 1990819) (lf 1990819)) (node (lf 3473729) (lf 882803390479368242) (lf 3473729) (lf 3473729))) (node (node (lf 4362346525) (lf 1008926169741606956) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 860278798225293332) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 8707601870102859120652) (lf 16040911055) (lf 16040911055)) (node (lf 10939170832) (lf 1062960569982451786) (lf 10939170832) (lf 10939170832)))) (node (node (node (lf 11074117765) (lf 1080987063388209219) (lf 11074117765) (lf 11074117765)) (node (lf 11745452175) (lf 1008906378532257846) (lf 11745452175) (lf 11745452175)) (node (lf 48934106587207) (lf 972882534281707562) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598973) (lf 8707691946493453205524) (lf 16980598973) (lf 16980598973))) (node (node (lf 5570453523) (lf 963883575726948368) (lf 5570453523) (lf 5570453523)) (node (lf 1515703) (lf 1117024662405972080) (lf 1515703) (lf 1515703)) (node (lf 68725718556701) (lf 1004421477313478724) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 1062939679261524004) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 9150666010240467468316) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601592) (lf 122608834625544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 972867685371379720) (lf 7986815079) (lf 7986815079)) (node (lf 3375445) (lf 7748515317645549535288) (lf 3375445) (lf 3375445))) (node (node (lf 1351843) (lf 1117002670428586030) (lf 1351843) (lf 1351843)) (node (lf 6241738821) (lf 990896931314827284) (lf 6241738821) (lf 6241738821)) (node (lf 1990835) (lf 8707628891700623392780) (lf 1990835) (lf 1990835)) (lf 864780749122306076))) (node (node (node (lf 13356032135) (lf 13422133264) (lf 13356032135) (lf 13356032135)) (node (lf 32439284424723) (lf 8043744288718243676218) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332287348821) (lf 945860937054306354) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007711) (lf 8707809040083765051412) (lf 1007711) (lf 1007711))) (node (node (lf 10182981046450943836164) (lf 1135030259721961488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 1008926169741606996) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 1062958376529264710) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 8707664936990316838954) (lf 3490079) (lf 3490079))) (node (node (lf 103914654638221) (lf 100061195714604) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 1004393985764278284) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 882808885621522440) (lf 7315742795) (lf 7315742795)) (node (lf 3211625) (lf 7748515319844572790844) (lf 3211625) (lf 3211625))) (node (node (lf 10847144907794593103878) (lf 1135007169977434164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 882810541331480612) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 8117414146134136815628) (lf 7986667575) (lf 7986667575)) (lf 131952334995500))) (node (node (node (lf 13624254603) (lf 100059182432272) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 1116998268757901376) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 1004411580903374904) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 8117333094534983532580) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 864776894657495068) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 9298276029010826690656) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 122609640210514) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 8707836073776157229098) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614215221262) (lf 13422460972) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 1004413776973873164) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194605) (lf 7453151215494289850380) (lf 7584194605) (lf 7584194605)) (node (lf 3219847) (lf 1062952873401057340) (lf 3219847) (lf 3219847))) (node (node (lf 32438747488267) (lf 136352864600116) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583948817) (lf 860285396503117862) (lf 7583948817) (lf 7583948817)) (node (lf 13872528070710259286072) (lf 945832894541742092) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 1135007172595253302))))))
set_option maxRecDepth 524288 in
private def p25709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ffe1968ffea0170d7c805436d86b60db24bac4c712e9093619c824c87e7139c1f9420f8386083a109c1c3042508460e18210a13f0d7c7d8448f89c6123a1b4c35b06d10ed61af83b4875f0d7c1d743ad86be0eb22ecc1c50bb10fb627383ec87d7139c1f543f189ce0fc2152c33705490aa619b82a885570cdc155441f86c2107a175c33505d50b9619a82e485c70cd417141ef838207ba10ac1c304290926040824884df07141374273838a09ca213c361084d10861b08420871b0d741c6445b89ca116a22cc4e508b1115e272845685470cdc15142a7866e0a9a13bc1c504ed09c60e2827084eb071413a42178386085a1c7c35d071d0e2e1ae838a870f0d741c3438986ba0e221d8c35f07610ece1af83b2884b0d84212445389ca114a22ac4e508a90d46199835089eb138427a449789c6125a249c4e3092512462718490892b138c24a4fc386be3f0a279c4e109e513c627084f089ef138427b508d86ba4232844c2c3211141ae1b0906aa0a7070c8294fe189ca3f827fbc1c51fed3f8e19b8fe2a13b01147e746db8db605fa84dc1510335426605e902e8e8f14542e8470b8e161d4c3a347098eee1c2284bc12f02d5425605d902ea12708fc040821286e314c41b850918b0a161c290508f826e3f72846c05f0a9e0e3a845c0ad015200921b3c35306cd422619b85e701ea0a9a843c4d90d2e13b2211c361084541e618484b320f11d563478465096641f40d08755028e1b5e39286d6a0f3069c83c447f8252186c205847ea10b188c17250838b2e16542905081866e03d4151507f8e9e1dd63bb8774a0fb13640d084b309d940be1a9803901c240bc1b344238b92108a83dc4e50bda0dfc22c442381a2108a83cc4d90d2e13b48028342a0ef0d7c2ba852085cf0cd417350758302062c08850738312065c0885071808e0dc2837d0670352062c0b7506d818e1092835c4e309ca107a834c54d0a921a0a133c1bd04cd419e0d48110a0cb0d840638422a0c7188c1734ffb8d363fea830c69f06a1417e1b08422a0bb1504029855720b701a43b0c7610d831d2c3605059814a08ea174c33505d1415e19a862305d141560978170a0a715d40448214a0a31a1431941d5837e14dc0ea504d8a4a155a2cec5a10b3a148227cc6a709f10f1682683c51bd60f0470443c5a09a0f141df8deea09f14941b343c5878a41366fe8df907ae3792825c3d3079e0ef47c250498ce2199c30850478d0e18ca822c0f708ad410e19a85bb0b7e0baa820c3c707863e5a81fc1810316044a81ec3350b7616fc172503b837601dc1025035837e40d2396c74b0e5940e60c0818b023140de36480e08d971d2c3655035807e0752819c52f0c9a1742818c64f0ba540be39786cd8e2e1b32816c3d707b234b2815c0db028d40a623284eca04f0ccc35481b306a1409635484f6a0471a2c1a0502181461a64341501f86ba139c272838ea0371aa480d47038efa1c0a80ec57f0af6269a80dc4e1036613e208dc5210b96162208bc1170306046a80cc0d1084d019603286bf0e51400e1959002a02f0d7402c80b1071d405603f83aea02704c409683aea0231c6437fc7910dfd403e3a686d18f0a1b42806c0f70231028e30f861d0a41027e04f80130145402e03f83b0a0131884263865287df139c05883eea00f01fc1d950058e421d463a98750a007069c1a2500181ea06bc15d81189fff186c09482d29ffb0cd43158ffb8b2a1a0a7fcc4e3066a18b43414ff78b92034413941758b7214842f185d482e705cc0c081749feb149c0e84ff39f7a3fc6033877f8dc61afe3bf86be9fdf03147f6c03d02c603a27f5c05300d13fa631186828ee306dc019822903a51d963b887649fcf16ac2aa4fe58a5e3f947ab46b98e5a1ae43748fbc9fcb14d41e68f409fc717c408082a6839f00d40dd821b0a5a073a7f0c5f10202115a7efc0e30d931b9c3b386c886db01041b64fdd8c42124a7edc4e109f13f661af857501120ec27e9c4fd0aa9030606180c103351bb67e986ec87df168c1f74fd789ce168c1f9436b86b60daa7e4c1c51f913f5627383ee8e6b1bc43a587348e630d6c1b846af8d5e1cc27e9c77d0eb93f3e1ad8fce8de71df43794fd1803e03a239dc0f703351ad635a873a8ebf15041ba46b38d661d7a399c6b30e650dbe1ad836e8ddf1dfc3774fcf8a6a0dc27e6c0c501d11c163be86ec8deb1c143b886f49f9706fc0ea45938a86155a2c7c0c701d103fe07d80ff004903f62c9850b0b1d03e607e80f90049294607980f1004925d63108131092525b638787910f010d0e19583428bb3031413945d38bb214342e9424983820924107496b92ea0c0c177896b12da126c4b449759f96294417b8975093625da528ca53093629427e5c97311a30bdc52748c991a2233423188c89e9f3d3c21484351e7d3d3e7a0842f1e9d3f2606285bf04e53f1e0c1818b02e13f160d480f502313f0e096813107653f060c2818d02e13efe7df8de307b23df27dfc3db07ae377a7dec1b7039d3eee0e0851504da07ba7dcc66f0cce04bc1734f399e7216ac79d4fb79572100c45b4fb588020fdc54b4fb380ae016c0cd4fb180820dc27d7c03d01d1396e21584351cb53ea67d48faf005200b46b94faf9f5234bc0198d1a9f5300ac01880371a3938067008e0507b23ea2700c3db07ae38027d6c1a70681) (q (ReplayFast.packedGroup 6 0x1b04359919500d2014c607839118363f6c2d985ab143a119450951958b56156a8c9c0b500d946461b8804500820cd40c3818f066646448c98c070ca205b41905193973e2d740c3818f05da04fc112816b11cd46465cf8b5d066a061c0c78333231a301c0b5813f231f23fc47e82f51205463619a83330645462e03e820ea31303843648376a30b42bc8c251878a82014c1975185984a308c340866f0b6616ac4fe5183838e07e28b8c03722e1460636481d0a2ff1504826517d8b6645ee19c833304a945e62229064a2ef16dc05f8414a2eb0cd419b91738b7e09c28b8d03703a145be612822916b945b63268322a2d70a5c3858442a2d316f481d51678c1a044a8b2cfb5116e2a641fe8ab8a1d3107422d45c78b8e43a28b1c6190c6945860c58496a2bf03dc089515d80d2456e3bf81d0a2b304e431684929fe71a247f95041a0820d12047c08f024205223a9c1230c320b4a0d9c1b30ea545560d684f4852f177c0778296a1b30c540fe90d8a1730c0485c501da2aa40744d15157957e0fec54d500fa01e13b28aad01d0b022bf28a9c57d0c714546080845aa29f176c2ff4f9d878a1ddc7c283db1f39033e06780cb03353e6e7cd8e0507863e4a700c17120aa04b410a4ad59c023e42462cad5118a237256ac40315a9453619a812f033544360578599221943de09782e89f773eec87b514b83c609328a4c5a301620fc2814c2550c3706ac18f82c520c104a60d381fd05e2186c094902905aa1c46388871aa28f01f48a2c56b042543ce18e90f2a287069c81448c587ea231256ac3f915a945060fe82f104621be437e86ff0e3e08e432b8342a27f2aec45c83fd153544f61fa8403115944e689c88dd0802238289dc12f20c544e6201840515f5225e1578896a26f16fc2ea5135821a07e2899c125094e40aa898c18d211e0ba2897c52f0ba144b602881e0a25715cc10a512984b23ffa893c0c504dd449607b84589fe713b47f98632a24716fc81951218cce19ac24a911f831a3f5285cc1230c3242e40a4511d81ee1e4a37bc18d0929047e10280510d6e1bda06ac0d5023d446e33b8652a1d706b486b4a2380820dc250fc33521d527fe7f984ec911b22342018a1f080a288c4ff91198d4e3fea88bc37d07d94456239901aa227142c888c5190ba9443e2998fcaa21b0df41f8510b86f20e4a884c653220f19cc2d951058d3a432a881c2c506a144061a1814921ff1b5439050c7a18e0d9a87ec0f708b5170e2e185f2a1f704ac0968024a1f316f483250f7853a09ca87ac2c5204d43ce0979056a1e314d42ea50ef8cd219c432950ed8bd21a0a875c62705ce43a62e18682a1cf010c7e550e58aae438e35986e2a1c315cc10b50df8c560ba286ec12305e60522855c30d2155436e33c824ca1b3048c30c82d4a1af1a9c27b50d58ad6084239dc4e50e75434e34583430c6a43463ad871aa16b039c85a50cf83fa0b52866c469201942a634e90a8a19706c427b50c980820daa863c6eb0e5d43160c98110a18718b424b411f823e051a860c4d5092942fe2ef80ef088542f607a82a6a17700f404d46db8da21b6a85cc635216f1b5c3c64db99b7208a477f504f8dfe1c3c8278238a16b039401250b3830a064c08950b181ea0aa2857c53106d142b68208342a1571a2c1a150a9835a132427b50a782621252852c54f0719428e09c862d092942861bc83f10cf2116282cc6950685413e32e82d4a0831b143904233868608cc37e871ea0531a5c1a1500fa01e0522812c0d30225408e03f80a08edf1c5c3b74ffb83621cae2398fda8d6b1ad43954ff5832604627f9c75b0e993eb604080891fa91d660bf87588f2b16642d9479386f211623c8c689097213b23c7c0d10b9209d23c2c011003603a208dc52f02351e0e0168ff28efb1a3c814447f89b611fa3bbc3c920811db6017904e8ed7187c7fd475f866241623a9c4e120491d2e19590228e4b0d543af4377836e3fd2131c1bd04c507360db81cc868b0cac1a24239866208e2102c1bb0409080e0dd8202865f0d541bb4297865e0a5a0f0c1b903c107760dc81dc83bf06e40ef423b866208ea0e8c1b703a1074e0db81d284d306f41344265837a0992391c32b1f590d061958340867f0cac19f433d86560cf220ac35908290dd61aa83748e2f1c94391417f8ea605fa36ac7530da91b163a986c4801f1c5c00746eb8e2e1baa361c7170d851ade3a586b68ecf1db43b546fd8eda1bf2383c7770e0d1d163bb87448eb71e143c147118f0a1c4237dc7850df51d5e3c887568d771e4435d47498f221d223a1c7910e851c3e3c8870e8e2b1d9c38a470d8ece1c3236fc77d0dbd1ab63be86ac8e731df439c46658f2a19923acc7930cc91d5e3c786648a0f1d6428346df8eae141a36ec75b0a0d05fe36f817e8db31b740bf46bb8db205fa007c6bb001d1ade35b800e8d631ac400746ad8d5a003a849c0450e610b4e19682d285ab0cb416a444189ba1102221c4dd0885105e1ac841689db13642764e5b8872396a847c1c321250dc61ad8370a10f138c8475085834e421a83bc33521093f762718fdc89f3138427c5061866641827d8c35b1f6141c61ad9070a08b1394822506d838641da831c33520c540ee1b0906ca0071a5c80145638ac640ea809c35f202540561af9014a033172480c500786be401a3b8c52b0ee1) (ReplayFast.packedGroup 6 0x30ca66ec39b06dd000e167800299b31a04337917c99ab2d848d38b7c996715042aa4caf80a615048d74c7d8b7a417a3bcc07100e630cc8d38cb280cb00bc032836684df1de40f8826e98eb144c2c84c2584223094107426fa33609bc5fbcbf70a4e14945ef4bf7998a14b45fb426fa33609bc3bc4c458a5e173c61ac5190b112ece28485130b192cf62e78b2b8a3216421b2c52f0c96173a137cb2b18ea45ac337867d167a2f7c5fb8be304de17d45d9861108ee27e41b2905d16412ece1378bdf032a061c8da916684df31d4297916b17be09bc5e98335066e0ce45d98b9b236a2f5c2ea85d30a2a146432681ef17b600648df821717a12ece05d902f086617542de8bea967b2cac63a916b195e2ecc01b8b2b18ea45ac1a98c45235a337459e81d10dd21cb43b68bcd087210ec61a8cd519b245cc63e4b3da2d62cf28d6d1ad23662d3a8d6c053192145ce3069190992300dc8ae4bb3965631d48dc91bd22e6311463a916b066a2ecc5e68c3518fa0ab40868ca7235a0e648dd4c7da2d631f48df918d192146fe19a833706660b3c4f089d513c60acc1cc8477111946f68b58b4f167a46cc8dc51bb859e278a8d9d1b300760d4c29781b70cee063c19b833903a21b8437186af0d6645fc2fa85d30baa192c28a85b50a3216f40f786df0926012c00c837507660e845a051b9a2d632be6578b39005a46de029915ca36314642e84c7584de31d45ef8c5304fe09ec6468c790c9a329a63acc7504de2f4c8d88bd7236a2e6c1408bdb231b19348c651b5a2d62f8c5908053005e2fdc2a081950cfa043422c8bef194e192c5f9843506ce1c9c357832f087e43e45f551b1866a0ccc13c91a9a2da2f6a63acc4504fe0a0c13d852f235a463463a4ca78596174a63ac03b22d6329c6488c751752043464e91a906ce10ac2eb85bd193146b601d916b0c9a192c6538c9118ea2ea4650810d193a10d48d48366a30719342eb4c4584de45ac6228c6b235a00ec8c18fbca35b0cd41998bcd185208648b68c4ca30714bc37486e30e5a1acc1b3917f0bea17542e985bd0c96317c2178c66968b431c0e84b2b968a2caa8b9c02f235607428b7c433205d2cae8b583350672311462b826f17a631bc01d91730a262cac7de821d22dd2cae8d58b2aa2e700ec19a8337067207bc00c8b2b23563ef410e918284df0cd419b833904e209bc28a8d17803607ba62bc335066e45cc6294c45866a0cdc8b98c56968b2d146628bf71a2e2d3c62283c119d9468e03e8216988b469c622821d22d63374029803b19bf465c7de4b4599be468c59c8b5107822d048d38b450ac22ca25a2c3c1168246c42da85b7066e0ce45a283d707b62d2c8d68b18a36300ec1a991b3037a0cd436e86eb1f7a08748d89053165146ce8b58541167946c633b83350d020cdc19c91b10a2615dc0f78019041d46c619a8339043a084459451a39642337e8b591a3195e0f3466f51a3a3462f7c1e68bf8a35b120403f84250766006c28981eea35700bc8d551a38a82014c01691a3199646b437086e90dc61abc36086b3235f1c9403383ff0aa946b619a833306ee3ef4141827f175e3234190822902c62dca8d4c54106720ccc39486b30aaa169c12a51a3805a0cd419991a323520f6c8d583771f7a0a0c13f821d174630bc5928b60a357014c8cb51a9805a014c62391a90d5e1c948d586e90d820fe403351ab866a0ccc1bb81cf050609fc5ca8bc7164a32a28d4c02d00a61af403451a3a346469c67883c317fe2e528d3c335067246962ba8089042d468e1ed83c1234601f40448b7ca3470cd419c820ea33714d48cd51a18ac21b7a8cfc01106dd467635686e103a1466e3bc8195030e1cc4022919983ea0442872c52721ca0dda8cbc77f00d1464e3bf8fbca307083c614516f842230a235bc6b70dd144f689e8a9707f222d28b5c337067243762a7805f03dd435601b828923113096289801903dd308e2b49006983f12048034c1b816a019a60bc5b5082d304e0b48324981f05a419a83331817193c1924c078a6a3ec23b2c03701c1160e2b48588800b1d942c140038006001410286f504d1300e0ca818702212ffe19a833923152f3619a833921a92c960b183208ef32c943bc8bcd032a061c0fb8110973f14cc81a4b5d866a0ccc1904b258ef22f34509c04303a91de68ba8bff0ef209ec60182cb16ba45d45ff877904fe301c592802d14261ba47de852b182630925aed17517fe1de413f8c0705062e7c19a833306420c8c0b1864d22dd284e8ba8bff0ef20a0c5cf827b18062c94016810d18361b043968b5d181614b45094b5da2ea2ffc3bc8283173e09ec6018b25005a04340ca8681033219f429a85d5232614542de806916ba115c0258053213e303c7ea838e982719342e94a1398260d9a3bcd18322ea2ffc61185271426302c01d83770dd21b8c36586c10e5a1acc8b58335066e0ccc1b389ed13b2278c12f8c1318360ab4306888d0d22177408685ff164a2e7c3bc806d01ba10ec36a81a301264372609c439085610d45cf8c17183e031c2de903b0902304c1e18b5d232b05947d7516b855a2c94034806d009e014c8b551918c96174a8b5cc23066e0e74202840308ba11cc236855513ba286429f916a8e171c2c14b51858b7a192c2eb4a13964a464461291851846149c340866f030e00b41bb86e90dc6))) (q (q (ReplayFast.packedGroup 6 0x99614c8272842f17c48a841ff806600b469341e1817e09fc134832503a5028601e80a101d100365b2800d04fe2db410b8b8b04fe2db48c683d7172900360068b6d042e2e2c296803b04de099466a8267170216f40ff8435170a04348bc8b6916f20a442a2805503a2078437786e283ff0cd419b89db13ca097c0ff4267885e02fc0ff4265971619dc0c7839f092a45a45c0842f1825085e19a833302ce302a006c52d00762f4c0e986e10de61c0c10b800d19aa09940868b85086a10ac5c58b810b7a154c1e08b9484cb2f4c01d852d03a61b843798703042e00345b091a719aa1c1413786770cde063c33e8b690522099413384ff0b6a16dc0f08b8100aa40ec5bc849522f20f045ca861106c90996137800903c2150c5c8400d84de0b3c2b18b7d001a0a445b4810d170a10d42158b8b1702098e2de84812075003613282630a0a00341024217807614b45e981d30dc20d4c10b8b6119aa0f0452741db8d2204f61a08a270bfd037609e81db01ba2eba192c7030dc103768ba8c530176275c1418037066a0ccc190813b01ba2fdc8c041db827a275c8ba81db16aa45d45b2828312be0c924d5c6bb0e3107fe1378335066e0ce44ed89e503fe26aa4afc0bb050614b401d843b08722e2c5c2895f16d226a6306903092bf09bc14881d10dc21c14381826709fe07840288b1883b70cd419981db12be2e9421d91cb18cd257e0ed895f1352303c5df49a9885e10d45dd8bbd0b7a46cc306903307ae2f1a4afc52d00760a0c05d81d10dd21b2c5ae813b01b91b760cf910083b72ffc0ed8ba317fe2ea461443258a5a00ec4d441ff83fe257a0edc1db064a303c1df8bbe864b01dc137833907820c9414180bb0dba26ac4afc52d00760d4c0dc81d923391b7619a8337067228a44d781fd12bd0c9619a833322da31ba0edc1db18b62edc14180bb064a0f3467843258a5a00ec19a83330c9a0c920edc1db0dba2f1c6378ba98a5a00ec14189a983a202ec81b4325864a04ec47dd18101c51b763268bd083b7087436e8ba511f61b8439c83d7177e05a432784d308f612045dd80bf03b523ee296803b1f791b7610e852d00760d4c60786dd0506074c10b86e08dbb0f5c63341db8b6e105a09ec9d722ea04f46468b6d03b60f3465445538c96098629785d6842f09bc0dc8335066e0ce44ed89e5135609848dc41db975200ec2968c4d01760a0c0e886e10dd21cb459991ad185e0d4c13781b900a21ab403b8c950ad20d9c219843b1932307c650413d93ae45d40c3818f0aa62dcc5b28b5502d600ec296827f17a6074c37086e90dd61b2c05d835304de23ec148829516d22fac09e82cf03b62d8209ec335066627844f284390279076e13781b9066a0ce4199826105e626a40ed81d90dba1ab42ae806f80de085a5f5c0bb01b92f6e19a833312a2254c17988e697a708641138b61149f2f345ca455393ae45d42a98a4f04322f4a527d17518a609fc19a8bff149e30ca5e9cbff18652f4629789d58ad216422a9c3350aa627545d2827f13ca0b3c5e949d5866a0ccc14589e513de0bc44ab455393aa2e942198c5f0b7a10ec633828b0a5a00ec0e886e30d66154c32583cd18dd154e13785d30bae17d42978c6b18de150c2d5855293ab09bc19a8337066609fc5e88bd3086610ec21c8bdb052227525edcbf917d60f045ed4c2b85ea254a5fcd1ad187a3104297918497b732246808d0b188e16f43068bdb23452fae5f591a723463394640850b0a322fce30685d497d730f46158c41187e30e42de8c1f0c1a2f6e28585d497af18342e94bd397fe2e8a5e8c27f066a2e6e10c8a4f859e254209ec2cb01ba223409e91c6944f1c5c3bd49d7a2ea2f4c5ef8b5913ae2f5c5138a4f17362f44219843b08722fac5f98bef0b7a18342ea850b0a5e307c5fc83c117cd2f465ed828101762f7c5fb902e949f45d45ef8b5913ae289c5ed8bd717a60cdc1998bd1021a2fbc8e28a4f04b20bbc5174a4f97be04345f791c517b60cd41998a4f060625a28e2c03d085610d48e24bd1866a289c5ed917517a62f7c5ac89d717ae2ffc5e882cf13c64726086839ca38f1a442ff877b0e2e0d128d4c6910689289e5138bde982711f45074a27866a0ccc5134a2b8e5e1b3406f4a278646193c3268bf307ae2fe24ebcb592352289c4eb8335066628ac5cd843b182528ae19a833302c60c92513c9d717a609bc1488335066e0ccc5ed8bff17a20b3c5138a2b0616256a4ebcbd3238e2f6c13c826f05220cd419b833313ab27544eb82f1129d471e8e48beb066a0ccc8e38bf3239705a419051c788762e6c01e91c6a39310bc3278bf2a363142c8d848fb866a0cdc19989d513ae0bcc47d51c782c6163a8e2cbeb17e605942c751a997a609bc1488b59238a14a45fc91ad17a20cd419991c7059e46a28e3c335066e28a28e2cbd316b247145cd91c7066a0ccc13c8b2517b5471e1378291066e276a8e2cbd3017609f48174c1398262fca8e1c50d1f95470600a801f013946fe00c809ca37b0d9c35ac6b5082946ee00a80a1803e02828dcc1db04021b7a595c50d1655468e19a8339234546d60288068a36709bc8d7c1d703f146b619a83390ad6468a8cdc2291f7932be0168fbd0dc21ba437186af0d821acc657517d8a823f9a60dc6e90d82306a8b9c54100a616ac8b5c0670ec215528b3cb730436) (ReplayFast.packedGroup 6 0xa142ab8c5d192e17d48914bcb89c6308c24c8c5f179632ea0eec23503b9335e326816322d9318662f810d190a09ec1428c611fde326a032c47d07462e4c29384e109ca138c27391ed22ba0e745588a9519ae0e2402584eb197e2d241fe806499af11f427591d119ad4576217915ca3db0e8c27084e323da2a7c2578ab0a3cb479413d828518a147b65d88c1b09ca139c0868397211a07e28f2cc7704fe312a2c9c6c30e6d0e865d88b930742164c2fa909d239e149c2ab87630dd607440168b3aa2bb10a465f4593874217d41ab8b9309c6164c611803b0a4e074437186b30aae33448c283bf23710e865c985271762317c1ab84e3074200ec2c981d118461ba43968367230a2f2c21783b719d50e861d08bb1172642742938c0d167600b4028915c979733f41df8ce287432e4c2938bb118be14bc1ab84e307462ee46118bcb06a600ec0e886e10dd21cb41b391850baa16d41d083bf085e338a1d0c527036e46e467583a10dbd2f2e2718c23196e139c272908d19620f841cb89f69773164c5bb43a3a13a2ec21b6c53106d90e8627184e707460e845034bb186ae2d5c8f28bcb1772288c5d84bb989c6308c1db8bb8a3cb0d5c5ab84e309ce0eec8f251e989c6139c03f83b4a3cf138c2739014a3cb40545dc4d0182ca3402664c67f0cda13942738a930b6633228e1c39106dd22fe33f866d117d46862c9918116ed06ee0dd85232341306e5098c1aa33b09cc1754c1b86ae33545ab435786ae30bc1ea83571796306c5fd84e309ce0eb4873c50b21cd306e1ab8b9323860f5460d4c4989ca139c2a185412339306e8968c4900662d4c8f28c1b17011e0e0288782a3bb09540fa824c989308a410d8c48a38730bc1ab4cff8a5e193446b4bb587c201521abcbb523ba33fc1ab91c30792479c1ab91e917d147ae2918fe6a3d32e4c66885231702478637186b31fcd470e5da91dd19fe47841ab91e919fe2ed48ee91c2a3d30f6c65b51e780522d0c8e1c3bb06af0d5c0148b5286af2d4c67a8b9323ca01cc1ab81970cf647a438291e717f6010c0fb81f119160aa461381b90aa61ab414880b918e6470c13951e78a4e3ef437486c123cd47a635e91e780d2479627284e700a601448cecce1211a309a67fd1dd233a2ed467f8fdf195a08945098bfa9fbf059c27084e31fbd33fe5da83c919fd478602291e0a3c71acc8be51e18a723f2a8efc5430aa947768c2919ca3b715ac10a51d98a8615048ebcbcf211a2f928eac1a70d2e0d14802908486eb1384271837523a7193c2654bb597722ed48ce519f8722044a60fd19f07112ed60c48191011a34040b58c1f07922f2a5d0c4e509ce150c2a08ba1211a2ed28e8c4e309ce0f8454a4cd189ca139c2a18541182a423466851cf89ca139c2a18541239b30348468cb0a38b13942738c1d211a335a8dcc4e509ce150c2a08c21211a336a8ced19d213a46e48e283c31985472e3268ca4a38b0f1c8dccceb07b232da8d6c2cb0231468e23b85d2a33b2ee41e38bc29a3300cc7de4d11818a09d267fc22914262fa2677cc9704fe30546418c5d05323f22664c4e109ca2aac1fd8aac98cf1384271864b09a10dd660384e103120644271909d18cd015602a854506e92f1627284e3084241ac00d8515203d1b663a286d897272f145c983bb19dd31d62848c74978b2f146358cfe978b34648c28d11172633bc23e919d086210bc5e2909d1991467627084e309ce2b7c56383fd1195464e04681890322138c069814102da11f4218892aa30b1384271864b099546062989092a2f313840c4819109c6133460f816aa2db0d1c19450378a2a09ca5c9c4e309ce40dc80a8b92a2a3138427184caa25b138c27380890aea0ed2880c0c5214b16fc13a5037a06e30bc68c503787b633c4664502f81a63fa60cb818902253f7e32784ce9a03138427184cc99e3138c27383af075a004c285873099ab14dc81a4ca985ae0c8a64cc4e509c6316a567c2d70641235e2df85d6917f16cc27284e7193222fc56783fd11ad22fe27284e707f6101c45f4c9989c213942738acd15e20ffc46a4c958d2a0cfa644d0d10c6532068c9806c988f1cbc3618fea982710ac62f8b828b272e4c2928c1316e2311c5ab803918de0d9c39486b30b2617d401c8c6f06ce1cbc366852f0ba6175432585bd0b7e2e3c5c18b67028602f414080e2988f2e4c2978c470076439c5ad4c4798be2e0c2928c470d861cbc3b183670b2610bc2fa9191171d317e27284e318bd31be2198b8318d716f48354c6782d6133262fc0c70841316e1b09018987b30f45bd4c4789ca139c58d8feb00d22dec0288c3da11a2d7a61cc53321cd304e6178c13183e2e3a617c4e309ce30a62b483ac983f138427186510995164e29284e509ce45fc5bd908d0b262d7a609c3bf07b22dfa607c6890c7124c6498849f1255302e316813905d12fe602f90a497d71364258877d20fe17fa5e9c6a10c212f1e34d8fe8977f0afc1544bbb80aa077a5dbc21b1a892df61128b7c9753146410a4ba58cf216ca5d1c621091d2e562b58590971715ac2c64b818a4e3ef25bec28b027e3f7c0e94b798ad20ec25b2c57507652d76291917d21c63ef25aac6210d05293e0878107033528a6265813109a926be098849692bf150c02881de8ddf150402983748aa7150c89643258a82155a133c6ef0d61)) (q (ReplayFast.packedGroup 6 0x46dc59d46c998d600dc29384330d8f46dc5a345418d8e31ac5f6854118311b1e280843317c230342a0c1f3186d14fe29b8bf28a0314d4027907106ea31ac280843117da2d1c016805300d21af435786ef07c233c4671450180962fd45a68527084e1af436186af0ec61bbc1fb8554884f2d3415bc02b1fd503862d980b507c216ac461404f856e304402781f101c10ade02780e118362cfc5e282b706b214dc213853f0022011c80f85010a2a1db439486b30a82175229fc04f01c2306c29b8427178a0adc1ac8b3f005614fc280876d0e5e1ca436186b30a82175428a915c8a83012c2fa904c8a7f034c281c1970312467c1b74427978a0adc2138433238a140c280453b8a72140e02391c281c3139427391d6809f013c5d880e118be0ada070c359009e0d5c61e80e1180e1402070c04f01c22cfc293804b09ca139c3b680650e521acc281908d1fce3382281c52700963f9c613450189ca139c8e643a382c63f32070c357187a2ec427084e509c6139c62f82b701c242341d18cb1085e1c3466d40e19762317c15b8357187a13842718c07181a10bc3868c20809f13942738415238a013c63582b7086610c4070908d181a0e4429a8c1e81c332c41ba8cda809f013c2808502809f02f405d80e1056e17240274503967e00b48c44501882a471414582890506301402785bf0c1a140481981f5184e140c6088b3f005a149c5c0919b043a30f45fe807d05ae085413a85130036407a281c52700964782280c4e509ce465a27fc6c90ec913f6293828921aa00246484427885a1b2a20ac0d3051f06240cb845d0225038627284e3017202f421382b680ef19342c5404d82c642ea025c5430a822cfc07085410a8614ec025804f009a304480f801100ee0a0c0ea8bca80ef14ec2a18541009a304480f801b0096013c070835718362ec461e8bcb04fe31fa026c5430a82012c0278077180a013422e80e109ca139c84681f317960a0c13f8357176201946498c3d18923f7c8dc828f07ae473a147c03d0a6a337203bc0e104f609f48c1404b809a11740cb81890232013414785430a82326415b80bd19a6038429d85bf00960a2c5e58cd5005630f409f80df03e61b1c60886bf22b9012e2a1854119320adc14780bd00561404281853b09ca139c7f6908d203e457403b8c090096006c35e8c3d0d5a09d403882d717f901de2a1854119320adc05e802b0a02140c29d84e509ce423480f915d1812012c00d86bd0d5a09d416b8bfd00ee479c668428f8a82150c27d835718362ec40328c3d17960314624802d1f920a64608828f0dd23ef41138c7e851f14ec360915c809f139427384fc809b15042a191c5162204345d0828f239e00bc582853f09f613fc26b8c6b056e10cc05e83670e4e1cbc39c86cd0d86105420b80df024a01b4034819d009e013436c8442962315042a180e1032e139433d84e7180a30dc60d8bb1179609ec588908d05523f24600428f81c215042a1853b21320a3c602853516220a248388bca962303842a0854306ae306c5d88c3d179609ec1428c591fde324a147d1a10a76426407085410a86183429a85d50b7e31641419095179503862a085430a7603848e28b11239e426460881f5051d426627284e707220e1a84ac1f318212c462a0854323a22c4421986ca962347442a0854309f613942738b11211a42546008c9921320ada588d1d1007213ec14785410a860d9c39786eb182207440f98bca960b13942738b11211a2c128e8c5410a8603848e2828f234304345d8518398362f2a070c5410a860384365cc6b056d03868c18cd3051e15042a1853b167e1b2c5e58c1b03e602f40158c1101c2457435f86c68d97150c2a08b3f0a6a334c22e84fb0a7600b40e886e90d961b04034915d00121d945d8804519b9465e649908d1811461633f866d0b65460e8e78cd309f6460c60d8b451795460e27d909899a715042a18c6b19a60adc21591ce99a715042a18c6b056e10b41ab8c0718791c360b284cc89fb31648468c00851f30dc14742b789ca139c60c908d19a50a3e2a18541180a2cfc27e84fb0cea19b41ab8c1b176230f45e580c51f9200f4016828f01d207440b181650dce1c3415b85f50ba601943294c3781a641ca27ed073032e19ec15385430a8213ec29d80d318362f2c59f802d03a21b8437486f30d82457460884fd09c2139c034804b03de09448b244fd8a86150429d80d318362f2c59f802d22ba30441ab8c3d09fa01a4003804b03de08d411e8c37040608746248a23072d457680f804b00d12cfe27284e7167e42345934fed83ea304263fc4e509ce42347f68c08980b13942738c7f211a301261ec4e509ce30f2677c02d232d335e38286bc968b00ec5a24bcb89ca139c8ec40659762306c1ab84e300ca2d6c611909d230a2fa45f08bb9877e2fd21d0c07d04250776297918280cb2ec45c983a100ca2ee48c281dd190e09ec1428c691fde32920eed09d230a330c01d8c5f19fa149c0868d0908560d9c393870519ae46148dc86750322329413f8c6922023f24174828f053215ac03e821303ba30825dccbb106ae4682032c3a11726149c5d8835709c60e8c5dc8c23179601946688cb7007610bc1b387270e5e1ca438286eb0d6645746418cd719de325c13f8fbd18ba08647e48c3b051e15ac03e81dd04254576668852704f6) (ReplayFast.packedGroup 6 0x37c5d88c5f18360d5c0078525009e073c5b38b8316b6304c2db80bf087e00ec8de41cf8286037c5d88c5f0016013c032800f06e60e6460d804f06aa073c5ea8bed03e610fc2db80bf08561ad20e7cbb10a4a00ec0e787270e5e1ca439c86c30d6645fc1328feb168e2cb421f917684cb118466441cf89c2138c1b3870d039d07ce5918bed08561db20e7c42b086a33f20a1c04f06e6002c00780df1762019462f83a51f920a641cc867b0cda18440a183cd1a1d050e33f866d09c2139c2d981430bf2455c55d41438cfe19b42d984e5190a322c21f85ab155905062df826481bf034c0058fe8801f003c6358cba801f003c027800b197e10fc28084e5153a013c1b98392801f002c65f804f18362ec45f08c5f197610fc2938cbf009e0dcc27084e516760e640168aab153a119482e400b8016050c0e78ccf00ca050c00581cf199e14bc06f8be10a4e31ac65d8501017a00dc0078b7716fa323c326814103e60a241418c7b18aa18341d1c5bf0ba107ce01b88fa82831384271813b0282133c661400f8016037c0a18be1006e31ac65d80bd0a02073c6678527009e138c6118cb7167631ac0078cba839f002c0a184e309ce073c1ab8b770776405465b41cf8016037c0a18be10a4e013c8be87630dd60e9401b841103ea31ea0a1c14301c614d406f8501009e0e947d881cf07c233c45f484fd03ea320a0e7c04b09c2139c3778ac9117a1abc05a84070eba2d6c2938554828714d41ab806502863ec45cc4143976204341ab80e301be148c02783a522fa1d743b186af0dd61bbc1f0814316b62dfc0168fbd225a08745b141438a46479c5f48c83005a3ef40e8821d044e09ec61d8c9707463172071c53501c60d5c7d88b1a81c731ac5a385350e62010458d837519e22d348c98b4281bf07c41d24031926224b2005c031039e050c005852501be306c2808039017a07cc1b3872f0d9a2cdc0718b1a81bf00c40e781430016013c06f85250a0200e405e83670e5e1b34375841117ba2d6c071c28701c5037e1ab806516b62dc45cc803b044e2d72018c1cf0016037c018804f0a4a00bc0f98357176201945ad8b99235607447de827b043a2d9c5b182d7220107ce017804f0a4a1032018c52516362c8c1ab80310822140486340df8286002c02785250096306c2808039017a0d9c39787290d9a1b0c3598feb0aae2c6c2fa9031084e050406f41cf8286002c292804b03e600ec23e8b6b06ae140405e836716fa1cbc3948c770dd61acc8cd81cf0aaa322c61685a70a5e15ac03b447d83e600ec00585250c1a04345d8850106ce1cbc37581d105160a0c23e8b1b23362cdc596912316a511f60f9803b0a4a013c0868bb1081b140420641f38016013c29281f316b6306c280803916361036623836683e707cc20640e3827e038a206cc3706ad07ce027852506ae00c428083670e5e1b0c0f98feb164507ce0f983a48287002c6358b8306ae00c402785250a020d9c39786c300623fac5a3400b809e149463583a50016050c280803906ce1cbc375840d03e22fb4208c28903a1103600583a518d607d464241438a4a306c5d88c5f17da00ec63086c68017013c005841102862ec4032810d17f6322c206827b050a31cc7f78cac828710440058039009e149428083670e521acc39786eb0d9a1c9c39c804b09c6155c2aa85f50b4e141c611852f0286104c19785bf0ba2192c23e828b188e2cda283c04f0a4a00e42808367188e2d4a23ecbb917d1104e29790330c9a30d20a1c4e3184602f407181d102762fa46338bf5028611f460b9032881b14940328bfb0076074437486c108191046005804f0a4a306c280803906ce1cbc3618b9f081b3fac5a9400b801607d41d2414397ea050c5ee432f865e2f541458c50865f0a0c1408bdc80170e940f8804f00160cba1d1c2d700fa08f4107432f865e14941b391e30e51002e0278501085e2ec401e832f001610342088c8704f60a1463483a31949104601e8fdf02ca3f348f2440d807a2f645fa8fdf02ca2f740748279018a2f52197c02f00762c8a005c42f0a4a0d5402584e30826141c357840d0dbe002c197840b0ff1103627284e3081a104450b450789c2138c37081d10e1a2fd2209c5250aba157c8f48be903a246ac5a143a58a8230741d28bb1183644d21d2c04f0a020e9460685250d920d9c39786c31fd62c9a1d2c6d918321b2c28080d3009e138c2738b27005633c460a83e1001e2b1c291847d184e30845119178801f014c1aa804b09ca138c27383e110522b1456386ef08261cdc399800f074a141a36cc50101a61504027819709ca19ec27184e706c2102480c82ab20d610848398519003e0ab41da8c1507c22b1451d85df01de1c2c2204541809e065c0c4845d0a82409427284e706ae2ec45af8c5f23ce306460a843f07c22a4a365c4e509c602f405d8c1918b63002364c0390076306c5e745418a82013c1b9845d072515062a08c0716bd15063648c15009e0d5c28086cb0a823082365c35701a602343659179184d1b2e1ab8501009e13942bc8c6b1832461421f85ab15b91b26027845d06e633c41c9454189c2139c1f084eb1591140602785010a821b2414582890d9631ac21c843b086633e467e8c9b13523212365cc6b006e149c65d8b3b191e10c482e8cc30bea40c2364c541006e149c280804f0d92)))) (q (q (q (ReplayFast.packedGroup 6 0x1c9a73bc31d22752aae73b8aab1576117c5574dfd9bfa0f341ea83bb1bc940ae81583cd07aa373a815cf47079e375a80fc2291ce913b634784ec9e7b0eec79e4d3f9b1634fa555ce7708ca2aaa73bcaa1154a118c54e4db59b6a08a41118e789b6b36d410e8d929b17362c73b4fbb8ada0eb27c4cebf1f76382a6fecdfd077a0f3c7c44dfd9bde0edc6fe4d8b845608841138d8a9cef39dc6c8821d1b6539de1148e769fe712ac25b8ade9b7336e47f950198a4e014c03150059d36375c10d8ee89cef088c1158e769a3f401468f4db99b7239f41118d98a00b088c1148d389fe73bfc702821b1d753fc68438b789fdf14c46134fed817a45ba6b7c3b7079a35ba294c5290a4a3afa7f3c5270a5614b47cc4aab88c22aaa7e6d0fd08f1347e68f821d1a393eee10d8f02976f34b45db8d409f3b01440314db9843a36e2031c02d00c53b8e7578ef704323d9a75cca510231172610c8f7881a317240684eb3806e34d2754c52b03a13a4e771821d1d25241e483890d12e20bf45264e63880229b272fc46d201938ce53483f714dd241e483830905e6259a483c8ed05e2241a710c111022e03dc23c4d979bc208a47524d3f9bc63bcc10d8ea69a6f033c2104c498bb6312267cc1c1037e07e23b3c7670b591a5634a85ac99c711a47ed408b8316064c0458a508eef11942588ff2878b0f147ce877707ba0f647c442178f1e085a66ec2f905f6245a669cf2d1e760f047984cd184b22982513c3f915a522ae513914e912f38cc78282831d211b6625986d8912311b488e40d181a2109243fc87f112222aa43fc897056a0acc43f4897912e22320d6c1ad1fb522562ed88948137005c010809a980319cc33c8c0086831a441a04cc98a8e0e3a65dc3c31ca932c62df8272992f1a3c3488a88967f2cfc75c44a1894212cc54f4c93894e2a1a648c547070d242e1778305060e242a51cc2b5147132163488695157d31262ee8a44828b067c1828c4921fe051262dc6810ce619fc3358c5a990315b41d84c17833e305a03dc07b00f2066a63fc0410131319e2b7821298c30e5c1ce846d071d317e042819a98bb11b48924c5ba0d207ba5b1c58116c51d3e347874e8da715bc108428d8246036c14686d302892f3e04b8bce98b30c148994c55818a4652624c19f060a0d0236cc2b50db1311e28a85190b4930f60c1845691d323a447382f312a123a618282ef11d120a6172882905cd051e25f81469877048c17c902a986f15942c54c35838207141524c2d8ade0e823a7c74f09d9309e2b2858c984300b47f8873286ab167c1aa4c1d9cbe10ac72a4c19862623aa60bc4bd0d1a15ec186863921a20d02030c1e500c130561b0835d08a5304e2de85d4982300440f74c0f8166066a606c1a1108d1d3e3a7874d0eea1d6c2ff865b20a130261ee8de8977311645dc8452980b02041094c01892e062c22d41478c6642dc0a34bfd8eea1d6c5e24b638d0a2d8a5f9c4c7214d2fae16b8210979f0c3c34285810982052c85b86389797024c47642ab88ce13e2080c101055527fe4ff8c0e978f03bc22045938b26019a5e2c6310cb617fa5dfc31b04e92eee34484b109d92ee607d84249743062c15546b18d7e1ac25c1c495091e04cc82f4b7da07641125b5c4a3150d2d9e846839680c7456c0314a1780a6285c6594b63897618e25afc02d19011b6618286d88dcb04041544005800a1b922a2c54517752d767cf8e0b07863e625a3ce2105063b2259fce6305063c92383c0cd0e0d2c9e66b895e829b34dc1418d508297052c0bb814c9623048c3aac0db0ea9282e505888b07fa2872448c8910562220a582ceaf1b3e0f0c7594add82720baa376c54312be1bb42aa48c391860fd446d4a7794ee0ff454445078bba141a383c2d904e91b4e38386d2958b1a142ff4963958a258c1578978958f00ac69e4ac585620ad44ae4a3b82d2027a36cd085200a1b6250bc76100cd26361fe898c92df285c18382ef12dd285e4b282fb12f525d64ba8ea90792364a4bac3db0782365a498c07d013923ee0b280a0917f03241394829810a084a0f0c5b703c10e062f48380887f068c21f400da2ea0032283c6850a0d1fe61448c908efb016c7dd476d8d0e454a208c037082101de29780768ecb0cd45e347538a4645f239cc4d90ef91cce0168b808e5303d45df41ff807607fa393c5e921d11c8e18087528e17067c85546df836243321a9c3530ed91b6634b87228d9b034c60d46cb89c625d2364c1c503861b1e1918329025e0baa35ac43906cd157e24083b28703147c28e80ff004a0e0422c4541818203a2283c46517d51406098849289fb06b427944eb8316060c0b6447d80b2066a21fc33d20221d7a0efc54303bd00360068b72884f171c13a440d83820d742a780a2878f136426e8af2874b34fc6a6827f1ac50a3612c828c86eb15d404484c707650d562cd852084cb021c24383b2828701f410a40df83560d42007c53920e1002e005800f01be050c5c483751a120f1c6738c2f07ba343a0a1c00f18d6050c132837519f90996027843f04ca034c03288be84cb013c005843f06e613945d8850107362a720f9cc2f07aa34520a1c04f028610a421f84e109ca13ac56d414381be31ac0058b83205e0d5a06fcc07001f002c27184e7001e037c1ab806502862e2468783c1039f405467341438286) (ReplayFast.packedGroup 6 0x4cc5c38ab106f20614236845322d2457a1c9c53508da0e4a5dcc52f0b652e1e07f818519c504ce07f818519c604ca1f4c3cf172d04ce07f819909ae04cc8ae84d9026e0e0c1f5835f07d2111c5c3881d198e45ba5c3c0ff026604dc1f4844707060fac24085ed0332135c8ae8b13002e1444398839296270d7c589916e8f5b341c1e583d3197a2e1c22cc535213d0fa609980ff026e0e0c2f286710332135c8ae818d08a6124c1b2846d09b216cc1c2d20d11690e0e338845108a904de0cc819309ae1a0c09b835d07060f941bc84d9103a4844312413788b612241f541338cf203fc0c983e908b616f41b0845907ce11a42cc84d92422447a07fcbb9182a1eb4236836901ee30dc07f83ed07e247b42de8481187a046a07fcc3706d22ee407f86210f5a0d74222844b070a32e41f18cb5092e124409b81330c9633cc0124cb98c42135c7ea8b170d06192c0c78492986f466c26c881c962730f4587c535023503fe3d680ff08d6174a08dd1e1197103fe8cd8bb9182a1eb41b48c37074e2c3c30180ff162e14bc2c840ff87520e9c1af836909b2166440e811b157247848d580fe961f0da461b919b1772136407b8b0f0b3247b46228ab90902465a587cbb9186e0ea41af919b0f5a135c1f8844508960e1458b852f0b9e147c2dd915d031e2c4c58784930866135485a8b02a33711a43d64b17a3c2466c58783cd162d03fe689848123da03fc679cd03199a10cc1e78bc9007a2e5a61bcfd5196a48442cc8c3719e547861e583d11999466e26b8683090a32e68cd8cc097731eb423687ad08d22ee260ac59f07060fc25dcc4db09b22ac23d6c7ad23c219e45dc85bd20892ee633c8c1517720f8c65c921106a947863d684db09b20fc41bc9205156132e626d84d9240a20da1b4c53506d130f61af852f23c11eb626b84d90f5a3f541f8835f074e0de41c18cc706d232e43d792130a4220742788481187a0d92909d15d0b7a484a65cc7ad1faa0fc41bc8cc7079a32e2909c5b9032a115a65ccfd507e20de41b484d7161e32f49098cb908a21224341521389ae2c3c8ae84291982121434185e50ba9331e26c85350a5e16cc3d79213198e16ac9028ab8a42714d429783cd0f5f3334686842b086a340c2408d128f5b13642cc87af0f5a14d4297921109020f8c27883931572465e8d59197199946ae1e691aa8f5b1ebc2de8679182a166c2cf87ad0a414846297853522c332d4679ccf3076e33323d7c67922c2114a3d6c5990cf2005c39887ad09e206b47ed84c30136060c61b845907c637f23d6c4d92216207220cc7af0f5a483c908867906aa106422b52118c4a1a0c7ea85e9074e1482903c17d0cb2481a65ac3bb079a32d287ec66b0cd243f2907c5150a2e0e0c8b7520d880a2ae28b7c35507d60fc41d3819322de14828b0c67307c6458422b4455831a0f9424b445388aa114c0c9867907e1482e0d884f8987b40bc2f28c3c96d32da429052098d3a4812903c30d01261b72902c1b11fb5480e1f583ed0cf248060c9845aa23f0d5441e84050f651bde1f583ed0ce61bda248c48f092219cc88f50c38272430a8ffc4dd159a11b454b51fd89b6136456f51fb89ba136456d51f98dd63aa2674ccb5079633a28fbc3b7077233028fac3eb1faa11141c1818d0c4a125a600cc0107d5189631286290a4147ce2cc8fd4a3e315ec68951ef89b6137455451ed8cf20f8c22d51e9889a0f940cd51e3888a12042af8519083d2e361e883d50e6201045c651e18ad214828ecc39b06d1475e1e98b96a3a316bc34151cf8d3a13c28e6c4df09ba136456683c7238716648dec6a10b6546e637486c1000146de05a8000a35716ac663519f80fe02728cdc3cd1a25465e1e58d12a327004c39851878d5e461a811c6a70f29049e01e8165204501d63798075040a049c35651458bf2156a7d6c5991f5a45128c4c40707fe28228c2c6d3234a3f528c1c5cb0b9a0d528bfc3370bce1a0a5b2c08916c945de02f917689e706c4279517d802e008404e4fb39f6607ba5e5c095179545de2a7838aa2df17b422c512b85ba44aa4b6c5c704e117162e285c10d050b564b682d4a2bb16ec2dc86829157068c34888ab0689456e0ce8315012205228abc5370bad454e31182ea940f401c315857505d128160d1830b0685280e27284e309ce2814503840b140544ee368871b067917862f185e10a4144962e59090a2470b0c858511d8bca43f61bc879303260fc2874c255210b02c42d19084a1ab0ea41f950cd86f2452263cc65102d92da601083b28cef023433b80dd02ca058c329406d96d20f3c63c406b8bca1162000c06d000201aa1c3c3871922431e2a58682a15b40fc0b645398a720dba27ac6a308ea13d2855c0e701ca0ce4845819b025a42d284ac1c10499421e1ff89f6a10b0fbc829824c871301641c4507183460d0a7c6c0f5022127967ca84311f1925a60d190ad016d255e2de841e91a323444f2895705de25a24f2c30305e22792468c97311a227ba835d06b12aa25c41838988a0d741ac4f6830b140141ae181831114e541761108ea498572544615895886d701141b5400b80162e4a826c1b108ea40be3518fda8d6f0b242ea41cd8d6e0732488c4b30936244235ac02b0d691df6064877c8a5314b42944c978d1a325a1bbc02d06ed2fce3108bf28dcb17c4372472781f6)) (q (ReplayFast.packedGroup 6 0x51e09b80cb2242051c08d852f0c86160a0a3c0cb026e44840998535213e2e342e78643028d04f68d587ae826f032c1a2869d02f20ab409b85f5026619a42e78341027a11cc8f743418a6a032c1a2817902660d041ce91ee86830ab41a0434589b2136c0658ab109b6136426e8aeb0cd222420bcc1370bea04cc065866309b605e432c84dd09b20e0c5758ab106f243f422e85ff07261dec2e78717068a1a7c5434383826e032c34e8834868319a409ec46901ee06c45be8114826f032c09e866909b604dc8268891156904f626d84dd09b22bac3518aec826f032c33584db09b22bdc304911d156104ce06585bf026604dc351869d0d520d0422e84690cd2198c26d81790cb213745778a8115da114c09e84dd09b613bc5404341819604dc354869d0d4604cc2df86690cbe136c0bc865909ba0e0c5778a8115da13cc24c8453068213be15682b3217a290a229c4db09ba0bb418682f512663ee452f43418c6643441a04383819616f43349044826f136409984db019619a433585bd09ba2bac09b8379156104ce2de80cb0cd6199c33484dd09b20e0c09984930a02062c1d3845308ae1eb456d8935097a33ec216842b1782427466044538196199c33585bd0266124c0c683f10a320d8408d86430b6210621d3c0cb06df1a8c34e85d286c30e441b4413381961914333813306de0e9c1b086090ba50e9e35085d287070fac22a8fd486c3137426c8af115ea2b6c2de850d0a3228a42c4857b06c2125a1b7c0cb0c8a1a8c2e943618f5e3434681909d085a2f22099c0cb0b7a19ac333866909ae04dc22a8fd5090e4114322866f09de04cc26a4137a4020fc2099c1a923d1032e26c80cb0266114c09b85bd06c21adc90143618266032c26d84d915be04dc2de836f08a604cc065836101ee47b21b0c5b90b7e135c26c915d24263fe419b826f234e2c1c5848a5d147e0b3c1488b0d13522c2a09bc4530266032c26c86f706c20e0c41888cb06aa47d41d385210bda04dc60a48cb89b204cc06584530a6a2a841bc83968707114c09980cb09b20e0c29a910b15410e0e22986f706c204cc06584d709b220c41c1436186c20d7c1ae8c0087070d54907916f0c4a14841d38fd503320e0c34146f78266032c8fe436f8266032c26d84d915be114c09980cb09b20dbc37b86b786f22a821b7c4530266032c26b84d906de06340cc83e707ca457409b86710bda124c223883116250dbe1d38453182a1adc33886730b7618841f883791196005c288836f0b222c5a465c35f0a4230f429a8b168d6f135c22986b7182a0e9c1af88cb12362c3c290491b8266032c26c88309197135c22986b7182a04cc06584d9106230f235bc5bd0926062c0c791ed22b9114e09980cb23f510662978588826704cc06584dd1ff62a72099c4691fb6060c0c290a1035a406c09990cb0932032c26d891b153e29ac2619207154d04ce86580cb09b6135c2348fdb030606140c388cb0832484424088af06f2114a07fc4c32195032e065813301fe136c26e86b709863fec55440cb819620d62fa85d28d970f541e78ccc8d6f432c099c0cb0bea03fc26d84dd09b22bac09986b70d9624d441985cf0a6a14bc08d48338b7616f428046cb89ba136457a84d7097e2c54365859922ba2ee42e746cb89ba136457a8af1188a47c235bc133019617d435b8b2b06c91ade26c84dd01fe2354202879515e112465c38af0878f1cc46fe413389ba136407f80cb0bea0f1c099864b0f2a30dc578413389b6136426e8aeb0c4220cc41a84d70ca604cc29783a7092224d425e8ca31826456453082f91431124631086530a5e04c436585bd21f214841aa816f030a061c86383f0878f136c26c84dd15d61884327864d0266046c29a909f02fb2e340a3d1d71a2504ce5c185bd0921032e07f865f09b6135c0be81790cb2137426c813315d620d441983c7019624d450c80db0d6e0bb40a38af50c42460c2e585cd0c9e2c745c190f9074e2c0c5224b1d8c42460c2e585cd0c9e3f745c1818f074e29160ba8682828b05f432c82ad028a02d458e46b78266137407f84d9019624d450c80db078e1adc5d58a45211203147d788d5166a02d45b74a4589b6136426e8aeb148a3f24627825914c231b609c862d05cd2a0e1648aae8d6f0c4c1828af51506172c2e686b7155f06bc1a846778f1a1c5c1a140cb826603fc26e84d909ae136c575883510660f1c0d4867715ea04c450c80cb18da31c42eb8aaf060e2a0c16480de98e3137426c85bf0b7642241738a4514c20bec12c8c4e98db03fc09984d909ba135c26d8aeb106a20cc1e381a90cee032c57a82ed155e175c2dd84d909ba04cc07f83c709ae136c5758835106606a433b8af501960bb455785d70b7e42245228a19135e0e9c0ba8c3715e216648ae8ff919a22c2261bc4dd09b22e1e20288d4955f137426c85350a5e30dc8e68af1170e340c2198ccc819706a426d84d909ba2bac09883c709ae16f4211905f0bae4224065850b0a5e47345788aaf0c5a0bac8a680b1180919de0988621230617345f986cb098e0e9c87c817502de05b4341864d206a427c33b4c3789ba136429a852f239a2bc45c38ccd179232ac87c81671a0610bc6894b8789b213742be899a955f137426c8a6114322914138825918da16ac63841339ff603fc26e904d155d03fe26c84db01fe) (ReplayFast.packedGroup 6 0x5ac22940b9879a342c61c80b8818f0f3468580b9173e2e1205cc3cd1a1646345f7917518c600ec29683cd1a16327406385ad0b1209fc11281d30dc21c0c3798071059e08140f085630a0a33dc67282690b7a120405c8424818f031c5f7917518c632741e68d0b0a5e00ec2968339170a451c61f82cf0432078467b81d18b7a175a063cbef22ea318c64e827f007614b41e68d0b06c60ce4317864b0b5a2e1406e914703a230fc37382cf04321c540f0831719ee04ec0638fae8b5b0f646824589979a30fa2c1c195030e07dc08c457f84b23c122a9c4e521d914e625e8c3a85b3025c36e40c1818203a4082909a84ef0b6413b45038a1214542eb44fd841e020462f42bd857a13be2f3861089bf0f4c1e88dee89bb0f3c1ea8f9889af15a41d9400d801a2d6224ac51b0a221642248cd9f043236fa1d3c3cd074d099e1158d8e84bf0ef47cf425d8afe1604574425b838642520e6cdb51dee3abc10d8dee8373106c5ef825b092212543bc803303722ebc62b826f066e0a0c26b81cd129d06e620d8bdf092a00cc3bc849104b609bc0dc8335066e449c62984d7039a1f3c4a7825d198a2ce402882670aa507360dc825f04b207643e581cc89af0cdc19c894304b2251224ac25b08360cd41998b7322ea03745ff8c5318660b3c5928c8c8923106c26b849101b9096e20d825b01ba135c5d78bdf066a25441418c5684b7125420d8bdf04de06e419a8337067212444a387d303b213743bc8033224e2544629825b0d5a1b845fb8fbc89bb0cd4248841b17be2dcc8ba8c5309ba323413f895089bb0cd41998b2489230cd4248449588360cd419b895b09ae125406e44d788362f7c046822922ce2f346654495866e0cd44ad84918922323420d8bdf06660c840b18b73231a08a4665449188362f7c113821919962f346194453850204fc47e441b83ee0fa65098c02874f0f3c1e58e08868b0d147328f9308663e8a1a2cc1d087210b47c7407380e62fd40f9c6cd03ee41ca0dbc0470a7101ce5c98073036e2d34027852703e610143c141b79726149c0db91e719d601cc27084e703e60f841a0c401131507ce039804b0aaa1d8c3758733169906de5c781f3077a33aa039c1b719d601cc1db8cc2836f44b4621821d068a2f4468a40738a6a01cc68a8227045208746528b8f188601040db8cdb0726140a0dbc0731a2a089c6528229171e087462191e719d614ac1f081b707262f0a0dbcb4d00a631ac67e85350ff2321c20a8d090c1a280c89b828318d101ce6358cfd06b206dc5118b8f0066086c1128c43194a44b42b5807719d6169c5c9800b06ae01cc293804b0aaa0d043ae86ad00a22d321c9c07d00990d1610e8219239634521a0c0bd017631a464c8cfc864b1a2c15a874b0e3a2ff438d42ab8d1227fa0a3c5270e66438c19241378c6219742d6411b8672168434140cb8342403a035c06b023611a426e84df019601ac08d84731525046e035811b00d6482409b834109b6137c06584dd159642740be84d2826f01ac06584df09b613740a38acb152a0d041a281b1205e0aac622916101960eb480a8569026d0d16065864b22c2405409b434189e601aa0a3c06b0237046c0994145898a13f2099d04d0ba5046e34e84c309e101ae26f84d9019604cc26e8acd00d611ac2f284db15a2046c822841b028a0e7402280e8828b136426f80cb00d62b2426e84d909be032c56680f7026611ac08d89270226045c50481af01b629d40a288c080d7137426c84df01962b34099814700d6062c2ea85bd0b7211b422b413d88da4112035c1470196137c26d84d915a220b441584dd159a01ac099837f0c4a0d0424b813d002644441d84341828e304a09ec4df09b2032c0a384dd159a01ac0998731027a11141ce413d8196137c26d84d915a21374566882b105a051c035813306fe18943988ac90236124c24b84d50c96191409e807f026f04dc1f48ccc827b137c26c80cb0266136c5688c810b660d0409e8ad280d7137c26c80cb152e136406584df09ba2b3403585b918b901ae26c80cb09be051c26e8acd068203dc03585d48683137426c84df0681046e26c80cb09be046c1a2839d152d0d1626f84d9019647fa1a0c46d159904de1ea81368237032c26f84db09b22b4408d84c7028e137456683690e62004c1a0846b0b9e14642dd85bd076226ba1a0c0cb09be136484e84dd159a05f607b81798352044a08dc11b028e3ec408d909d09be136406584db15a2051c0be8833026220b441581790a260e9a08dc0cb09be136c26c8ad1106604c40a3882d1056137456684d7068a046c0bc85130bda0e4c0b88fc7030e230489e840520f62b4c235908306822d542e743a782e60e4e3268590870b19dc3184383835205b21a2c0cb09be136c26c8ad1106604c40a384df09b2032c416882b09b62b4408d91f702f2144c8058ce882f3189461e8494828f484429785350a16032c80581470a5e14d43654147972e04de1e68b748267032c26f84d9152d032e0999211026614bc0a380cb02f214d409b8669023612048224133828e032c0bc90fd074e13641c280cb02660d020bcc17909ba0e9c26c8133019612441a0c6a10d36173a0bcc3a709ba1364065852f0a6a04dc0a3811b0c8a2bd49088adb02f21eba0a3c0cb0c12051c34d85d282f316044cd4147819618240a386450ba5))) (q (q (ReplayFast.packedGroup 6 0x18d428784ad106d04760e281c305c6047409787f10c7208040ec80750fde013419880210382005c40887fd0f7e136c25687a50132177c04886db1b4a0a4c6e1420183b201d43f781c503860c2c18a825b126a1efa0ecc7b703b21ffc16087f283b3013403a87ef0386205c0ec880d05e207f40e28edd04b21fea0ecc7ef102e068c02680a500ea0cc40e280210382070c00b863905c61fc40978839023a1ffc04c87c509b60c240488da51b860a4414989ab067906d634590710e161e6203ac7c90fde1f543f187cf036a1ee403a870b0e361d6c0e281c10fe609a439187cd0fb615fc31c87d080eb1c2c38c870f0e421b540cf87c900ea1f4431c87db22661f5a0dac7ef0fc61f3c3ea868b140a1f4452f82ad067e1c6438787c900eb18643cb8075057e1f3203ac04d038a06fc0da81c10386096476e8e871d8a3c641698d4704020764399802d00ea1b8252fca050fa21fbc3f187cf0faa07140e087c90fe615fc13487cc8aff0abc2bf4a05838a070c49a47cf8faa07140e187cf061a0b8c09787b88fe7147c28885d0858307140e082c104d11f3e3e787d483c3176c3ab40038b6e000c0f047f1838a07040e182e505c619c45d047ef8a3e144418b85d0854b07f43f04183838a070415c82a5054619a40c183508fdb06bc83047bb8f761fb43e8830f0f791fb617b82f90f711eee3e487f505fa1eea3f5ce1b04fa3a3a3acc1bf0382110214ac2d105260a543ac47e988ca2eea3f3d16d0fcb454c190476f8d162812179c7a50f460bcc3cc46958d2a1dbc64a47cf85ea1f421e3c3c70f720bcc3e843c785e20c243de425b8faa205c17f8800809b0134128825b0a3614442c6917d00420ec400b83c68f3b0fdc20287aa84b702c42d1825a809b013412a87eb0f3a44643f6479d88061e723e3c69b0f291c8e256872288830b2c0fc404d838a070402687cf0fcd013602687e480ef1a1c2be8630809b1fc4164831714be1fa412c81c5037e008428d81c3002e1f1c12987ef009a39cc03b8e8f0afa088c3f984411b1901363f787c70a3629841448a6b00ee0132535c7c7038a00840e1821d0afa08a471287f31b5e103c85d404d838a00840e18e311dbe086c0268dca94c3071428d81c31db601dc10e8f108fe3298452f87e90a3e07140df81c30fe20b143f2825905623c1476d8e8520663c4410e87c694c3297c3f487e505ee1f1a52fc1c50386297c17182e50302199c8814a5f8636207e28f85110bad18e609c881e8c6f18e432a863694bb168c6404a458c0618243414a43957a247c2568ab0945710ec2198f508aaf150c293855686cf00e41b34a298bc615421b3ca2b06cd28763458c89067d129e25384bf09662be2504c1a1033e0674453481f838a070c31682ea8bbf067c0ce87a48a1f12e431a435d8bbe0d721afc4b318750d6e1ad850f06be413440f4a038c9616424ffcd1f176d1b6e05286db22b526be18c80de931b0ad4455495b835e0aec4ad4975835e256e34f831b06a1209e3358ffa9037089c0f045ff8bba0acc2ff42d9824a12ac18482d885ab3d9c1db8f7082ef05dc16a46b18cce13da28ec6b100d1143e28e850f0ba9113e22785f286bb102c5e3435b86b60d741cb47a99f9607e21afc7a907fa101c40d835f104d25465df9060928f10b47c549458852393205fc5b7017d250e16585ac8e47185c34586328e231c4439146dd81221b7237ac1910d05158e1148ea084d3179c15240bf817e0b3c13486f50ac524d609782e2883b10747a049339f3624cc7c183c91bd124ce1e083db1bed0d7e1ae835f121524ae18f831688830264207c1ab063e41820a4c093029103b6076840f088113d60d884f492373e942198e66921716641f548cb81623f5a448c2510425222e864836b02d920ce0d4914c906325d4582482d8a5e16323e9c6090d5517c62f8878f21111f3e15d9080819712cc06547cb85ea458a3d7c49d096e12bc49547ad8aca159c341478380f6303a35cc52d0d711dee34c86108ef3219c4c689a2835b1a8c0d6474b851210e436547158cf219ac30843ab81560eaa294cfe70a523abc2918eac8e07172c2e685208d7300ec35c46f7943a100c44546b98d720d9a15ec6a50579080e35991de800f001c10144dd89ba1bdc70546e7879a1b9a37bc4dd079a37b2373c3bb1f0d1b3670c82811d19115e1fc8a74883b0f347ab40fb86ba0dfc07d8457083a14821d5c3ab1fa91b2e2968b448d6f166466445f181ee17942378456820317c408046a9835e3e32315c62b05d519de2a781f51fc607ba331cbcb10bd197e2b88485076515d60448575042519662e284248c4b14d42eb45bd890210922d6c477022d16262f391228a0b0c4c31c414982460c040a443178d4a2a0a10bc2171fc504fe10780ab2309031e28585190bad02e605c8d05027e0f4468540b9862e2e1405c8c9d02d2031a18bc13f07aa342a09fc0b9231a3272063c333066a02e41908c9c817302e40dc8187031e0bb418b8bbd0a0a031c09f8c0717091416603816a818f031c19a833311fa23fc1788bda818f0c5c5de8281018d114e8c7890b19ba241218bc0b9213a06e20e9c9eb13ea0bc44ac40b98172031e8ba8c6281730f3468580c7011a02e418b8c9d179a30fc16781d2862f0cd40c3818f06660c8463c832283a702e45de80c7011a0cd40c3818f193a) (ReplayFast.packedGroup 6 0xa2c63b42cf97b22e741438bdc80070b3c00146a9925a24bc203884c8cef00dc87246579332127c4c846398962126c4d0463584a60c8a2f0c5190a1a16322efc5df077217822efcc2f0bbd17862f083cb196d17862f083d314462dfa027c05100a6013a309c011237d17861e883b919e9177e27184e7202a33c42ef8ccf07ba2dda2efc3d707b22e622cec46520f915fe19a84e10d3a188c0ef455b897e18ca26cc68909b2411c3c387810eea1d5c2d485fa8a3716c48e84511827218b460582e70aea3fdc86144958932432a100c2390cba433a0eeccef0e65026e7308e5b1ca1008e1a38254802f01d404d804d046a125440f864f04aa01d40118017063e06cc07489430401026e24a809b00ea147c35081dd0f29125628f85110ba9080641187a7080e207204dc55b04021e7424a851b04a6026a28dd11907f2206224ac82f104620541fe9115107908062ad879d04020fe441742018a360cec2ad859d0d4e42a424a91070401146e2ad8021002e02640e181c5067601d4194832122a60604010851b0c720ed434d857f0b3b0fe4201882a8aff01d4288801709ee1cc43288dfc8293067426081488ab71eac3ce87b507ea1ecc88c87a68ab30a8c089447d80ba11f22a3c47717a515161d5816c8a43199c883451798460ecc2b886528a1f06a483a816a89f702bc01244f9834a1dda26dc0410139105e05e8416842f085c8bb86e4895b156c27d8558882300ac03441df8a8e431a037c70503be1ab411a806e878f1cd42a2435b86b61c0a1d5c35b21f50d7e1ad912486ab0d6c2f0433186b642aa179c35b23050b961ad8eb881170d6c04542e386b60d52169c35b21690b461ad859c85830d6c84842bb86b6420a152c35b204105d61ad817481470d6c05140f986b603e2151c35b14a100961ad8024852b0d6c290428d896218ca13bc18f0de909a60d0835e84b7017c33b4061815a0182100c6c900e907660668276836b0aec35441838a4e10420bfc59b075505de1ad8235009a422a094c2b1051903fe3428bc481df12f47f940eb833e316203ac04d02ee05fc0fe80ef01d601d40e190a901fe1ecc8be818281ff06d4026817702fe07f40e180ef01fe03ac03a917d04a636cc3d283d302523bbc26387b0836b01340bb817f03fa070c077917d1b6602d46a1417f81d601d485487dd08061e6a0bbc1c5038601d483b87a301d642a42018806820305cc0b88fc3213a0f12077c0ef02020bc417787c88203040407787d505ee1fda077c1c5038601d483b810101de2002080c25301ff03ac03a861b040103be3fa83030fa103ae0ec80eb0f3207140e1807520ee1ef40268021002e1ee404c81fd036903ae07581c5038601d483b804d0042005c077879b05e61e8c04c81fd012e36ca077c33b01d607140e1807520ee013401080170f361e8c04c817681d7040487a835b03b207140e1807520ee147c0df85110042146c28b801701fe11ec04c80eb0fa2024469f8b691bb60dc41db8dd881d7080407f825b03b2040414a812509b601340ce80a5038a070c03a9077066203ac35d817f04d21c6438087130f9a41c419e8fff0cae0a443af40eb838a070407580ef0f9a0a8c156833d0e421b543eb8c590f9103be07787d9036211a427c42958042005c04c82a481ff096c0808021002e026403a869d052a0a9407f87da854b067402680a5037e070c0488d8b22810a5603a869d038a070c83b80ff100909a602680a5066207140e086bb02fe1c643809071067a195c34882ad047209a4152880a85270edc6ed425b838a070c03a907710020134010801701321f540bbc1fd02ed08de13f8e1c83c3450c808823a82030764080411d87b63b42080c2930fba1ee40d081c5038601d483b87d10246047401080170f36026412d82d30202024c6e14101809a08dc3cd80a509b20cc416881010f9a0a5434b82530fa9040626c804d066207140e081010fb2094c3ea869722860b0438c81e10fc10b4e00b802101321e6c3dc81c101263692149c11d038a070c03a9077009a07f440384030f4507660e281c300ea41dc3dd411d83b20474129825b8f361f7420387de83b304743ee81d9023a07140e1807520ee01343ea87b90f360f1c09180a52286413c38c4201809a08d412a41d9823a07140e1807520ee1f4208ec1c5038601d483b81d9100e080408e8800840307140e1807520ee1e8c2038253101107660e281c300ea41dc0108017013204740bb87990f7606d60e18183812a36ca0bbc1c503860bf476e8db301221e940c187a104b21e7a08ec017004202640e281c300ea41dc1e38db3012e1f0c20187988137204c3d283fd101d01d60268075013607f410081c302ed026e04d811d03b212ec401409b83b201d42c08075023a06d404d8201038a06fc0e184951a7e3a9c78d8f7d02ca392414187f4836b080403a804d038607f40bbc1b500ea16040ec409b823a08040ec80750fde01340df80210386005c04d87bf0f7a07f40bb80991b1505de30c868b0f9605dc869409b823a076403a87ef009a026c400812321b21c4c36a915b0f49026e03a81bf0386096c04d8d8a84b70764385871b0eb6080431b41b5892a3bca08ec075023a076434581c503860b8c0c082e50cce184c0978639040206fc0108017013206d46c5871b0eb618d424c84f704b61f0424f87c284b7)) (q (ReplayFast.packedGroup 6 0xa8c03147a1889642323cec4010f391e7e2b880648f3b100c461479b85063c42305c6050c1601923ccc5f300c91e5e2b582948f071944194478185b60c823bfc2db00c51926320864900c9181e303860f00c91dc651682b114e11dae04080b28ecb06a40b5461d8b22187414a44e789ce3cea3abc097012a21223a9c1050216018a39ac397089a0e72397ca1312851c960eb826f03120a7c1ca829489cf139c7bf46db8e4a1b6c486472586160c24492436782c2055c031400988721ad41b3872f00121b0c2084723851245c2389c52f14051c360d4873a8e070a8c1bb47018c8607ca37ac1f305291b6e18a8a728d9301442a1916a8d7f01ec04e46bb8d42188c2c3835500ca165c1af46ad97a614bc1aa46838756018a33fc0c50049074629a81d08cf70ac4518467792c6253c4a982b3111919d642e885b056621a2336c56b17d5171e2e3866d1be6086c77c466d843a08a46db448b891609da32cc2270bbf089470245c79b2a3ac41118e7a8b8b39fc6cd82231d79127e25c849f123916de0c290c48b370cdc07a806289df0b2c23a86a309dd155e07b81a9054a04422a0c4bf20a114fe25f86368a3705dc12644fd847a15d202dc05b00ae018a275c18d20263f0c2cd83f089cf39246b38f6b00a60adc35e86c30d7e1abc3b186e30e4a060c75384e7001e3d9a273c52507ee32ca1a0c3f70681053e0a7806289cb021403144e3835604bc18c816a89c30b2c08b43af87620ebc2b8849288fb14bc13080c70b7216ec213858a8017002c23e41df8016077a213c00b0a3510560058a448787002c4b643b580161e0a1cac00b0f590e1e005865886ef002c41940c1801603021b9c00b149d0d6600584fc8237002c08d4357801634da198c00b084d0a96005833080f7002c03d428f801617120f9c00b22b907760058386839f002c7d9419b801645fa0cbc00b0a81064600587648313002c2e3411580164532067c00b019d038e0058a1e81c3002c3b540bb801641a2039c00b054901be0058ffc80cb002c34140638016066a027c19f060a44ec075404b835213ac08a400b8016012c0e78b3a8097038c005c06f00160ab40cb8189022207cc069835701762d6a005c1f30cfe19b4273800b009e012c5918b5b00c62f840c88cf117260d5c5f28be901a601cc0708bfa80c707cc025800b03ba2e4c0868b9d06c6018a025c04b079e013c0ee800b009604345ab8c6f00ca1b2a025c00b03ba4684027800b01a60d64039806500962ddc5cc819117262dec1bb90e30ea5012e032804b199e06445c9828f19c1012e03287710dc61acc5c9804b23d50d66027835901a6073c59d8cf1168601cc1dd8b5280e7177c8bc8072839f013c0e78b1a86b3002c0ee810d163d073e1e183db168630bc5a940bb8bbe3404039406380ca2f842928fed18d62fb2027d1e7180e07cc03280bb168632dc5f4852d1726012c0278377039e018a05dcc07172607cc05d83b717c102ee1db85270096019459d80bb06ee073e37186b3080a155205dc1f300ca2cec5f0804f00c5002e00580bb039e32fc1ac8c0717110d6627184e707aa0ef46878c2919cd073e5a481f317e201941b1852d072a0dcc8e28f9d016a073c5c440bb83e62fc45a480bb1725073e27184e7076e073a05dc06509c2139c02583770a4e1b8c3598fb50aa9002e05d835903e62c8c03285f51726002c025855721ca19dc3b1803b163e1bac59d81f316460194603918116361dc45a940bb81760d66032888d06b2019427084e506e311942308a1886b3019427084e5065f28442318a0c817717d4032819703122e4c025832f204a02ea197c02d21c90a3e05a901883bb07cc5ec8b3100df01945c9800b00de0dda023c04706e106ee28a85d48323139427390990722142460f406580ca177c0398fdf032226a47f4406f8efe06f2032c1bb00de177c0398065166e2c8c596828b163e03148ca835716350196032800b1726064403785df00e60a3c0ee8357176204346328c5517110776635819100de0a2c64d8c9f0c1a1aec29a81bd03ba323a147cb93009e06ec635819100de2f545f680bb17e200ac30691370a6a01a45f081dd8d8610cc397835280cb019420a80ba80cb2e4c14780d30d920194027819100de0afc7e481dd044e31ca167c42b0d7106f601691b4837707dc0c8c6ad00de312c2ef8073032e19ec27184e70b7e002c0eb82a91f9209cc00f8191059e193c46b850b0a6a14bc1da8c7b19160f0464141918d5a01bc62585bf0cf6065c00581d7055209cc00a81d480df01bc140827f0177177c03984e109c6306c5d883570e1a2d6a037c257037a1ab433a81970312064436d80d301761bd463b832f05ce31ac64d8b370b6e00ac5c9800b02262cdc028804b0bbe01cc6358c9b06b2183429f91910a3232b403486bd037601bc61846f58bbe01cc32791508db71b245d885df1fbe01ca364cbad0bbe01cc27084e306ae1c345b846ad80161ab460d827d050e075c15685df00e6138427186c923a63142364c5370cf6065c15485bf04e600547e546bb8bbe01cc81885d50b7e3142356c00b0d5a0ab416785df00e6193c27084e3099e2ec40b4828904fa2d6c5ea85bf0bae098429a8bfb07b62f82356c2ad0cf6065c0eb82a9055a177c0398fc91fbe47945ea827917b90b3e16786ad174e0a145d646ad8512) (ReplayFast.packedGroup 6 0x4c10990430bad1fd631f84148bbf07cc8ab4595802e16542cb835a870b1a2c1c244a18fea12821e3c3db1ad501561e38054870f177c1c34ab581060eca4a7c5910ad213541dc47018e0218ec0ef894e95533efc6ec8f6707ba3d8a400c4d5074d1ade2d9839700161ada3eece931e8d1dfe3bf87dd1001245e8158917154f00fc8cf48c9a0b615521b8c8c906e2235423088dc91b33cb41eb8f3a86e3119422f88d8865f22341b8832e800b00147de4917922e3cf47a34a9f8d723cb254ec045032d2a5e19c8320952b1ef4032420b84160932197c32f1119033e0678062950f16ac2564a798b4629e22e4ca870b92089c10e8eec950f2a1c75d4a79816209323f1d0df05291f7e03281df0be51f7611082271ce91dfe3f18e9a84cf099c53c87df1d3509261a6834b05ba3094369824900ca0a843bf426794f21f741334a938a5e17842ea4a8d8482319a543ce7d04423a822f2c5e517a52a0e06682e89503032413a40df8d4a037a53ccdcd1d2208a479d4a73880a10044444a6b85c60faa253cc9715f503de25384b101ed251e4f382f5144125161e78f668bbf177c5398313121910de1418f12879310b47c083c91bcd026e72d809b086e251204dce5b128e026a530ce4f1cb210bc7304a27844a382a32ccd971efd177e183830512490bee52982fb1519158e2ef85630cb1137e71182831d950e9e1d384de925b1014513445788ae100c1fa88a288af115c45344df89be3e5c1ea8dea91fb0b4412648c791fa231c46f83ff15ad231e1fd8407118d03be077892c8ac708ac2b1421f9b16087a52fcd7b077a390a528c6b70b65293e4b68ea4948b3d741de8dd89487093451cc5a3199128b65b283ee943f025c1184a1987de423250bc15f02aa018a47ec8e315fa0ff456c40c9819223f23d3c98d01f91e9671e8e9905063c3a2dec7a50f4e0f241ed8e4a8b1714bc1ca863b0b15157e3cf83ac8917157c28c85bc819f122c0674a0d996216fc3f9c0cd01921fcc1384a0b8f3e0eca502c35b099d280e62381f28f3f15b43cf45718ada15c430349f589021082443ca0b2312221c1fd888893570c5418489f4934317340394997932e218a4cdc99b0ae9267e6d083d51d951ed619b87b4933b46944cdd1491fb1265e4c98407132920f634c883c932322948ea88cc925324a442983fd1275263e17183f0931b14bc32183950b1925b64b6828b04fe38ba4b6cf190506391a474c4611319156e189855a851b1a24146482f830a3fd2152c1a90549202e40588e88fab1f54417480b8606202a2ffc6910bfd1f3634687cc8f2306843c8459d8d1e1672030c0f300c11096240850b0766007c2868424929f161c2c28017052902ee0eb80ba82530be409446dd86121b72282c6850a09250e0d490ac92733d041db8f4a926b37441de8f4a922f0f341db8f4c9207387c1418ec681f30a9c61a80f88ae701d4169876487730ee42b947718ee20abc51c48ff9e760f3479648fd819a018a473c01f026a4672409d0ff0295051e0a38d64870f24044f6830d1401051e7bd8ea3028e3da2067c0cf070d15ce409904b0ae5235e4b88987056a25522a9c5e50ef50b062c3869b0582028c2a947d78d36075c13781c10fad17b62f68064906f256441b895290b725bc615482f905e30644bd4325860e0c92426c69b0ca520f61aa863b00c920e61dd8d688907120c2654837861a239a419c6730ca520be183830511e5207e348833e903b207440f89a508c2266a40fc81f08be267240ec997103a264a415c3cd07aa37623f2c7e50651208e8ac84230f9502ee13780ba903f119440ec463131d20660ef87be902f12142654815894a267a409d04b1bd5204679a8e95044a3742407c7d511fe0c2c481480d85fa23fa405c2f1061223f2006c00d01b9202600f8b78900f09cc36343b987a60ee41e58de4900b00641c745cf83e6173a155c4b905551fce19a80628fe31fcc11387f3043a3bc2250c7f11a81127e521849f0942249207bc49b1271017602e80f7071d1f863f08e708fdf1fbc10e82271d81200e29386c88fe31fc46a248019dc23a4410e8f3a8fff19a45d247fd8a260e3a3fdc3bb1bf51fde10e82291b79124629384908feb1fd469c82211a751fd610e82271a851fce82e8e80892300b450b421f9a7e124410f82251d0519666cc86591bb91d1e28487468fe308646b345c98b923bfa3f7ce6d044239ba3f1cee904323cea3f0cec304323b522efcf790bbe3aea3efc2251bad1f7611382291b991f6e6ce82231d011f6680287d90446407a3eccd8f043a36c2229c45306120c5417e8a548faf07ac3e847d586060c3c18889168fa316142c380a30f691f3e32085670b211c9e3d190bc8703021410a40fb870203ec39346018d1a18023e6c68f0d0a2bf23bfc77f06b115ce1db8df885bb15cc16e47cb8c5a2b723e4c1f3225d1f160aa807b076a004404e47c3a1ba3f8c5fc42dd85ba08423e0c28f20bd1efe005838c8f7b07cc2ea85090be51eee05d81ce8f73345c13947b78b0a1a6c2c386410f6b1e8c032417d88da05f23d9c7b3072d1e6e74d879b1c7d1ece1ce846b19911ec653c849d14f5189e2b38627052917b62a985ed052919ee33d8a8a8f5b335c03447ab851e033c82f47a79976395a3d2cd7d1b0e0f046bf47a38bde17ac14a4339846a013419c820705b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe414d8c6c9423152c1c74945843a3baa415c82b1289276e1e68d2c907320e46b64945928a378a4d5ce6b07b636124b7ce2307b635d2461c2cb12de2a4a20fc41f1011203e4d5880e87f70fec53b84071185263e1e781b892df0e5c4b785b10b5e07dc8e4870103720f3c06e496f85960c9e595912e8167027c01e832680f301e4059428f851e1f7a08dc5ef023510c62188f3e92533cdc74b827f1e1922f605d81ee8f630e441f640318f6200c23e8c1a3208202da25dc4bb119a0fe456444bb87ea100c45e44b5896a284425d8a20896b12bc25a8a148f9b3a8c78b827b1e6d1ef6041898e8c13391475182831e2d106662284190c12180c1ca46f7866e1bda001c21900051ec625b89da888f232c223409b88ba026a188c31112dd15be0579116841713a43e640a98152082a125c56f049519fe0e2867e8f2f070c3cb47258cd21ef207dc50d01f51bde34d87d08a2f071439244a580fe145a001c27f000503de37b87b0806300c407b84a4915343741cd437d86fa22a2425c4b913251de61a0877888fb24a423e84071252212c23e4a83875605c253fc1e704992416187880b05ee241253ac1f514f2095252aca8d00c90c4618182f706222952138c273150609c2539c09310c528b65168a78948f291c433c4030802219a4a9c2c50fd903361398271019a415a406c1e304a9177e40589e1101a254a125c24b1809091e12382548ad715ac2ef8a1094cb0afc7c64a4790ca10144d14a4583c61b921f4c66907d1117e22f8a4694832a7c7484a2f834a303250ec5310739189e31382e89437010c0cb4a19872e43740fc49db8982276a34ac6610d29167e1bd859f07d5283e7ea83ed0b3e0e32501c73101763042224c70702d9111e1f583ed00ae316a067c449088e033a454c4fb07e1170e2a585c287f70fec45449dd9ca60a0c78f434986921aaa4edc4ab15f10fee1fd88a680b3020402c80b2929f06e435c89d6928f3edc2028401116924de50c8396925b00bc01c8d2e90ff21fc4fe47af94061752251cbf91fc24372077c7af094603ba460c44521191e763ce88c0914706340c2816a87f70fec20388a291870ffc53a48c1925a23041fb88c2924f0f8c1cb47cd8f9a1a243498b0089f702ac27d491780ae0fc246cc3f10156135a425c3fb109523262ee91c690133fc4614441f883e417c4048b8290ff221420389fa8fe7040c031415d82ba054c031478f93fa101444242f585ea287237bc4af16d51afe45d840515811aee05a8d908c6b0a3c83240bf9e3a3bd47c580bf1f09177e24e8a0e85f7177c17d830705de2992077c7af01dd177e4a389f08947128c25e8936894b24f425289368bb3101c53d456b895e128c50d41138bb209cc078811281a30344605878e88fb24a442883ff124d0fa633886790cfa17b21e0c7f304e50ed653986f686bf3a8c1448e44864f056435f415782c2055c1da41dd88660f041ed8df480df40b46b683dd1a4d01b600b806d0d4201bc2ca81dd06be28a438086b718050776036806f032316548de406f80de16bc03686a1032101be03781dd0c6a07e45098cd50a1d077603686a10ad611dc237806f064e0c5c1f486730d0216640ee906b03f2284c66a882b09cd0fa68de806c832307e41f485de80df0cd4036801700de1aec23e406f80da1a84565806d032215ac12981f904a201ba0c8c33500da005c0c8887f0d77161435d487f832220065958260832301b42b588010b2a180c0c8480180da15ac23a858903f2094428884cb100206a466a9054900301b42b584750b12094428884cb013e0e9a2b5c56b03f1132623b839c80db132443f84c90ba601b40d49075100231e428748019002132626486b7942607e2264c5d300da1a6c0d4811720ea16dc601873b119205b426486b708f1232666a81f8892f125c4ed82b5055e290243fcc3903f120065cf81f8892f276c51782b114fd0a4e1e683bb1eb901b624b825300da0a4c00b880110fd150e2a189fa90ff0a4c24b809f074e1a6c2d987951bfa3eec261913c9003161c2c28ad90ee1125e00b8293092e161c2c28ad92232094c03686db90fe100c159449784a60a4c34d81f9092e284c83a8c030642075429b85d5002607cc5469042892f0a4c34d910903f20a4c34d87950ad61a6c5099075180614dc7e585d5002600540f98c81092d15ae50981168a872aec15a8a6c80db027c2d3854300da198a2a1cdd51b9e348c6d18525005e134e0288543119101b614988d90b5e027c34d839700da1c02149c2530db616c404f88012232432c33184d303f214cc2c8856b0ad20ca460589070525200636d809f03f214cc4a742938526291236dc8d91002446436d825311ad1b6e04f88012232198c12986db065220ac6f14801813e200246cc91703f119ee46c8f36892f446423684d5099a188463e8496856719ec44689f105662772575c889114e0ad446e49ef9172221415a88a093b722344f782b313b52b7e040875295bb25dc4d282b312c12a160d88f8c948f291c1578a848cf719ec15782b514952b663d190b093b30a8c83347e3896647523b8c7710fc5139604084e48fc722344ec82b313d9038e07187e295af0414568c07b217520163e5857521851d5e0bf88048cc71d5c331445388a6216a566c59503212b2e2ca85b280df0ca4191812f0d4214dc30181d500de) (q (ReplayFast.packedGroup 6 0x19343258e448c2f185c459475d855e224a378c403110918e64fd89f707fa2212109c4e5042518ae03a81a91505163e022858e875b0ecc3de83ac871337846d28d251b220e244af4607a21e07e22b8c69d08ce1e622a2c84111e6212c4cc44c783521512241c53113a91206240868f0d2229b2240cabb0d2e29c222aca6d080e29ba210c6a714a1080e293802d00a230845c086e3080a080a1c4c0510a4e00b437887050d821d74033840523bd02ee05d8916866f3f8c28b86e4866b2fe453c838915950cce78182191d7d0966877883300e506e633486710cf22c5a0c7ca13066e3f240dc91b3031e0b2c59191950ba6259451188c2837309bc0eb81b9226a02e20dcc08d06d6275c19b8fc904de075c0fc818f08420cdc7e4818f06d606e45ff8259086a23ec22a4259866a0cdc1998a3314ae1b2c468825888ab328410c8c40831f2ffc0c7833302c61f92210c10d01720dac0dc808d13ae14b419b8fc904de063c199894f086a2c3c5a58b3302ca24321fac639102a269a1e0c335030206340978a1a86230a540f58ad885d736746e48de1103637fa172c143070205aa0e9d03f0ec905be18881d30c5e216c17f830b13c1059e0b7816709c10836106886507ea2182106c3f90806262a0b3c2cb02ce06a4097816f01ce091c7e290492086239a0b3c1a9066a04bc0b780e7048e059c03e8081040e0834700859b063a1adc28181ce848f005c172416782de04bc0b3824701ce03940b7812f066a06a400b85890b36016c0bb84fb0ed6412487b4247a0923f24173416f88ea11dc00b816f01ca04bc19a875301ce13ec89e416f88de11d423b833503522d24175816f048e39dc265862d218620141d48a5d0829091e0d485bf048e0b0c7c64247866a11d40b781a91692091c21084cb0c5a11dc23782eb21860f0445f83e70c0e419a210c12f063a131c879816b140e092a123c16f08de11d423b812f066a06a412384cb0d32188c40c4247969211bc09781a9066a11dc3df851517f2162423a82eb0c5a11541e0416f835211dc23a846f16920bac097833502da05bc4458b0d22b20c6418e8421048e2fe43df8589206d091e0d4846f08ee452412390070a2615c42b68f8d166a2c7a123c613141e0fac485824688434564210848116ca092a240c6c70c5619cc80383ea8843456419a8bf90f7e28b4284851318ea40d41d086c70a422cb2175c12f066a108c73b82eb161a108482f862d0f96429c28a87bf13350bae21183350906132c24082eb07de092c3df800b0a263014507424b87d6092c1f64b4d847a07e25a4c47508ee44f25a2d14922c92d0e0fc81b700d92cee23a847722c92ce659c8229044e369259cced5044a36b2593c569164d15962d58e9881530a5416880a886cb192c3898b2b18ea15941b2852f0c3a1052548c8af07f22a4259bc8af08062a820abc61302ae027a59acbf92292245a46cc8d9185118762b3861c9663096c5fc4183a372060a596c255068e07e2593c5310b192b5e0858ad6964b149c6574b2381ca46ea3d6c0510f5a257a58fc06d04a9177e0148523016a177a48ec1f712392c760fb81f11637003c0364b1780ca10548898174962b1a6c2d9435783520d5a589c1a3016d2c3e02882a2800b14ac0024b0d802e005400d91c10a89112622491c104e911262248172961727dc1fc88848deb06ec29b86f493c7079412a49a184aa090c0fc48fd837e09540f888fc931b0b4412a42f185e2278a495c6790d02263441948f192560952031c1390f961df403148ef9e623cdc1df8f2c91db075c13781c11341210658588ef108223c488c88ec90831014420425984b23132585c403108120b62b4882c9613084c3f24b079e4a09fc7bb4a55a2562952102c56104092b566bb8d87043a35ca388c7110e150dde1bb8ad495bf3d3c7a18f5108563d4a419c66b10650dde1bb8c091f250dde1ec83d71c090a8e0168cde8387070c1518376924b039c07281c3004a0eac56f4377842a084c0bb8376923b07c40364917a1ba245c0f74911930a202e42f840713051fce49284a9898212a448e445b9222116a2efc5ab0d910be6405890505f2177a22fcd2107aa3542197c1510fe50ace1598497065e119422f4b038cb617f2246c77b0bad09de0ef838c817f3d0c7b18f1d04f202fa043c087091a09da003c561000d23ce58184b3096223ca582c05f03f12c0e4d384bf11dd2c067738e97043a3d624fcc90112aa27b44fd907913f1189e03a862695f33d0c5158e3a95ef14cc5c54aef845634ea576c1d704de3e3483a81ce950314cc2c6448d891a0eca16fc6e50b1211e20ddc5090375021604282df17522a0222dcc9312250fa61f4845a949f16fc06649658cde446a407c7d5101d1d8647588ed060a25c2000c761000124364839063070d10de21b8e9c91d70c0c187890c906f127c0a3480f901e20da366c96d0d9a293a17cc96505f223aa3fec20f042200643fe4acb97f2093453c8c9095932b246f68e0b07ae381a564cac91f320f647d54ac987ba0f6c7ca40c9831e0634064458b8ce2199c2c540c9819232c2482c9050bbd2a7e5fc81f88c531584001448fa2b2414c10a8629091d29de49084c115811fde1158d9c8fb73e243fb87da943f160450f47f78fee3e2250acb270001225675e8e6905063ca22eec5dd11290ce611f83388537) (ReplayFast.packedGroup 6 0x156600880190ab11dae007839c835b42a40d685d28ec30b1c06f475388ea482a39ec1a920191cbe12a82c90e5e07e239dc73b137221cc88c840313851cee12a89b9222a27144e1840710e51cae0e3822c8b271bbc02985928e472ce46c442cda1de15441664713802e095416891dc8e23091412a422395aa088c1148e0c8e1b39946c082291c291c062d082548deb221484389fc8b43168453f46eb9082067c0ce885c8ae30f3c1e68dac801b00342b842cd801a0b32222c00d088906e600681b884b3003412c4157801a055a272c00d09c91b2e00687c48d5f003437a4683801a2c5a1abc00d06ad0d960068364849300341244681801a295213bc00d04ed19f600689248ce700343d7432f801a0cba337c00d1529021600680848cab003454e428f801a0a3a324c00d0f6d10660068418819f00340674635801a18d20aec00d02b918c600687f48c1700343804367801a0d9a2f8c00d0fbd17b600687c08baf0034505458b801a162a2e7c00d142d16d6006879e8abf00342af4589801a1e9a160c00d0581160e00686488a8f00342f6452b801a20f227fc00d0b9d13be00687c889cf00343a9449f801a1eea24bc00d0c15109e006870c80b7003402d400b801a002a0efc00d03bd105600684268787003420a4395801a0f0a1b9c00d0729030600680c086bf00341b94359801a0d62198c00d066101ee006807a83e700340f941cf801a073a0cbc00d032d0c46006873a831300340c440e1801a0382039c00d00e50196006806485c300343d542c39e5a3cd474882cf1e6509b613d82891c5d095e1448e52842b26140488920828f0b2c0a340cd819a41da0cac0131fa1051e00685cd0d32005c3bd847708de051c0ca806500e61fd4311861f14520c5c12a8335042a004c3d44213862e09520cac77b002e0bcc59d41478ef611d423b8017028e0bcc8b24147801a1dec47687f5062e079c12a40638a560c5c24b800d00c60b0c2f385cd211216fc00b80e10621018e8448063214a00540ea801b003e44042df852b062e05bc2f8825701ea162416185e7002e051c2a38bf904c2031c10a84ff0916139c8dd8d8b12ce21044b887111311051e2958317092d018e844826d0bae003403185370a1614242c1852b062e059c40784ef0b12422416185e7002e17d440686a10a8e2f4c0cd8ff908ba11bc1708a0517f2051c3bf821f13f2127c56b835e80c70034295831705861c5423b84ef08ba059c407858908de2fe4284853713f219cc285858301ea005c2fa82452262084c08587bf032a018c10f8a05106d084e407867320ea0ba461682128b07422413682608a57160c23b84750a56094c4a3452ba11216fc29585890bce059c1948acd1019160e16185e70ef60af42a2452b86460c8413a8d110c9e14aa2a2c32902ce0c8a295c1a91619051e2a2814689ff06148cc4497901a1622245c00d03521a0a20dd0bd092d0f4e21586ca849745242ba824a84df09bc72483d307aa35ea1e9c3d31c860dc422c8e4087a709bc1dd8e4886e309bc1e68e4884df09bc6bd8a231c820f2c1db8e451c860d6e2b48712866f0cdc86e426f84de02341e98a5f0ed6120a137c3cf1c81084e3318d7b1b220a246e641998ec225544f68309120106560068212831f0a1413c82871c1d061e1b784f681bb0f4431840b9a1e20e5a033c00d0c961062006d17b001a019c340866f215e16ca033ccd900ce288c006406784de14ac0338cd9179a2d848bd85a71722106c5ac852723be1d8c3758733043246345b64067a2f633640c3852b016a00a4137805100ce1af4357800d19b214c42d3801701ba065433e81f7033202e41cd818f0ad2120c398801316f21e4c1bd835b06e1063e05a802904de122c401818e89170ef45f341998a560034137868103320e441f884ff09161b242938be3176a2f9a0c3c00d032a061c8c081108a573364006852b16320e4405c8b4f179a2ca48bd85a70b6a1d8c37586290b062c82314c527043634622dac26f23be12b429385f9164207dc597452b9632066434083f1077a2d0427f83d516a113fe006853123262de2245cb91031f0ef467640dd8cde061c395400d801a24748bd400d931e00340c780dc888b14bc35682bb082908861108227043238a2110ce1b0442383220bc4171dc510b6222842c88f7118c276442d93ea007c8f1442596ca31b48294417882e089c4a244179cf2088474e44099a3a2bbc6a043d18caa2c0a175c88d209a21fa166c29501460e54329414187aa02f605e800f1b3902f628f83d11c0e02f46ff84250e62004c00a848a817b42746c283d11c0e14ac0e3851f0af202f429a83691f9e005469582cd1c06476421687231baa0bac3ed8b0f1b56102414181411b91102601b84ff1d510bae01b8fd916ca0dec23d906d0b6a16fc20b8dc90e7a0a0c8fc42cd9a5614d420480370a56071c1b08df100a61fe46ea89a90c1a378489b8dc905d618a4166899d1b7913fe05e84fe8c5314ac31446e789fa1f6a28fc6e7180e0f543fd40fb8cf2147a054c51901f5008601080a88f7f063c56b40b3831e02ca1bec315143d007600e837c82b302ac86a40c9830203220a7c03d013205640c7814e8e4b069c51740e380ea038a28fc67d0e4903ee28f80fa86fb00441be47bd831e2b42380c69b0e01026e04d8a608f3310141fc8a988ed7))) (q (q (ReplayFast.packedGroup 6 0x174a14ec63b05390e7e049809510810c2623e877906120fea1b6c7251412244a0e0c1c11ab109d6826916483833d540e08f5707aa37441e983bb1e9507061cf8ecf06da0fd41ce839b126a070413a43f586da374405a8029073e3b3c0f88e9507ea3b9427e8b4d1e96217c1f088111e9219b43e143f59ba202d410d885e86db0e7c7678fe503e20fd41b68f4112720f2c2b4919f18463d4c2c8858d0022121434d85af0fae046a1faca2307390e7e20e83f5073e3f947d8893887eb0fd48d7441d83ae07e47a58aa707eb37441e7800f1e810f4e22c841c877f2be45158430875f1f640b1877e824b2b8409286dc807300ec4964037807200dc563422384462b5470d821b1c510eb653483f911410dce5938fef07d50d26307834886b70d6c25587f286b712a455b42d18112123c5b242bba41603f434e864b09e10a661fa8657132509de7138e17043a39a2023c0471af20aec71a8a2305760a6471a40479a6638f405a82bb1c6a33e41ea8e3f008e38440fc82d1092238dc13a83bd1c7109d62a785310ad209d413b87a321b90b4615d8e3507aa38fc2d383bd164e38e2023c2bb1c6a0f540238e3e85770aec1e68e3e85770edc1e58e3906b638ea14ec64300c90a6671f83d51af211641dd8e38852b07643a342798982204c38540358c0a07642e585cd05a100be01a802f0076347213bc531164e187420a427584a22c9a025c04b21dd09c631e864500c9080609181fd040108ae3918e71045639ba09bc72f2072412424f40dd8d0e04dc3ba80dd0bfa1e243308766826f1a1c3b48787026d091e58d81f880f3015c03c42199a5a34741138d2483cf00b475941e5835238820e2c5b723e505fe8658478829f0794152407b820a042c03d80170f7e053c02b82d282e706c42cd415b8fde1f82024c4e700910086326802102b6193c1d340218b7e008413a80151f9d008629a85bf038a008415d8535237a175208dc1f904a222f2010c5bf0042031429a86470c7e071408d81d90baa1a0c0aac605022d046e2df831b0a6a07144c640218b7e09cc010831b05ae14d42df87070c9e191c31f81c502aa05cc12a811b14f2013414a819b0aee304c1d741738a6a191c31f85bf038a0aec0cd91130f69055618d815480430c6c29a802102ab0a6414f829d02a9008618d85350c8e18fc2df81c5004205cc0ef85ef03ce15420b9c1c50b7e14d414a863f0c8e008418d82550576066c8894021823600820adc09f025704ac18e85bf04ea4704095831d220216fc3278275002a006c0e284c682ab16fc0e281d905520aec388412b8b7e055413a812b220247043b24155825e43cc0aa850b0352423c2cd8a0c82ab000c89b40f78c76190c0258065082a01d62978c26809716e429785d500071734025863b0c9a01d4001858506aa105205fca23230205ca001c699009618ec0aa864d00ea173434184970aa6172c03285e3187a2fcc4ab819b0f2e09c487983550aba103c32590a902b62e7c511800301ee02fc0bf8ea30f9a0f4c7b9417f91a22b7c2158f211df63ad413c8b9a817f3d8c05f8eab04323bd207bc56b01ee25ac47782af02fe10d42148f5e82ff28fc24e8a3c8007000c2b5896b1ec20efc7b640039eea3e4475b8fa71f423c8c77e85250005056e03a8fc704ed05562e585cd009a23c2025c2cb009501a600b82ba809717342e5804b0cf20dcc246404ba15201a431f837303b2012c2e687ff092e1e740ad875901ce091c0bf8354809701a431f849702aa0dcc327804a82ab01a431f85cd0b9605540268373092e058c08b415580d205540af8cd50c7e1a641d684970336127c0fc43ad80d20c7c2e585cd002e079a026c235009a0b421b9c0690c7e0f0c3018595028d07b612086d283cf0aec12a40698596079c2878a1303ce0b2c03a85cb0b9a1a6403480e703da18f403282d1057623c20f6c07504b218ac0f681f880d3079c33c90ef21520394073806883cf33540f3816521de0a3e0c8814683cf1104165840f00ea173434c819104aa1c440f380a30d06045a13bc1a90d0646b42ea406b80d619920ecc6470c7e01920e1c1a909ca070a07cc67f01f105b60d4907502d90626073848a82b316bc2c380170ad2160c1aa86410a8e1924328825304a206242ba8159051e43740ec87cb0a020c820ecc5690766004c00c873104ee230c03641598b0619442b481590b8220241f8818d1fba2ad20acc0170ad2161c32086510c92160c0c4825104a6151c1d6841f02b20fc40c681851fba18d42f68b0d161106261aa85470312170c21181d909260eb20c8c191002e0dcc40084458b96161431d8444899716ec20a437390021a8430283730a5e005c2e582bb0a55109e21380e709f50e0632680fc86eb058c3df42e59aba0f54691416b871a0f94188402786d242740134069802e2c543ce8a4709f63f541ba821e804f009c0d4806908ee0e441c088a302d613ac3d881a9212e003c0d6801722260d9410682e5043d0e06013864f099501a6265903f0eca193c013c3690996003c0d48fcf004e01140b68173128641d40c6812f08ba11dc1c882ad09d60fb4889864d07020c7c17681ad118a083422b8691103e27fc3ed85c70e3a014c3ba8069229e461c35e44cba13a0da40d684cb2346250a2c9d14904a90f861f085928f270b1412a41ad835a42a43bdc4750ba5) (ReplayFast.packedGroup 6 0x100c571429da22a2a8a09bc2c908ee018c09b416f8096419a0acc16f053a230c0ac429d900205bc29885af002e0a662c2817505390a4685190a7064105be0b78299118614c400b82910bc22ecc7f7879d171618741b98a75069e0b1c15c85f082df0a64148816f0f390ace025858e82df0de40b742a981fa03dc04f42a58096028214cc291128d0a4e08691ce852314bc07e90a917162ecc2f0829303ee07d414c88c3058a09543898235031a0a443138906853342bc23982ba852703f42f08b8b0d3a19440d984f7030a1c4a148c09f0cc60e22126c2f90c46203a0bec04b0a1d05ae025817c811306c4234915e8103020404483f28017002c0b5415982b20b2c07b84ab225d056614890af013e1a6c12985a70332198c0fb81f5049a05643c183b8852316c416585af09dd09360178d251b2237846ec8da50a5a134a0a9c6a502a508e602584e0843b06b404f417f8dca42c433485e702fd032e09180ca8437142c28c856914d505e60258178842f377c1de8f6e817b02f470540c5818a012c07441e993b6349a0e6c61905e9070e43389a3130a0dbc7fd41378d4a06bc1278136831711a490441898636254a0b9c34b04a905be1b9839682db09744ca825d0af626620aec8af080a2a8a0a9c3550c2105460308223087607320a7c29305a904c681c882f02e5047e3af811f047104b603e8680822706040c587bd20e904166038396820718bc2e94101809605b2073c04b12850396289875680df01bc69483c71ae102fe7b28ed10406357a05cc463229e41fc23d408b802e1562030c5c5043608741148dba8097012c16580612322012c16280e501ce040c030815d02ee095400b84fb232a022c0d68521020a046410640618116012c08182cb035202cc82a8fc102e204b4030814f04a202fc05c85d2817f476c07e892b049901860d4808b0096040c0598171026204b47e0810d0596040405f84d70ba606b481491f300c1040604581a90096040c05982cb0226174c426861f020104660fb821e82271e4c02541058116012c08182bf021a039407381a903860d6428c812f02260b9a05cc08b0096040c16580e501ce20cc81481f52226070c28d408b835a012c086801701ca039c19784fb213a01861ce913c8097012c30d80610ba5020e24282a880c3012c12980e501ce06b40d48017062e018423b80c109f64592030c04b00c60c5c12781a90862022a025c04b010601840d4900d14262d340d68251017242741ce40b9866a2d12041c0b90096020c38a91bd04a902e602580830006031c00b86ad01f9022e0a881cf0d6d020e082804b0006020c0b381ad035205bc031832306b2449c2818a1303f220040e7807b02a604c410f82990f99020e0258083011611dc0018a008117022c041804b02ce06a42189101000642244ef80c700b626b44f5895902de0c8c10881fd1d823b741488ee08117020c02581ad00062884447840704a22892030c0e501ce041423b846f029e018419a81f921ce070a041c04b010611dc2fa82eb0116012c041846f08ee18bc0b380e501ce06b435083312112140c31c91bd166a181a045c04b010611dc2fa81ad05d6166431c4083810618bc0258167018e022c0b787150d12046430c89e1110202e4203863713d215e48de41198e2a1a2400b86330172220c20389f30d5a46f205cc78d0e2e069c1a1408b835a12d2041c62f035a27c4345804b02ce279c30c82fb111241c438d875b096a18ca02dd039039d012e2e98017009603d404181e900b60622041c12b2101016e00b80e501ce13ec0d4804b1f8a016c72f908d095202e202dc0e501ce06b400b82df08f207a41d5867d084e43cc10b404b8116046435b81ad08f204140a790dd00b6054c0a88131009645a47e6405ba1ba04140d4801709ce016c0e782d30a12144c28a808307d22fcc81d4119811606b40d4900d15561dc40e0408b811611743b5808b08ba06b40d48e5f056607e408c81a91cbe06b440e8255169a03dc1d7408b8352022c0828a1303f2053c12a90dd054a161c8498396898f087c10642a58376073c0a882a4829f005c0a742a5837609540e7869b02a64422045c76b03f204640e0808b0ced046612888a8811706a408c80e704aa2d34045816315261722045c0171b72022c593839c80c3005c03082a489531434254424981e604420f3c23d0491021e2da8086815317a4054401f8026007a01dc03b03cd021629a8c12803b0634042401b80360072006c47100190b860af86ca837f06fc35740cf819e0b82197c109065d02160c08084895716e4265442f8956399c729842f1cb912ae4f2843b123512a628c85bf0e4d129e2b28e9a893f13a42578b36893b0d1c6e94491825639da224cd110891123e23882ba891b14c42d885af03e6175214fc5310f9e10542d885af04a6094414f864914050a7e2a685310f9e2e54398801103de0a7c3634409a02e452a112c07d18fd086610c8409045208946b3401f803e01f428d44398d72070421c804686e30a24142837089171d744504485a10217ac688444186864164253421b9c12086c780402f805e07fc69e80291b2510c628485150bc61232215c5350b7e01a2100c6ff0e1e080220fc3cb1ab510764a3890b22790fee4cd821e87eb09bc44b828904fa3a1a113c659044e289c75f4227844e1fda1e9c3170fda)) (q (ReplayFast.packedGroup 6 0x130c14988b7157e29bc09289fd11d20224556428d868e02860508921035a3eda0b3c8b7035a2ae40d28125060e0a343f48619157e059c52d40a193fa028418781c2814304ec45b821513fa04ec09280db04de05644c280a11bc634940fb87931b16364411e81cb0392369426981e48533112c5084279902e0f0a130cddd07aa3de2124c04b20dd086e42484071241085e751800107963a72000c21b180e079429182171d4234ec35d85ab04923a440009144849307946038d911a76177c0fa8e6e842f085c6038d9084370034753421786c200340468d3b0d76079474f80291d4e148c8b941e5842e07840f282a91efd085e0f282171efd07960f2821a83c3017c7bf81e100be3dfc0a0c14108b2147a006c05f0019086e1ea8de0842f378402f800d079e3d920f2cc0703c30f347b241bf80be2c520cfc97712f2141c4b941499d1a37241148f2a823f36141148e6a823700842e940fd80be148206bc05f0f2a44f206ac05f0f29034607e811a8127444c0df408f8b7207cc0ec834d0645002e4a38abf116e024c0cf833b0276209441080d10f3246a400587210e321c6c4de86d50d8a1bfc3ad80a5162627f418281e1158229dc0a4827920a20354282808f01ae197430a8581023d078645b9209024a11a44748aac801713a419d811b157e067c8d4871b0df645240058bf903ea1b7a005c3ef036229e451681fb0386414c09c837d001615fc56041d79172221445a88bb115e0c1c0d3846509621d3a0e2c6190a81046e2a182ad0ee229140d881ad0492046c0f19081036e07140eb8e33056a2a6c15a88b907fe2afa0ebc0b114f200742cd41c5836e452437a40fd836e03f42748455114106de4f780bb01fa05fa05dc0bb204603f41d6417f880629b208dcbf9071a152c85840fd81a2251c128877101ea0ab40b780bb0ffe42c40eb80d10902066407e888d157622e489f89bf1246450c05285990e36078458a875b0cba2b0c2ad8aa481fb034415a86f113f5034606880fd117103463b880d1023606b442488bb0e161c6c3ad830d115e2d8c42f411b835a0ab4072811b035a06c407a849906b6432c86b84f302fe19a4335879908d22fe415383f108460b7a072c40507f224840728918823706b41c381a30d2206b415683430e421b54331814b01a62a1207ec40507f22afc54d80e58176408a068c0d121521a7486588b91092130c34888b305b2217a068d0a90d3a034486584c3080a32144908ab305b2070a068c69d01761e541fc8a9b056a27da02fc0bb00be09841cb40bb817616c4068920481c7185c45d40d181761a9c00b8365219502ee00b805f01762cac20e8c75187902ee02f913d0b32107446c81590d36091c02f9149002e086c2cc85870c421ed405d40a3835a01ee02581e480bf03440718159014601ec63a839100da017c63040e380f6028c0ac917701c501ee051815900f6038e036853b03f101ee03d8bf90a5e03f203dc5b106f6005c03d852f0c3901ee297815901460e44036825121ba166403280d1054201ec88c816f09a901ee05180d10b2215a41c8815900f60ee2068c0a302b20d84068859900da1f5c0e240d181460d840ac806d0146161c3d0840d0829028e0ac8299053e038c2d7858701a2005c05140e381a20b040718299036e28741ce8591090603948f984db2302228a071c29902b20a7c068811b18ea027c2d782bb036e005c2d88a1d073a094c5ca861d090647cc0c680e32182114c2688031042d046e06885af002e161c16080a3a21a0dec37b80a30d36056458e811a85830a640ac829fa11a091a14cc0d1002e0dfc14c85af05810a660ac85e5064d034606881591685034612881b722ee128c5988fad01a106de14f8337036e094414f8159053207e219bc251053e0564036829997f20a64251429f873a05641238017053d0a66228815922ee16642c182530e7a0ca20e2c25121b903f62a781590b5e16c4128833680f701b402f854f18c201ec0e2400d964e03f4006853102b21e7461385e10e62003c7ea8015053206144a889a0801b14c40ac869d215e0aec61385e10b1a2ecc0078567001a0a6428b81f88713096c8464381a0ea1f9214cd0af0532063c1da848f15250a6685780170a6216bc1c0829908ee0e221c0c2510b6216bc00b853102b24764398860b002231d41c481f903de18740cd418f82b24274130818f07020fd2140c3f5031f063c023828b05023a12130c01702b216bc2d881f3091a111413043c1859642742d68368840f081c34043bf8a3e2d721d7c46708410eae2918fd300090e262988b3c85cf0f04173437380961efa1b7c04501890d6621591bc84cf099c2fc8226869f1fac74d4335851209ec718407385e601ca198c04b0fc90cbe2e884530b760b9a17dc1a3034e219217ac5c92316158a175c09f0ac50886110826e85bf06340c286b109250b561df8046806f00dc70942d39a6a0a0c6a4405380a614720d9c1b30c9e409a164cd6f10710a761328ab506bd053e4159007029d09263c28248826f413414e813715410a760928407026e22ba092c2d3209a049414e8a7c824b0494164892f0982049446781c30ede1c6c3ad82c9125e0c54317825d0c6d049657482d303862b9c14e8a7d0d224414164892f119e12642618124859306b416941d38096074a14ec8cf053a0b22169c8cf0593) (ReplayFast.packedGroup 6 0xbf410041ed85c2027a0bfc04b02fd07a628a880683c3012c08b41df923e024445a41d780ea017c1e184128077282401d41d58d221a5c57d403b8e4a00ec1b640cf819e002a0e5ca650ced05d6297807500be05d42c440ada0720cc203ac8010c96473c0e54011801a075c400864d00be077c0ac8011030a418412a80ad134100460eb805f039601d441681df02b20e5c7ea82990022075458240ad80be2bdc29985e1039623f405680b105320e5a0efc05f0b1101d602f807483af017c4a341cd80be0aa20e5c05f128e00341ce40a18142122a0e4c1c900be1f1a0e4c05f2386174a0dbc1b703d20f546b641b9a062193c82684d4836f0f3c0f441a7835e0b148064183835a0ca2096c12d03063a5c1438ea283070a2c1448f36825b394470b8371008d035e44a83d51b8e360c1418d9a8077068c42840399066060a01bc039007600da067c79907ee22b2011c07303ea027c0118491068e43a4854879c8047027c0d680d700e60d240398023068e027c0b4815f0f3a168c53a80b107de033c16840d781ae0e74039802303ea0d1c04f81690082136c498801f14ea19ac8aa879c81af01cc10e894680e701c43098347013e05a40af815921ae14843ff80730d4246f406b8795025a1b1c1ac87b280e701c42e94017802e01ca0a9c01702a500d600b80348333005c3814183802e0b320bfc01713b105d600b81b882cb005c12c4161802e155a0adc01706a9055e00b82f2827f005c1714127802e05d2012c0170049040e3cd8335069d039602f8418816f02d40c140af842e07940198dde8143002c22a8407055e28d2046c043018902262be807b800a002a033c0671ace01ec0444067801a357c02f80671a760edc54085691ac102261e68d5e80cf01ec6af8067079a359a033c1591aa60f3c1e583b71a4a35946b0812700cd01ee03d800d1acd01ee1ea8c071a4900ce1ea800d0a4e359c05a8b5f001a359c05a8033011a071c03d83911ed60f841fd8f7080f702340e3800d01121b0c3b186bd0e0a087c6b380b50736098405081f904ce2d3403d825520024372050c08d038e00cc0fa8b3902fe257c11a8792811300348db8d6680cf09bc0338d630e96301c6af4067980e357c1e68d6700be019a03dc5a7095a0782038c09f00f6017c34d825101121e540ab8071020e301c1ce40898d3642a406b407180f60644854816502c238841288b1d00e2301c50c407b80be01ec4198b1480f718fc34d809f2152301c03d861300be09440ef80d70f2a0e74170844d071d01ee34d809f2152041406b407181ea05ba015c5db08c2076a002cb1d04a20014015807105da06b4044869100f60cec0db80af0e421b143a8871d0eea169c06b869b014203940d18103137627ec4c180a5012a160405b8233070a072c0e4865d07a2134c21f4103814203940d187e9166d039631781d680e301ec45c81ad08062aea015c00500f6022419d81b705da017c194869b0f2a035c548802b01ca2122015c663015e1c8436a802b01b62c2a015c49502950016044833b000a41ac0cc813f09220c0c1784005800a01ec044833b036e017c2d381e500e2040c3bf82a503ea1284137815b0056134c0b3c52702cd05fe02f85a70d92200c0b3c5231d4d040e00283a1185a01ec02f8b15236102be40f833d034622e2038c005011a01ec044833b036e217c4c3894903461a448d480a50e321f4437f805f03ca169c0388ea700020f3474e40718a4e1ccc10186e304761acc29e8554800b01ec044833b036e017c2d380af043e040c09f81e51b9a3a4479d8ee1006618a403885610dc2001437983dd039a081209fc955067641ac0b381988207017c057821f12aa022419d8103027e41ac0b3c2ef0922259a09fc08900be02bc10f885f034601ec19d81b7130e46a438c86ff129202942d381e502ce149c09f8d190dc61acc2aa91df0a7a08ea0b3c05f02733a9c0008d9107b63a72081c0890676066408186631b21040e044833b0332059a057c089067615d40578199020604e40b3c663027f079429385a703ea34946d2802d09a5040e044833b033201ec0db86631b9902be05781028273017c0008830815f06b40978575227a47cc05780ab0ae5040e02f857503da0844107813f0b66144c00c838b0d4e1072050c8bb08062af2044c253114205fc129805f20460eb203dc6a10ea6035a027c05f0ffd002e005904d128d002e03d8921009e002c537404f80f6248455f804f024a0224050902705da261445b819d13fa0ac451b824f137a0294081895b14b60804367853882072afc4fe812500f6248406d8985179e2b02050cab913fa22dc0928abf00f624842ce874d0da212cc04480db056209a451b8a5b12b62b0418982150295022603d8921157e013c09281031582022455c859d0e9a1b443f6831b13fa09a452d408980f624840278125204e261425e8097013e40c424e407b835a01ec027c125055a013c55c828d14de400c0d387210ea2022455f849f0e7102264fe808912420ab40278ab9051a29bc801871b0eb61c843a8816700062b02044c2ad009e2ae41468a6f20061c843a881250b3a0b2c55f404f835a24840508089068e29bc1568125002e27f41948321009e2acc26181392146008401a85750fc902260508089052706b48b64089a15224844fe82ad024a0a34537804f1566)))) (q (q (q (ReplayFast.packedGroup 6 0x14005413f800a04fa0eac00503a9086e002821a84eb00143e94125800a04920b6c00502d905ce0028172838700140e14273800a1102134c00506110986002879284bf0014814425d800a164a12cc0050e210956002872e84a7001448840cf800a033a128c0051019091e00289a0844b00144f1421d800a0972109c00514e908460028672841f00144cb420d800a251a105c0050f1d07b600283b483d7001435f41e9800a082a0e4c005118d06fe00286a8836f00143ce4199800a11f20c8c00521d1061e002901c82cf001489c4165800a16920aec00504a9056e00286aa82af001444e4155800a24220a8c00515a5051e0028af08283001449d413d800a2922098c005138d046600288da81fb001442940eb800a2a3a070c0051511035600289ce81a7001447040cd800a238a063c00510f102f600289b48167001453140af800a2722050c00511f1026600289b28103001441f4079800a20ea038c00515f5017e002894080bb001449f4059800a2bf2027c00514cd010600289d08067191426180030066444c14e4033a0363f6c0c2800516ca29d47dd91dc806307cc049800322ad009e1e09030803305fc04c4017813e008c2e7844d153d0016129800522322c740028071073a009c00c804f006205ac09e8329008208944078b1d002e017c2d38167000200b401984d31b4a07d4159811680832c7400c8005006205ac194809f03922c7402f84c680632c74002807107360e7401381c9003203f4027801700be423412387290062010402c817903a6017407881e880b3203c1948167000204640198b0f1b49010600281c900e20e6c1ce809f02f201742848fb0806300140e48071073642341ce82510ffa0164018822500fa01040cc4031809e1ca40388b1d000a0e7400c825100f2074c2888031101e133c0574079963a01c412382cb00320ca481880e680e736841418d7480e32c7400280192345009e0398071004e006402f81c9041a27fc0638fcf00262242039c027008224c403881c900be01cc250820c80e703f400c81c904a21b1c19181ed00461df41234071a2320012013c0052232072402f802700e201e4123820d00e6128203cc005073a0724050407180be09442ba82c8804f017c0db40198b4e01ec34d80d500f206fc2cb869b01aa013c070802700e20064448407180e2017c327821e804f44640df85970d36035403880fd00be087425d80210032320454682910102012c01381508033004c00c8fcf18c1020603087e501de06040c3406d850a003200bc005002e01b404086130392017c10683af02090206040839d00090206603801680db01b400b802303ca2c7402f8081008224c43f883328103005c0368005073a01c45eb4079a232083200bc1c900be005c0698fd90199005e02f80cd002e0724106807921d5005e00281c900da017c12980811c160ef41cf8f9f1fb2034c420885d002e29ca040c14109b901e63538211098a013c2af406d8b4e01ec0e4824700da027c040816b211901b603691190392017c05e8b1d07aa08341de86e71f3d01b602f84dd01d601b40e4805f073a184c04088c104a242341d780790e6a12ec0598367085d03ae02f809f09b9034e02f8b1d0fb503361df851f04be02f205dcf451eb60f6c6ea40a188da2d9a040c5a7020a01ea034c1c312fa0ffc42f400d80d235540068d5d07760b9422c8d5680d301a46ae841f0c962002034c363079a355202ac055021a4824034829300a901a61b58055058a0154152810d035a01a4904838680d305644154055a09a06b404f806900be0dac02a902a80d306b48268069026201d480d920909e60dac3b88387205628ec47f406986d60dcc03490cb0d3a20041d3406988ba1b7c06981ad0932057409984c30017002c3c78405109222c4459840b087a1cfc3a087430e921b5c1ae847f01d6224c44c895b1141015612980ba807342fc02a8296806b211c48983fd080e243c0e48914802f0ab400b8015223210140e14017802a44640e18ffb0d3a1a8c4358c1710d1005652381c90419000e00a82c70006045c0c88068802b005427a80170022005434c80350ca60b2c8244035802e000c0c88117006a095200bc1910b961734301801703b2013412a40178c1a004405080150b9a1a643298147002a004434c86530c4617340b288330322005c30680030142172c01c81eb072a0a0444340178022028400a85cb0b9a1a640ab80cd0c1a18c41e18623002e051c01c8081047a43820a3c40d03f1005e06680a1032218343018017027f268438040cd89c2000e0c880030ce2051a001c0a100060b2c0fc801509ea00443c285cb0b9a1a643298021211222f4026824f169a0f0c05640a18b9a3f2c021828f0c060552034c603028d00562e585cd041e00541e084c8802b005431e864b0c9e1a64034819b092e0c5c826887f0016028479c40698b96173409f8274802b193c2e585cd002a01340348212802b193c18b85cd0c7a1a64032815b0bc60f0c24b819b0c9e172c00182f9019a082400a903920c5005613987b9002a1ea211dc3c10739083e03481be826f094c09b40b98d1e02e20ebc20f03ad071618081c4802f173400b42338042293a08cc1590231069e23681a6843b017c426421780961d9210ac0f72011084602f9022841f017c2c5420581ee0c7c34f90088403) (ReplayFast.packedGroup 6 0x1ec450807d116a002c0f5830b006e037440f871b0eb61c5c00581eb065601ec34685f70b5201ac0718145109214fc457403781562284185881f0e361d6c38e877501fd0076024800b0419006605585f501a2117400e8019006e0eb200cc07b0b5602ac2fa80d108ba007400c83ad001607ac055807b0616207c38e871b0eea1d6c03b8ac4806f01ec055913d001601240f5830b006d00760048a79003a01f6274820c8033002403e913d14f202c400c819105b60d7a03ec00900fe02ac2fa80d100f607ec00c8b4d05da071c11786fd0e3e207c73140778cb601da01bc68d067e1c743ba86950c01007605585f5049e034400c801d006e06cc127845d015629b445a81a300fa012419281ea80fb02ac2fa824f01a201ec34682ed14da0cfc38c870f03660bb406f82bf063a023c5f98a3514b244a4558401d801207e417681fb003a00de0058182803b071c055807b0d1a17d4536833f0e361bec11680a303bd006605585f50032093c0684019847e08d4127801903ee0d7c083810f021a00740d986cd0012006c603803700fa019c13787ad1d8a0a0c737407d91d60bdc18181151499006e0ba800904323ea43d68b3904550066127823502ea00240fc800d036600640be88eb1e76006c0058048803300fc03e8018803700240f28ecd1b9a006c0488a1481df05d479382291b89039600486b681bf057411f878106bd033e08984e28157083482680f6813f101403d409d851209ba03fca792279019600481f880c707f411882010df100260048061801604ca017c00b0ef5005e28485130a9215340a98294801300bc0328017047a07d40ae90dd03ce0b5c0048679217900260178065002e08f40ae81e705ae0e2486e831b069a0b740048fd5033601fa00bc065005e153c0088017001206dc10683ef06f207d40f8817321ba2bb403180f502de40c42e990f900c22e8c07740658022005c032823d02ba06bc11e815d036e07d4004906106a219ac3528fd500ff46c4847402f805e092c0db402f805e004400b806583e2087a017c009036e1074465844707da0fac2cf856f03ea05cc055867915da0e5c02280f8802f07c4603806500fe0dd400b8113068e079c0e691c1013e28ec852840f005e06cc02387dd1602040c21d816c802f0574121806500fe301c0f88009013e173c00b8735126d005e00b88cb019d01fe0fa82a5022d01960fa806480d30a040d9406580ca037c04f4065980e00240ae8225013e05840d683ef126e44f202bc15f141900be15680e48013002402b909d019e00bc1ce4057801207d408b802f836e11cc067400983e205d427e8057013e04bc004802f049e078c194800b00061b6a017c1f109fa015c04f817500120f7c01785c70a9e07d40b98aed213a027c0ba81b9074d00be0ba89ff0fb61bbc39b86c3056e088c84e802f1fd5015e02b82590ada1524122817103563f0c0e783e70b35015e00481f103ea0194123824300ae103c1a680690ce222f42f385d280d301a40328185001207c40fa8247069a07cc18c84490486015c2078193054e140c0f74065801207c40fa84fd013a01fc0b185cf0202094403286710cce18fc2eb862d0645019609f80650c8e045c0d6827480cb07cc03281170c06113a080c009013a173c309824f069a040433882a111790406004834d03ea103c03f80690bae019424481012092174a080c1f103ea103c09b85d2813b01a40fa810080d300240fa864f03c206b413c9030801307c40fa817509fa128410f807f013a027c22c803d027614a420b8221001217240b785b7049206b40d49075062203d40b480130cbe09d412c813f078601a4032416982ea087c3bf80e5013d04de306800302ea470404f8459054a044c85281b301ca040c16a821c825f07d43ec40e599aa037c0b4840f03660a9408980e50ba6413409b91c1214a040c09784af030d04be097827d05123a2a097ce2d04f6385a06fc40f01be174a089c1130632027a089c2c50226093c09789af0cce0ba41d0876103da46c2089c317058a044c3338aae840b24f4203805e822746ec0f68205049e07b4105811305d1082e8d883a0840b0ae465891b1049e20a20f6c491013d06ce0d981ec83bb021c5f941c98e5207e43348679012506ce0d9904d111906ce0f6800b1069062e19d815c82e309140b241678b7a0d1449981dd0791053e01090808017002c90440f780f6101445c400b8d3a432c26184991ff6062c07b845d215201ec202820b1092036c00540f7824a1a742028ffb115d02260258382810f022400980f7063e43bc41982050d3e06ac252808702e1022604490a9036d023e2489052811304ac00980891cee18fc8298213049102260ae85a304ba0dec86680030256004c73b9053042610241248647011e17c2034c1f30be5012604481ea806708d40ae403183862164203894a804b066425f81c88037086c48f40138c8a193c0198215013e00cc00191130c8a193c10a8487002618f43258069076200c40a7827103e6049c29a81b307ca08340b3801500360de410f85f120a61094135829b004a099c02482ea83670fec00a414f94ba254c0ae4031801e00c4493820c80d30ea40db40338006444c3278265200e004c10b84cc8027193c3258003098642a45b280330366444c13283b320ae004c7e782f9029d001600280688017)) (q (ReplayFast.packedGroup 6 0xa1404e4071838e09b43d24065880e2b72031c26f05063b12030c0210c8e14d402f9153040e0824093405f8302063432a903e80b301040ae4049809225da029c85d10ca19d43f18862809f0bec2038049934a23244b04041a22a0054162802501ca045a018c06102ba010402780308083010403180528083062c4db8059009201f44a980408093062c4db80491296019418a805e80cb01640c589b7009221dc05780110afa044c6f1809100bf23dc02580ce80b31cec0c589b7009221dc05782ed06320c6c47b89cd0366252c04884bf01b6052c85b876c80a701944e5404180822732024c04900a6413401840538092014c020894b222a2522029c00b0061012616281af0092002407a808302210126024800b00ee013c02988771396186c47b8091033a06cc4d881290e75014e0318064809f00242fa80708093012402982c503c1012602c8009009202ac12a805f1395012602c80770bea018c02789cd10ee02bc47b819d012215f402490b880b306b42748077203601644e084e900b21cec03c80ab0246071425f878b0daa456c438407da09a000c4e6407989d2210402c88f480ef21b420280bc80e30954055405f80be274a032c07101a90106032805f008101c6203806480c7019402f80630083101c020406380c606ca035c1c10072011a031c06500d6097c031406b80ca0b143f6897505da1cec58884070179019643d805f10fa1cec0d9846500ca21bc15a806b10864754438849b03ba21d2035c4650db1019642c81b303121194274801110da0bdc5888843081e0c7c02981f705e9017e02f8401018d017e02f806502ba0b144a6805303c101960ae805f034a012c0678407038602f430c82ff0eee1cea02fc05f00c7101c050405f82ba06cc20384b9034a035403d81a7026202e4158809900ab06d401c9000809f1a343428040809312fc39d4005806e0012021c47504a500e601c8055041900e60128473002900de00c815c806b0e8c197402982ba00641294025809e05740128053006a0234021810b007200a401b80c1031a1f9201cc025006a0234029804f05da241412682e6806b013c0ae802500a6012423984770a6e00d40ad84fe806b013c23b802500a600d429b81f720ea00e4026d13720c500e6027802500a611dc01a802902ba11cc01c8268806b057402483290c8e024a014c02902b900968d1804f02ba00d401c8473009a06cc0cc830f004900d6239804f001207e48d1804d006a0bb406f80250426066201ac477009e00240fc91130366468c311804d08da0afc07d810f021a11cc0ae823522620d7c506813520ee1b34546801b04e2301c02f8303061e00d202fc26f0c12009421b843b037d013e02789532345013e027831b2345017611a801a809f0b1402784770d3e11b40ba80090fda193c31f814f0cde019466a800f0a6e093c03c8210809f0164236805308ba11dc0f4805d00c6017c0668125009e024417e80ca80c711b402c847700ba018c20388e5113e234c17e81230eaa06ca031c4e900a6018a02ec4e900a6117402e806b037e101c258884510aa213c196861905fe176c26c406b8afa0c540d082aa80bb049402e87910e9a1d6c20180d3038a055a02ec15500ba03f430c82ff09f1018e102885680b311cc127800904aa01c4035824f08da117403b82fd00fa273457a88df00b22bfc2ed8091014a1a3410080630ee616ac2fd407d88da093c34f82c50fda05d400480210c7e193c88981bb03f24204337800f19aa059403cc927078901de03b80b3080a226a03bc2c512ea01ac46f840500b101c60298851080a0502035c62f2345014e02691a3009a20d4055404d84be006404383ef001606da01cc009210900960ae801908ba00941568039009a11dc2368ae5119a29ec4558ada809b049422e82ad096e101c4c84039804a057422e8009007241e408681b301b609bc06f8a7908ad00e601281f7007601340ae801902ea00e423b846d021a0afc54581b31462036c094826f14a60ca432780df04ee208c22d403982ba006401d8053055a08d422e833d0e3a1d14384806b08ee11b415f807115e6292c1ff803880d7057400c82ad08ba11b415f8c49238d014e156845d114e11dc23682bf11ba17748e34025807601340ae801908ba01f401288a708ee11b446e88d50bb62bac0ed4025880a013401d807d00d6057400c845d02ea0024040811901c201e423b846d04e6075403881470e3a1c8438d85db0e8a1dd436a86fb00ee0544053896900a6126401285ff027a1ca40a790ee80a703b436e814b02f6048406c8053088501f6035815d0032117483c84b300fe11dc075807d09d901fe22e90790d2641f403ec74d0df601dc22b406b824a01ac25d807782ba002453c81fb0e562d32035c6fd0e3e41642ec88a4809b025c0ae8019009a02542398850809b025420080fc806f08fc021810b152d00a601b823502ea00240f28067009a00a403587ad1da901ae033803703ca013401482350f5a003c01b81e500ce0134004811c809b08d40ba80091bc6369429185ab0dd9012600c8827009a1354024404d8016168c0db4049801e09040fb803702ea039429b804d0b7e01241c08832809305d4194903d08a62aa201bcaa707de00fc6038019238224c430981770b42318200ec0ef1d110066127809f003a006405585f501a2) (ReplayFast.packedGroup 6 0x140ae800903c6070c0008963094d00360028e9b07aa363a000c2c5000200a40058ca680030b140068001035a009400a400d8002005c02581a902d6022c859815d0472301c1cc800d2226174c2488142802f0e7400081d3004e039a000c2c50002009422e82ad08e611dc01d82bf03862104024840700a50006162839d002e011406281f70032005c002800102120f042e98655031a418c17c4019802e00641b7839c80330e7400b8045021203a40cb80c30fce08fc0ae4017873a00140fb84e1207e14d40308001006a013417c400d83ea290a003cb4d006100160d980050032003402781b3003200340118039000e093c0e3834b002e07e2006c007049e006403e81c7003207e4003824f0696003400bc01700aa016a006c1b3007200340108009000a01045928b310039001e00c81b3000a001c02781b30032001c011803900ea006c00281c702ba00b40fc80e5169a09440288677017500b601c8005072602b2011c00500e1001e00d8019036600140e3852703f200240118069007201d401b8733005a1b8411a8b4d0de6011c142827b05463c6c0038edc808f071c0028069008e09fc161867b04c6334a023c005038e01a47838f1107b60f5c6e088fb125100de0368066805b011c0e3800500d207e4004802d0e661ba43608feb006e09fc13d8f2f0586096c87c4037805a071c0fc80090e661ba43608feb000a01a401b82851e260f3478d4037801200147848f0704b60b3c87c8f0a8047071c00c8005006e008a028c00320921b1a011c1c7003207e40d980050012070c0e3825903ae16ac081400d8042001400682891a61006e00c81b3000a006c011804f83ca0a1413f8f0e804706cc0028019003601c401c81c70045006e00c801b000a071c84e8068808f00140e0828504f63c5200dc0190366001400d800d04f60a2429a80791a9634c401c8d4d078240c48898d4f024e10a420d401b838e0064002801b006f00e4011c15d169a02b2010c27b0506011a00ec0051c560a24784401b838e00140d9818f0032040c0fc80090e661b8c359801b0bea2a1a00dc1c7000a06cc0c7810300121ccc37186b3005a174c317802080330b140fa81b30032006c00e82a500ad00760d98005038e007415286cc803b0a9401681b30102018a00dc023003300640fa81590366001400d801d00ce09fc22f401d82b206cc002801d03ca09fc6e48f1f07b63caa00ec1ff02b200740408b38803b06cc0ac8005040600744cf827f1b4a0f6c76a401d8366001405f827f1d8d006e00c8159003a01bc00c801d00360564564401b83ea006400d8039009e07d400c801b007200740ac803703fe071c2948fbd04061ba4396805106a610d46d483db1db101460ac801903ea080c03d83d51dad00de0ac8376803b193c653401b82b206cc002801b00be00741ed8084803b0014169401b82b2071c0d980050036007401b805d00a20524141811e80bb0014039822909bd01460ae823503fe1eb201bc1b303fe05640e38529000a3ef437486c1006e014410184111356277201bc1ff1f7a1ba4396800512061ad44b7401b82b2071c0d980051352006c0128ac90406240c03983d901ad006e0ff8159038e14a401b8fbd0dd21b040d98005037a15c44814019980e07d40ac81b3000a071c00c801b00ba01fc1d28219010d01fe0fa8019003601740ac81c7005a020c043815d044e01fc59c4087808a0dac165804b0ba643c40ca800b01522072041c159036600140e385630106080c5834083800a3b4c13f8ec880bb06cc00281c712da015c031820300ba0572031c00500c60a2c11b4063800a018a00dc01b0105021668d82831a41017e002814c803b05640d98005038e017c38682830039020e00c903f004e0224030c32902ba0184190405f836600140e38b3f04062d1a00cc1f50366001401c801912da017c03bc025006d017e0d9803900ae149c002820316be02d40394057800a019c145827f1a6100661b48025003216e45eb800b03b205740e185a30681013e1ce80368037057401c8045000a0424025832906420ce402f9152800b16fc00280198c4a000c87840138386004c027895c8027070c027819f12f5001603b8235000a015c0ac80850026006401285bf1f9232c445f81c702f246ec00d8226802702147fb81b300ae056403b80831f9232c406482cb0ba604ac1198841237608fc06d835f0136004c0b34083810a06cc02b81f5000a3f2435c80bf0516020a042c2bf00af01dc00281c703f200240f18fc900ad01de13080768107387c72982031a6901f61e9815c80ef00140ae9027038e07e400481c300b2202a02bc1b300ee0034023828b1e5a07940e38a41087210cc21d8175164a3ccc0968cd3085a3cba010c5ab075500160028fc9057e046c0028039038e07e47e482bd04a1001602b834700fa00840024057822e00860108bd700ad01f60108ca880f737b469382031b4d015e02b807b004233fc0e381f90ba611ac23883971bfa0e9c5b383e304f101ee03e81b3004233fc03d81eb205615ec14483cf1b0d01f603e805780ae044c8e090a480af071c0fc80210652091c128805680fb33fc0d98083010a009403e81c2810b33fc03d81b300fa020e12b80ba800b084c1ce80048103057403fc2350f5901f62d58f471caa37bc05b8d6c80f3021400181d080ef))) (q (q (ReplayFast.packedGroup 3 0x1a40788cb0802701dc0e1845d0dd6210402980650025007600e8077003e002c23481ad0dd6235c4b8898712fe26041c3802a803f01dc129401d80ee010a00dc82f0362065a00cc23500b1005e00f8030801f28e40184005800a3a42006c0050271000e0008017001a07c400c80250072003c00d815d000616dc0e58677035242048588acf21b5006e01c81b308ba01ac012800b08da16dc10780db108207741ab864f05a900663b5800d800205740fc800903c6070c00681b3003211dc4b14019800a0004253400d800207e4004815d03c6005c0018677169a045c056800d007a031200bd1a30ed606cc00081f90a8a) (ReplayFast.packedGroup 2 0x8ec4b180050faa415c17c400f802e01dc22e80110366007c001801303e207244b1806b00322104007803f02f9006603b81b301b6083a009c039006607e4003806904a208cc009401780ee11dc129400f83e211b400c816f02fa05fc0798105001e005a00ac01d08e601dc00a401388e611dc009804b02de)) (q (ReplayFast.packedGroup 1 0x45c50981b3000606b400587d50652005403a8001022e003401e801a80070044000800f0052045c509800103c240e40018033036607e4003800904a2) (ReplayFast.packedGroup 0 0x60004002901b04190016017820c80070104000c0150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25709 : (runProg 6 (evenMask 217) (s25709,get4 s25709 0) p25709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h40 h58 h68 h72 h76 h84 h86 h88 h90 h102 h104 h106 h116 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4470,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,(R (R Z5550 u36 36) u90 90),Z1038,Z1038⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6244,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3096,Z7027,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4814 u72 72) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1294,Z5738,Z1294,Z1294⟩,⟨Z2326,Z6462,Z2326,Z2326⟩,⟨(R u127 Z3261 127),(R Z7199 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5105 u36 36) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,Z5872,Z1510,Z1510⟩,⟨(R u49 Z2516 49),Z6666,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3542,Z7484,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5376 u36 36) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,Z6078,Z1800,Z1800⟩,⟨(R u38 Z2773 38),Z6896,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3873,Z7742,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4577 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1085,(R Z5583 u90 90),Z1085,Z1085⟩,⟨(R Z2131 u106 106),Z6280,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3153 127),Z7063,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4849 u36 36) u72 72),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1387,(R (R Z5770 u36 36) u106 106),Z1387,Z1387⟩,⟨Z2352,Z6518,Z2352,Z2352⟩,⟨(R u127 Z3295 127),Z7243,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5154 u36 36),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5962 u68 68),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),(R Z6718 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3618,Z7619,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z762 15),(R Z5411 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1874 38),Z6108,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2850 127),Z6919,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨(R Z3998 u72 72),Z7833,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4752 u72 72) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1159 88),(R Z5636 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2212,Z6334,Z2212,Z2212⟩,⟨Z3212,Z7118,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z434 65),(R Z4879 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1429 84),(R Z5787 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u38 Z2368 38),Z6555,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3357,Z7296,Z3357,Z3357⟩⟩,⟨⟨Z689,Z5191,Z689,Z689⟩,⟨Z1629,(R Z5998 u68 68),Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R Z6762 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3715,Z7647,Z3715,Z3715⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5472 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1930 38),Z6155,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),Z6959,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4170⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4791 u72 72) u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1248,Z5694,Z1248,Z1248⟩,⟨Z2245,Z6428,Z2245,Z2245⟩,⟨(R u63 Z3241 63),Z7163,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4901 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1491,(R Z5844 u106 106),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6596,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3488,Z7423,Z3488,Z3488⟩⟩,⟨⟨Z712,(R Z5348 u86 86),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6042,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6831 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3799,Z7692,Z3799,Z3799⟩⟩,⟨⟨(R Z941 u20 20),(R Z5521 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1978 40),Z6196,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3045 127),(R Z6989 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4502,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1064,(R Z5562 u90 90),Z1064,Z1064⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨(R u122 Z3109 122),Z7032,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4822 u72 72) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1302,Z5747,Z1302,Z1302⟩,⟨Z2338,Z6486,Z2338,Z2338⟩,⟨(R u63 Z3267 63),Z7222,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u76 Z603 76),Z5135,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1514,Z5903,Z1514,Z1514⟩,⟨(R u113 Z2525 113),Z6676,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3575,Z7569,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5381 u36 36) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1813,Z6084,Z1813,Z1813⟩,⟨(R Z2800 u102 102),Z6901,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3877,Z7746,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4621 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R Z5591 u106 106),Z1095,Z1095⟩,⟨Z2137,Z6298,Z2137,Z2137⟩,⟨(R u127 Z3164 127),Z7080,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4856 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,(R Z5774 u36 36),Z1392,Z1392⟩,⟨(R u38 Z2356 38),Z6526,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3300 127),Z7249,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5169,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5970 u68 68),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),(R Z6727 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3633,Z7628,Z3633,Z3633⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5420 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1912,Z6126,Z1912,Z1912⟩,⟨(R u40 Z2865 40),Z6928,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨(R (R Z4012 u36 36) u72 72),Z7844,(R (R Z4012 u36 36) u72 72),(R (R Z4012 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4758 u36 36) u72 72),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1167,Z5647,Z1167,Z1167⟩,⟨Z2219,Z6344,Z2219,Z2219⟩,⟨Z3218,Z7126,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4883 u72 72) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1439 76),(R Z5819 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2390,(R Z6560 u116 116),Z2390,Z2390⟩,⟨Z3417,Z7327,Z3417,Z3417⟩⟩,⟨⟨Z695,(R (R Z5317 u36 36) u86 86),Z695,Z695⟩,⟨Z1645,(R Z6012 u68 68),Z1645,Z1645⟩,⟨(R u113 Z2633 113),(R Z6808 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3733,Z7655,Z3733,Z3733⟩⟩,⟨⟨Z881,Z5503,Z881,Z881⟩,⟨(R u38 Z1934 38),Z6163,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),(R Z6968 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4258 u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4797 u72 72) u86 86),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1260,(R Z5709 u36 36),Z1260,Z1260⟩,⟨(R u76 Z2275 76),Z6436,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3249 127),Z7168,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5076 u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1497,(R Z5851 u106 106),Z1497,Z1497⟩,⟨Z2454,Z6615,Z2454,Z2454⟩,⟨Z3495,Z7432,Z3495,Z3495⟩⟩,⟨⟨Z717,(R (R Z5356 u86 86) u106 106),Z717,Z717⟩,⟨(R (R Z1759 u102 102) u106 106),Z6054,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2732 113),(R Z6840 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3828,Z7701,Z3828,Z3828⟩⟩,⟨⟨(R u84 Z951 84),(R Z5529 u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2022,Z6204,Z2022,Z2022⟩,⟨(R u127 Z3056 127),Z6996,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4534,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1071 u86 86),(R (R Z5568 u90 90) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2089,Z6260,Z2089,Z2089⟩,⟨(R Z3122 u116 116),Z7041,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z261,(R Z4827 u72 72),Z261,Z261⟩,⟨Z1343,(R (R Z5761 u36 36) u106 106),Z1343,Z1343⟩,⟨Z2343,Z6498,Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z7227,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z5143,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1518,Z5918,Z1518,Z1518⟩,⟨(R u113 Z2529 113),(R Z6692 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3591,Z7576,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5398 u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1846,(R Z6090 u116 116),Z1846,Z1846⟩,⟨(R (R Z2804 u86 86) u102 102),Z6906,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3881,Z7759,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4658 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1100 u24 24),Z5604,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2143,Z6308,Z2143,Z2143⟩,⟨(R Z3199 u58 58),Z7105,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4862 u36 36) u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1398,(R Z5779 u36 36),Z1398,Z1398⟩,⟨Z2360,Z6536,Z2360,Z2360⟩,⟨Z3319,Z7263,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z648 79),(R Z5177 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5984 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6735 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3642,Z7635,Z3642,Z3642⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5439,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1920 u102 102),Z6132,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2900 88),Z6934,(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4764 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5658,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2229,Z6408,Z2229,Z2229⟩,⟨Z3223,Z7133,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4887 u72 72) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,Z5828,Z1465,Z1465⟩,⟨(R Z2398 u102 102),Z6572,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3452,Z7343,Z3452,Z3452⟩⟩,⟨⟨Z703,(R (R Z5328 u86 86) u90 90),Z703,Z703⟩,⟨Z1655,(R Z6022 u68 68),Z1655,Z1655⟩,⟨(R Z2645 u116 116),(R Z6816 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3762,Z7674,Z3762,Z3762⟩⟩,⟨⟨(R Z888 u20 20),Z5507,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z6174,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6977,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4803 u36 36) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1283 u90 90),(R Z5715 u36 36),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2285,Z6443,Z2285,Z2285⟩,⟨(R u127 Z3253 127),Z7186,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5085 u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1502,Z5857,Z1502,Z1502⟩,⟨(R Z2501 u104 104),Z6622,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3505,(R Z7441 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z721,(R (R Z5363 u36 36) u86 86),Z721,Z721⟩,⟨(R (R Z1763 u102 102) u106 106),Z6060,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2743 113),(R Z6879 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3854,Z7710,Z3854,Z3854⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z5538 u90 90),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2028 u104 104),Z6216,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3063 127),(R Z7006 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4558 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1081,(R Z5573 u90 90),Z1081,Z1081⟩,⟨Z2121,Z6272,Z2121,Z2121⟩,⟨(R u63 Z3128 63),(R Z7050 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4839 u36 36) u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1369,(R Z5765 u36 36),Z1369,Z1369⟩,⟨Z2348,Z6510,Z2348,Z2348⟩,⟨(R u127 Z3291 127),(R Z7235 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z5149 u36 36),(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1529,(R Z5954 u68 68),Z1529,Z1529⟩,⟨(R u113 Z2534 113),(R Z6704 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3614,(R Z7585 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5402 u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1868 u68 68) u116 116),Z6096,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2840 127),Z6912,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨(R Z3978 u72 72),(R Z7766 u116 116),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),(R Z5615 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2151,Z6318,Z2151,Z2151⟩,⟨(R Z3203 u58 58),Z7110,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z406,(R (R Z4866 u36 36) u72 72),Z406,Z406⟩,⟨(R u84 Z1425 84),(R Z5783 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2364,Z6547,Z2364,Z2364⟩,⟨Z3326,(R Z7284 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),Z5186,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5990 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),(R Z6749 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3697,(R Z7640 u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5466 u36 36) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6140,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6941,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4784 u72 72) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,(R Z5668 u36 36),Z1236,Z1236⟩,⟨Z2240,Z6416,Z2240,Z2240⟩,⟨(R u63 Z3235 63),Z7158,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z477,(R Z4892 u72 72),Z477,Z477⟩,⟨Z1479,Z5836,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6586,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3460,Z7393,Z3460,Z3460⟩⟩,⟨⟨Z708,(R (R Z5339 u86 86) u90 90),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6034,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6824 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3767,Z7683,Z3767,Z3767⟩⟩,⟨⟨Z934,(R (R Z5511 u36 36) u90 90),Z934,Z934⟩,⟨(R u38 Z1942 38),Z6188,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z6982,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4810 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,(R Z5733 u106 106),Z1289,Z1289⟩,⟨(R Z2289 u106 106),Z6454,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3257 127),Z7192,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5099,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1506,Z5865,Z1506,Z1506⟩,⟨(R Z2505 u104 104),Z6656,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3527,Z7459,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z730 15),(R Z5371 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1796,Z6066,Z1796,Z1796⟩,⟨Z2753,Z6889,Z2753,Z2753⟩,⟨Z3863,Z7725,Z3863,Z3863⟩⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R (R Z5544 u36 36) u90 90) u106 106),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6226,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z3091,Z7012,Z3091,Z3091⟩,(R Z4401 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4486 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,(R (R Z5559 u90 90) u106 106),Z1046,Z1046⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6246,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u122 Z3100 122),(R Z7028 u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4815 u72 72) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1296,Z5739,Z1296,Z1296⟩,⟨Z2327,Z6464,Z2327,Z2327⟩,⟨(R u127 Z3263 127),Z7200,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5114 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1511,Z5883,Z1511,Z1511⟩,⟨(R u49 Z2517 49),Z6667,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3553,(R Z7486 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5378 u36 36) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z6080,Z1808,Z1808⟩,⟨Z2775,Z6897,Z2775,Z2775⟩,⟨Z3874,Z7743,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4578 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,(R Z5584 u90 90),Z1086,Z1086⟩,⟨(R Z2133 u106 106),(R Z6282 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3154 127),Z7066,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4851 u72 72),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1388,(R (R Z5771 u36 36) u106 106),Z1388,Z1388⟩,⟨(R u38 Z2353 38),Z6519,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3296 127),Z7244,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5155 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5964 u68 68),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R Z6719 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3619,Z7623,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),(R Z5412 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1879 38),Z6110,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2852 127),Z6920,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨(R Z4002 u72 72),Z7835,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4753 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1161 88),Z5638,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2214,Z6336,Z2214,Z2214⟩,⟨(R u122 Z3214 122),Z7120,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4880 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1430 76),(R Z5788 u36 36),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2377,Z6556,Z2377,Z2377⟩,⟨Z3359,Z7305,Z3359,Z3359⟩⟩,⟨⟨Z690,(R (R Z5313 u86 86) u90 90),Z690,Z690⟩,⟨(R Z1630 u24 24),(R Z6000 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),(R Z6782 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3716,Z7648,Z3716,Z3716⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1931 38),Z6156,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),Z6960,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4174⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4792 u72 72) u86 86) u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1256,Z5702,Z1256,Z1256⟩,⟨Z2248,Z6430,Z2248,Z2248⟩,⟨(R u63 Z3242 63),(R Z7164 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z484,(R Z4902 u72 72),Z484,Z484⟩,⟨Z1494,(R Z5847 u106 106),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6608,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3489,Z7424,Z3489,Z3489⟩⟩,⟨⟨Z714,(R Z5350 u86 86),Z714,Z714⟩,⟨Z1712,Z6044,Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R Z6834 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3800,Z7693,Z3800,Z3800⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5522 u36 36) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2015,Z6198,Z2015,Z2015⟩,⟨(R u127 Z3049 127),Z6990,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4310 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4506,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1065,(R Z5563 u90 90),Z1065,Z1065⟩,⟨Z2084,Z6254,Z2084,Z2084⟩,⟨(R u122 Z3110 122),(R Z7034 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z244,(R (R Z4823 u72 72) u90 90),Z244,Z244⟩,⟨Z1305,Z5748,Z1305,Z1305⟩,⟨Z2340,Z6488,Z2340,Z2340⟩,⟨(R u63 Z3268 63),Z7223,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z604 76),Z5137,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1515,Z5907,Z1515,Z1515⟩,⟨(R u113 Z2526 113),Z6682,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3578,Z7572,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z747 79),(R Z5393 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,Z6086,Z1814,Z1814⟩,⟨(R Z2801 u86 86),Z6902,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3878,Z7755,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4634,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,Z5597,Z1096,Z1096⟩,⟨Z2138,Z6302,Z2138,Z2138⟩,⟨(R u127 Z3165 127),Z7098,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4857 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,(R Z5775 u36 36),Z1393,Z1393⟩,⟨(R u38 Z2357 38),Z6527,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3316,Z7253,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z645 79),(R Z5173 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5978 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z6728 u68 68) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3637,(R Z7630 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5424 u90 90) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1913,Z6127,Z1913,Z1913⟩,⟨(R u40 Z2871 40),(R Z6929 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨(R Z4018 u72 72),(R Z7849 u116 116),(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨Z88,(R Z4760 u72 72),Z88,Z88⟩,⟨Z1171,Z5648,Z1171,Z1171⟩,⟨Z2223,Z6404,Z2223,Z2223⟩,⟨(R u122 Z3220 122),Z7129,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4884 u72 72) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5823,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6562,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3418,Z7330,Z3418,Z3418⟩⟩,⟨⟨Z696,(R Z5323 u86 86),Z696,Z696⟩,⟨(R u88 Z1646 88),(R Z6014 u68 68),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2634 113),(R Z6812 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3756,Z7662,Z3756,Z3756⟩⟩,⟨⟨Z882,Z5504,Z882,Z882⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6164,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u122 Z2992 122),Z6969,(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R (R Z4259 u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4798 u72 72) u86 86),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1273,(R (R Z5710 u36 36) u106 106),Z1273,Z1273⟩,⟨Z2276,(R Z6438 u116 116),Z2276,Z2276⟩,⟨(R u127 Z3250 127),(R Z7170 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,(R Z5077 u86 86),Z512,Z512⟩,⟨Z1499,Z5853,Z1499,Z1499⟩,⟨(R u40 Z2465 40),Z6616,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3496,Z7434,Z3496,Z3496⟩⟩,⟨⟨Z718,(R Z5358 u86 86),Z718,Z718⟩,⟨(R (R Z1760 u102 102) u106 106),Z6056,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2733 113),(R Z6844 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3829,Z7703,Z3829,Z3829⟩⟩,⟨⟨(R u84 Z952 84),(R Z5531 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2024 u104 104),Z6210,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3057 127),Z6997,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4330 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4538,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),(R (R Z5569 u90 90) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2095,Z6262,Z2095,Z2095⟩,⟨Z3124,Z7043,Z3124,Z3124⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4828 u36 36) u72 72),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1355,(R Z5762 u36 36),Z1355,Z1355⟩,⟨Z2344,Z6500,Z2344,Z2344⟩,⟨(R u63 Z3272 63),Z7228,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z5144,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1519,Z5931,Z1519,Z1519⟩,⟨(R u113 Z2530 113),Z6695,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3595,Z7578,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5399 u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6092 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6907,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3885,Z7761,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4678,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1102 u24 24),(R (R Z5610 u36 36) u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2145,Z6310,Z2145,Z2145⟩,⟨(R Z3200 u58 58),Z7107,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4863 u36 36) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1401,(R Z5780 u36 36),Z1401,Z1401⟩,⟨Z2361,Z6538,Z2361,Z2361⟩,⟨Z3320,Z7270,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),Z5178,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5986 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2574 113),(R Z6736 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3644,Z7637,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z794 79),Z5440,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1922 u102 102),Z6134,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6935,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4765 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5659,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2236,Z6410,Z2236,Z2236⟩,⟨Z3227,(R Z7134 u116 116),Z3227,Z3227⟩⟩,⟨⟨Z459,(R (R Z4888 u72 72) u106 106),Z459,Z459⟩,⟨Z1470,Z5832,Z1470,Z1470⟩,⟨(R (R Z2399 u102 102) u106 106),Z6580,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3454,Z7348,Z3454,Z3454⟩⟩,⟨⟨Z704,(R (R Z5329 u86 86) u90 90),Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6024 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2669 u20 20),(R Z6818 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3763,Z7678,Z3763,Z3763⟩⟩,⟨⟨Z889,Z5508,Z889,Z889⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6182,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6978,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩,(R Z4267 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4806 u72 72) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1285 u90 90),(R Z5716 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u76 Z2286 76),Z6444,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3254 127),Z7189,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5087 u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1503,Z5858,Z1503,Z1503⟩,⟨(R Z2502 u104 104),Z6623,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3517,Z7442,Z3517,Z3517⟩⟩,⟨⟨Z722,(R (R Z5366 u86 86) u106 106),Z722,Z722⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6884,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3858,Z7719,Z3858,Z3858⟩⟩,⟨⟨(R u84 Z998 84),(R Z5539 u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2029,Z6218,Z2029,Z2029⟩,⟨Z3068,Z7007,Z3068,Z3068⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4560 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R Z5577 u90 90),Z1082,Z1082⟩,⟨Z2122,Z6274,Z2122,Z2122⟩,⟨(R u63 Z3140 63),Z7051,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4845 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1371,(R Z5766 u36 36),Z1371,Z1371⟩,⟨Z2349,Z6512,Z2349,Z2349⟩,⟨(R u127 Z3292 127),Z7236,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R (R Z5150 u36 36) u106 106),(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1530,(R Z5956 u68 68),Z1530,Z1530⟩,⟨(R u113 Z2536 113),(R Z6713 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3615,Z7586,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),(R Z5404 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6102,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2846 127),Z6913,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨(R (R Z3986 u72 72) u86 86),Z7810,(R (R Z3986 u72 72) u86 86),(R (R Z3986 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4709,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1154 u24 24),(R Z5625 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,Z6320,Z2154,Z2154⟩,⟨(R u122 Z3208 122),Z7114,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4867 u36 36) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1426 76),(R Z5784 u36 36),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u38 Z2365 38),Z6548,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3327,Z7285,Z3327,Z3327⟩⟩,⟨⟨Z671,Z5187,Z671,Z671⟩,⟨Z1606,(R Z5992 u68 68),Z1606,Z1606⟩,⟨Z2594,(R Z6753 u68 68),Z2594,Z2594⟩,⟨Z3703,Z7641,Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5469 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6146,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6942,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4786 u72 72) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1238,(R Z5669 u36 36),Z1238,Z1238⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨(R u63 Z3237 63),Z7159,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z478,(R Z4898 u72 72),Z478,Z478⟩,⟨Z1481,(R Z5839 u106 106),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6588,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3462,Z7411,Z3462,Z3462⟩⟩,⟨⟨Z709,(R Z5340 u86 86),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6036,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6825 u68 68),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3774,(R Z7685 u116 116),Z3774,Z3774⟩⟩,⟨⟨Z935,(R (R Z5514 u90 90) u106 106),Z935,Z935⟩,⟨(R u38 Z1943 38),Z6190,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3024 63),Z6984,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4811 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R Z5734 u106 106),Z1290,Z1290⟩,⟨Z2295,Z6456,Z2295,Z2295⟩,⟨(R u127 Z3258 127),Z7193,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5102 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1507,Z5869,Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z6659,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3528,Z7475,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z731 15),(R Z5372 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,Z6068,Z1797,Z1797⟩,⟨(R u38 Z2767 38),Z6890,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3864,(R Z7727 u116 116),Z3864,Z3864⟩⟩,⟨⟨Z1023,(R (R Z5547 u36 36) u90 90),Z1023,Z1023⟩,⟨(R u40 Z2038 40),Z6228,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3092 u58 58),(R Z7013 u116 116),(R Z3092 u58 58),(R Z3092 u58 58)⟩,(R Z4418 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4494,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1048,(R Z5560 u90 90),Z1048,Z1048⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6248,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u122 Z3101 122),Z7029,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4816 u36 36) u72 72) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1299,Z5741,Z1299,Z1299⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨(R u63 Z3265 63),Z7215,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z595 76),Z5127,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1512,Z5890,Z1512,Z1512⟩,⟨(R u49 Z2518 49),Z6674,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3557,Z7567,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5379 u36 36) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,Z6082,Z1809,Z1809⟩,⟨Z2781,(R Z6898 u116 116),Z2781,Z2781⟩,⟨Z3875,Z7744,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4579 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,(R Z5585 u90 90),Z1093,Z1093⟩,⟨(R Z2134 u106 106),Z6286,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3162 127),Z7069,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4852 u72 72) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,(R (R Z5772 u36 36) u106 106),Z1389,Z1389⟩,⟨Z2354,Z6520,Z2354,Z2354⟩,⟨(R u127 Z3297 127),(R Z7245 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5156 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u86 86),(R Z5966 u68 68),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2544 49),(R Z6720 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3620,(R Z7624 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z767 15),(R Z5413 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1891,Z6118,Z1891,Z1891⟩,⟨Z2855,Z6921,Z2855,Z2855⟩,⟨(R Z4006 u72 72),(R Z7837 u116 116),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4756 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),Z5639,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2217,(R Z6338 u116 116),Z2217,Z2217⟩,⟨(R u122 Z3215 122),Z7124,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4881 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5817 u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2378,(R Z6558 u116 116),Z2378,Z2378⟩,⟨Z3397,Z7321,Z3397,Z3397⟩⟩,⟨⟨Z692,(R Z5314 u86 86),Z692,Z692⟩,⟨(R Z1631 u24 24),(R Z6006 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6791 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3719,(R Z7649 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1932 38),(R Z6160 u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2955 113),Z6966,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4186⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4795 u72 72) u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1257,Z5704,Z1257,Z1257⟩,⟨Z2254,Z6432,Z2254,Z2254⟩,⟨(R u63 Z3247 63),Z7165,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4903 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1495,(R Z5848 u106 106),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6610,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3491,Z7429,Z3491,Z3491⟩⟩,⟨⟨Z715,(R Z5352 u86 86),Z715,Z715⟩,⟨(R u38 Z1730 38),Z6050,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2727 113),(R Z6835 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3813,(R Z7694 u116 116),Z3813,Z3813⟩⟩,⟨⟨(R u84 Z949 84),(R (R Z5525 u90 90) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2016,Z6200,Z2016,Z2016⟩,⟨(R u127 Z3050 127),Z6993,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4314 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4510,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1069,(R (R Z5566 u90 90) u106 106),Z1069,Z1069⟩,⟨Z2086,Z6256,Z2086,Z2086⟩,⟨(R u122 Z3113 122),Z7038,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z247,(R (R Z4824 u72 72) u90 90),Z247,Z247⟩,⟨(R Z1311 u58 58),Z5749,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2341,Z6494,Z2341,Z2341⟩,⟨(R u63 Z3269 63),(R Z7224 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z607 76),(R Z5138 u36 36),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1516,Z5911,Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6683,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3585,Z7574,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z748 79),(R Z5394 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,Z6087,Z1815,Z1815⟩,⟨(R (R Z2802 u86 86) u102 102),Z6904,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3879,(R Z7756 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4636,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1097 u24 24),(R Z5598 u36 36),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2140,Z6304,Z2140,Z2140⟩,⟨(R u127 Z3166 127),Z7103,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4860 u36 36) u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z5776 u36 36),Z1394,Z1394⟩,⟨Z2358,Z6528,Z2358,Z2358⟩,⟨Z3317,(R Z7254 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z646 79),(R Z5174 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5980 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6729 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3639,Z7633,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z788 79),(R Z5430 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1918 u102 102),Z6128,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2881 u24 24),Z6930,(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R (R Z4022 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4761 u72 72) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,(R Z5653 u36 36),Z1181,Z1181⟩,⟨Z2224,Z6406,Z2224,Z2224⟩,⟨(R u122 Z3221 122),Z7131,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4885 u72 72) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z5824,Z1447,Z1447⟩,⟨(R (R Z2396 u102 102) u106 106),Z6563,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3420,Z7332,Z3420,Z3420⟩⟩,⟨⟨Z697,(R Z5325 u86 86),Z697,Z697⟩,⟨(R u88 Z1647 88),(R Z6016 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2635 113),(R Z6813 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3759,Z7665,Z3759,Z3759⟩⟩,⟨⟨(R Z885 u20 20),Z5505,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6170,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u122 Z3002 122),Z6971,(R u122 Z3002 122),(R u122 Z3002 122)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z4801 u72 72),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1274,(R Z5713 u36 36),Z1274,Z1274⟩,⟨(R u76 Z2277 76),(R Z6439 u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3251 127),Z7173,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5078 u36 36) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1500,Z5855,Z1500,Z1500⟩,⟨Z2477,(R Z6618 u116 116),Z2477,Z2477⟩,⟨Z3498,Z7439,Z3498,Z3498⟩⟩,⟨⟨Z719,(R Z5359 u86 86),Z719,Z719⟩,⟨(R Z1761 u102 102),Z6058,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6846 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3830,Z7707,Z3830,Z3830⟩⟩,⟨⟨(R u84 Z953 84),(R (R Z5532 u36 36) u90 90),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2025 u104 104),Z6212,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6998 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),(R (R Z5571 u90 90) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2107,Z6264,Z2107,Z2107⟩,⟨(R u63 Z3126 63),Z7048,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4832 u72 72),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1356,(R Z5763 u36 36),Z1356,Z1356⟩,⟨Z2345,Z6502,Z2345,Z2345⟩,⟨(R u63 Z3273 63),Z7233,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 Z614 76),Z5145,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1520,Z5939,Z1520,Z1520⟩,⟨(R u113 Z2531 113),Z6696,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3602,Z7583,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5400 u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6094,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2834 127),Z6908,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3886,(R Z7763 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z5613 u36 36),Z1129,Z1129⟩,⟨Z2147,Z6314,Z2147,Z2147⟩,⟨Z3201,Z7108,Z3201,Z3201⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4864 u36 36) u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1407,(R Z5781 u36 36),Z1407,Z1407⟩,⟨(R u38 Z2362 38),Z6539,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3324,Z7279,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),Z5179,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5987 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6738 u68 68),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3649,Z7638,Z3649,Z3649⟩⟩,⟨⟨Z811,Z5451,Z811,Z811⟩,⟨Z1923,Z6136,Z1923,Z1923⟩,⟨Z2912,Z6936,Z2912,Z2912⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4766 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z5662,(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2237,Z6412,Z2237,Z2237⟩,⟨(R u63 Z3232 63),Z7135,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z465,(R Z4890 u72 72),Z465,Z465⟩,⟨Z1471,Z5833,Z1471,Z1471⟩,⟨(R (R Z2400 u102 102) u106 106),Z6582,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3456,Z7351,Z3456,Z3456⟩⟩,⟨⟨Z705,(R (R (R Z5330 u36 36) u86 86) u90 90),Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6030,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6819 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3764,(R Z7679 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5509 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6184,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),(R Z6979 u116 116),(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4808 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1286 u90 90),Z5728,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u76 Z2287 76),Z6450,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3255 127),Z7190,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5092 u36 36),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1504,Z5859,Z1504,Z1504⟩,⟨Z2503,Z6624,Z2503,Z2503⟩,⟨Z3521,Z7449,Z3521,Z3521⟩⟩,⟨⟨Z723,(R Z5368 u86 86),Z723,Z723⟩,⟨(R Z1788 u36 36),Z6063,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z6885,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3860,Z7723,Z3860,Z3860⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5541 u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6220,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z3071,Z7010,Z3071,Z3071⟩,(R Z4374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4574 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1083,(R Z5581 u90 90),Z1083,Z1083⟩,⟨Z2125,Z6276,Z2125,Z2125⟩,⟨(R u127 Z3151 127),Z7055,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4846 u72 72),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1381,(R (R Z5768 u36 36) u106 106),Z1381,Z1381⟩,⟨(R u38 Z2350 38),Z6514,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3293 127),Z7238,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z618,(R Z5152 u36 36),Z618,Z618⟩,⟨Z1536,(R Z5959 u68 68),Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R Z6714 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3616,Z7593,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z760 15),(R Z5406 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6104,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),(R Z6914 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨(R Z3990 u72 72),Z7813,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1156 88),(R Z5633 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2159 u58 58),Z6326,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3209 122),(R Z7115 u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4876 u72 72) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1427,(R Z5785 u36 36),Z1427,Z1427⟩,⟨(R u38 Z2366 38),Z6551,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3351,Z7288,Z3351,Z3351⟩⟩,⟨⟨Z683,Z5189,Z683,Z683⟩,⟨(R Z1627 u24 24),(R Z5994 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6754 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3706,Z7644,Z3706,Z3706⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5470 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6150,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6943 u116 116),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4788 u72 72) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1241,(R Z5689 u106 106),Z1241,Z1241⟩,⟨Z2242,Z6420,Z2242,Z2242⟩,⟨(R u63 Z3238 63),(R Z7160 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4899 u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1482,(R Z5840 u106 106),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6590 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3463,Z7412,Z3463,Z3463⟩⟩,⟨⟨Z710,(R Z5341 u86 86),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6038,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z6827 u68 68),Z2700,Z2700⟩,⟨Z3793,Z7689,Z3793,Z3793⟩⟩,⟨⟨(R Z939 u20 20),(R Z5517 u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u38 Z1944 38),Z6192,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3025 63),Z6987,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4298 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4812 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,(R Z5735 u106 106),Z1291,Z1291⟩,⟨Z2300,Z6458,Z2300,Z2300⟩,⟨(R u127 Z3259 127),Z7197,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5103 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1508,Z5870,Z1508,Z1508⟩,⟨(R u49 Z2514 49),Z6660,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3531,Z7479,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5374 u36 36) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1798,Z6070,Z1798,Z1798⟩,⟨Z2768,Z6891,Z2768,Z2768⟩,⟨Z3866,Z7728,Z3866,Z3866⟩⟩,⟨⟨Z1025,(R (R Z5548 u36 36) u90 90),Z1025,Z1025⟩,⟨(R u40 Z2039 40),Z6236,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3093 u58 58),Z7014,(R Z3093 u58 58),(R Z3093 u58 58)⟩,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1063,(R Z5561 u90 90),Z1063,Z1063⟩,⟨(R u40 Z2050 40),Z6250,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3107,(R Z7031 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4818 u72 72) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1300,Z5743,Z1300,Z1300⟩,⟨Z2330,Z6480,Z2330,Z2330⟩,⟨(R u63 Z3266 63),Z7216,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z601 76),(R Z5128 u36 36),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1513,Z5895,Z1513,Z1513⟩,⟨(R u49 Z2524 49),Z6675,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3566,Z7568,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5380 u36 36) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1812,Z6083,Z1812,Z1812⟩,⟨Z2790,Z6899,Z2790,Z2790⟩,⟨Z3876,(R Z7745 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z35,(R Z4580 u36 36),Z35,Z35⟩,⟨Z1094,Z5587,Z1094,Z1094⟩,⟨Z2135,Z6288,Z2135,Z2135⟩,⟨(R u127 Z3163 127),Z7078,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4855 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R (R Z5773 u36 36) u106 106),Z1390,Z1390⟩,⟨Z2355,(R Z6522 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3298 127),Z7246,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5168,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5968 u68 68),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),(R Z6721 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3632,Z7625,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z768 15),(R Z5414 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z6124,Z1911,Z1911⟩,⟨Z2859,Z6922,Z2859,Z2859⟩,⟨(R (R Z4010 u36 36) u72 72),(R Z7843 u116 116),(R (R Z4010 u36 36) u72 72),(R (R Z4010 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4757 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1165 88),Z5641,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2218,Z6342,Z2218,Z2218⟩,⟨(R u122 Z3216 122),(R Z7125 u116 116),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4882 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1438 84),(R Z5818 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2384,(R Z6559 u116 116),Z2384,Z2384⟩,⟨Z3413,Z7322,Z3413,Z3413⟩⟩,⟨⟨Z694,(R Z5315 u86 86),Z694,Z694⟩,⟨(R u88 Z1643 88),(R Z6008 u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2632 113),(R Z6807 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3722,Z7650,Z3722,Z3722⟩⟩,⟨⟨Z864,Z5496,Z864,Z864⟩,⟨(R u38 Z1933 38),Z6162,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),Z6967,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4796 u72 72) u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1259,Z5706,Z1259,Z1259⟩,⟨Z2273,Z6434,Z2273,Z2273⟩,⟨(R u127 Z3248 127),(R Z7167 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5074 u86 86) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1496,(R Z5850 u106 106),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6612,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3493,Z7430,Z3493,Z3493⟩⟩,⟨⟨Z716,(R (R Z5353 u36 36) u86 86),Z716,Z716⟩,⟨(R Z1736 u36 36),Z6052,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6837 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3823,Z7695,Z3823,Z3823⟩⟩,⟨⟨(R u84 Z950 84),(R Z5528 u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2019,Z6202,Z2019,Z2019⟩,⟨(R u127 Z3051 127),Z6995,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4522,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),(R (R Z5567 u90 90) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2087,Z6258,Z2087,Z2087⟩,⟨Z3116,Z7040,Z3116,Z3116⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4825 u72 72) u90 90),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1341,Z5750,Z1341,Z1341⟩,⟨Z2342,Z6496,Z2342,Z2342⟩,⟨(R u63 Z3270 63),Z7225,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u76 Z610 76),Z5140,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1517,Z5915,Z1517,Z1517⟩,⟨(R u113 Z2528 113),Z6684,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3589,(R Z7575 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5397 u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z6088,Z1817,Z1817⟩,⟨(R (R Z2803 u86 86) u102 102),Z6905,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3880,Z7757,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4638,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u24 24),(R Z5601 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2141,Z6306,Z2141,Z2141⟩,⟨Z3177,(R Z7104 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4861 u36 36) u72 72) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1395,(R Z5777 u36 36),Z1395,Z1395⟩,⟨(R u38 Z2359 38),Z6534,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3318,Z7255,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z647 79),(R Z5175 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5982 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6731 u68 68),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3641,Z7634,Z3641,Z3641⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5436 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1919 u102 102),Z6130,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2889 88),Z6933,(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4762 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5656 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2225,Z6407,Z2225,Z2225⟩,⟨(R u122 Z3222 122),Z7132,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4886 u72 72) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,Z5825,Z1452,Z1452⟩,⟨(R Z2397 u106 106),Z6564,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3451,Z7338,Z3451,Z3451⟩⟩,⟨⟨Z702,(R (R Z5327 u86 86) u90 90),Z702,Z702⟩,⟨(R u88 Z1650 88),(R (R Z6018 u68 68) u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2636 113),(R Z6814 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3760,Z7673,Z3760,Z3760⟩⟩,⟨⟨(R Z887 u20 20),Z5506,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6172,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6972,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,(R Z4263 u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4802 u72 72),Z194,Z194⟩,⟨(R Z1282 u90 90),(R Z5714 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2278 76),Z6442,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3252 127),Z7177,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5084 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1501,Z5856,Z1501,Z1501⟩,⟨Z2492,(R Z6620 u116 116),Z2492,Z2492⟩,⟨Z3500,Z7440,Z3500,Z3500⟩⟩,⟨⟨Z720,(R Z5362 u86 86),Z720,Z720⟩,⟨(R Z1762 u106 106),Z6059,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2739 113),(R Z6861 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3832,Z7708,Z3832,Z3832⟩⟩,⟨⟨Z969,(R (R Z5535 u90 90) u106 106),Z969,Z969⟩,⟨(R Z2027 u104 104),Z6214,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3062 127),Z6999,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R Z5572 u90 90),Z1075,Z1075⟩,⟨Z2108,Z6270,Z2108,Z2108⟩,⟨(R u63 Z3127 63),Z7049,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4836 u72 72),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1366,(R Z5764 u36 36),Z1366,Z1366⟩,⟨Z2347,Z6504,Z2347,Z2347⟩,⟨(R u63 Z3274 63),Z7234,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z5147,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1525,Z5947,Z1525,Z1525⟩,⟨(R u113 Z2533 113),(R Z6702 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3613,Z7584,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5401 u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6095,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),Z6909,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨(R Z3911 u86 86),Z7764,(R Z3911 u86 86),(R Z3911 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4694,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,(R Z5614 u36 36),Z1142,Z1142⟩,⟨Z2149,Z6316,Z2149,Z2149⟩,⟨(R Z3202 u58 58),Z7109,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4865 u36 36) u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5782 u36 36),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u38 Z2363 38),Z6540,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3325,Z7283,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),Z5183,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5988 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6746 u68 68),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3651,Z7639,Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5460,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6138,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u49 Z2932 49),Z6937,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4767 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R (R Z5665 u36 36) u106 106),Z1235,Z1235⟩,⟨Z2238,Z6414,Z2238,Z2238⟩,⟨(R u63 Z3234 63),Z7150,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z476,(R Z4891 u72 72),Z476,Z476⟩,⟨Z1478,Z5834,Z1478,Z1478⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨Z3458,Z7360,Z3458,Z3458⟩⟩,⟨⟨Z706,(R (R (R Z5333 u86 86) u90 90) u106 106),Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6032,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6821 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3765,Z7680,Z3765,Z3765⟩⟩,⟨⟨Z917,(R Z5510 u90 90),Z917,Z917⟩,⟨(R u38 Z1941 38),Z6186,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6980,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4809 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,Z5729,Z1287,Z1287⟩,⟨(R u76 Z2288 76),Z6452,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3256 127),Z7191,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5098,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1505,Z5864,Z1505,Z1505⟩,⟨(R Z2504 u104 104),Z6654,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3524,Z7451,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z726 15),(R Z5369 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1789 u36 36),Z6064,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2750,Z6886,Z2750,Z2750⟩,⟨Z3861,(R Z7724 u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5543 u36 36) u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6222 u116 116),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3079,Z7011,Z3079,Z3079⟩,(R Z4378 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4576 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1084,(R Z5582 u90 90),Z1084,Z1084⟩,⟨(R Z2130 u106 106),Z6278,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3152 127),Z7058,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4848 u72 72),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1382,(R (R Z5769 u36 36) u106 106),Z1382,Z1382⟩,⟨Z2351,Z6516,Z2351,Z2351⟩,⟨(R u127 Z3294 127),Z7239,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5153 u36 36),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1542,(R Z5960 u68 68),Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R Z6716 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3617,(R Z7594 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z761 15),(R Z5408 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6915,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨(R (R Z3994 u72 72) u90 90),(R Z7815 u116 116),(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4711,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1158 88),(R Z5634 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2191,Z6330,Z2191,Z2191⟩,⟨(R u122 Z3210 122),Z7116,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4877 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5786 u36 36),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2367,Z6552,Z2367,Z2367⟩,⟨Z3352,(R Z7290 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z688,Z5190,Z688,Z688⟩,⟨(R Z1628 u24 24),(R Z5996 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2596 49),(R Z6759 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3707,Z7646,Z3707,Z3707⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5471 u36 36),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1929 38),Z6154,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6944,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4789 u36 36) u72 72) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,Z5693,Z1247,Z1247⟩,⟨Z2243,Z6426,Z2243,Z2243⟩,⟨(R u63 Z3239 63),Z7161,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4900 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1490,(R Z5843 u106 106),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6594,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3465,Z7421,Z3465,Z3465⟩⟩,⟨⟨Z711,(R (R Z5345 u86 86) u106 106),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6829 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3794,Z7691,Z3794,Z3794⟩⟩,⟨⟨(R Z940 u20 20),(R Z5520 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6194,Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z6988,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4813 u72 72) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,(R Z5736 u106 106),Z1293,Z1293⟩,⟨Z2318,Z6460,Z2318,Z2318⟩,⟨(R u127 Z3260 127),Z7198,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5104 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1509,Z5871,Z1509,Z1509⟩,⟨(R u49 Z2515 49),(R Z6664 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3536,Z7481,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,Z6072,Z1799,Z1799⟩,⟨(R u38 Z2769 38),Z6893,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3868,(R Z7730 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z1037,(R (R Z5549 u36 36) u90 90),Z1037,Z1037⟩,⟨(R u40 Z2040 40),Z6242,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3094 u58 58),(R Z7024 u116 116),(R Z3094 u58 58),(R Z3094 u58 58)⟩,Z4466⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25709 ok25709)
