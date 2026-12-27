import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s27595 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981891931620196380) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1134999473396187176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173398212802) (lf 891817741928415288) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986896947) (lf 8707746001783609655338) (lf 7986896947) (lf 7986896947))) (node (node (lf 92368641532038) (lf 6420223621556246741008) (lf 92368641532038) (lf 92368641532038)) (node (lf 33538124849165) (lf 8855256906177794457646) (lf 33538124849165) (lf 33538124849165)) (node (lf 16577650899) (lf 828737101985251336) (lf 16577650899) (lf 16577650899)) (node (lf 16980484317) (lf 8117513249515194957880) (lf 16980484317) (lf 16980484317))) (node (node (lf 1204243) (lf 783712100156669976) (lf 1204243) (lf 1204243)) (node (lf 1396180759429439510) (lf 981901273039798344) (lf 1396180759429439510) (lf 1396180759429439510)) (node (lf 1585337444088922144) (lf 8560054939110678544396) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3490077)) (node (node (lf 33537050976269) (lf 8264916049926136627228) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107757) (lf 860290892316508172) (lf 8389107757) (lf 8389107757)) (node (lf 7315742795) (lf 8707709960891962720276) (lf 7315742795) (lf 7315742795)) (lf 3318163))) (node (node (node (lf 873778601320824964) (lf 1008913531129298998) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57727649128485) (lf 95669054717996) (lf 57727649128485) (lf 57727649128485)) (node (lf 16175079631) (lf 909834883244310596) (lf 16175079631) (lf 16175079631)) (node (lf 16913416404) (lf 1062950674377408560) (lf 16913416404) (lf 16913416404))) (node (node (lf 1155085) (lf 6715398548333900709904) (lf 1155085) (lf 1155085)) (node (lf 1360113478899417102) (lf 138550143057966) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 121510733439179) (lf 891787497708060680) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 8560235113882099269700) (lf 2105535) (lf 2105535))) (node (node (lf 5704458261) (lf 94562832187416) (lf 5704458261) (lf 5704458261)) (node (lf 8120639543) (lf 123159664394326) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 8560117989505461846028) (lf 1925351) (lf 1925351)) (lf 3359023)) (node (node (lf 121506572181645) (lf 819740902141902876) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 1044916484390510612) (lf 1564847) (lf 1564847)) (node (lf 110016824881924623630630956) (lf 97859890708516) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3309933))) (node (node (node (lf 13221601413) (lf 1008919579315667022) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 8264979109117012951084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410953392339) (lf 945866978798223434) (lf 120410953392339) (lf 120410953392339)) (node (lf 1693423836756623464) (lf 1062958370958917680) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 774698310208405636) (lf 963849490866438160) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 954863182198407222) (lf 62125695672337) (lf 62125695672337)) (node (lf 68725987057749) (lf 8560136001704948105224) (lf 68725987057749) (lf 68725987057749)) (lf 8657969249)) (node (node (lf 5838921751) (lf 100060390408216) (lf 5838921751) (lf 5838921751)) (node (lf 1515688) (lf 9298239993616737894484) (lf 1515688) (lf 1515688)) (node (lf 15638241477) (lf 882786895388770324) (lf 15638241477) (lf 15638241477)) (lf 3506497)) (node (node (lf 778255) (lf 10469965852) (lf 778255) (lf 778255)) (node (lf 11953868501719538221060) (lf 129755190755364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1135037413930598572) (lf 882808885621522468) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847))) (node (node (node (lf 1122313) (lf 963849490866044944) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 7822347323339725979692) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 6936606350433440595976) (lf 1745107) (lf 1745107)) (node (lf 16846250171) (lf 7231970454783723536440) (lf 16846250171) (lf 16846250171))) (node (node (lf 9346855575561) (lf 8855391997673941401616) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053390676114) (lf 116560715481146) (lf 133053390676114) (lf 133053390676114)) (node (lf 123709890928797) (lf 6936642381429482881036) (lf 123709890928797) (lf 123709890928797)) (lf 3293453)) (node (node (lf 3959660571) (lf 954876376337989656) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 860288693024784392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908841) (lf 7453286327881157722132) (lf 1908841) (lf 1908841)) (lf 3440975)) (node (node (lf 270365) (lf 8855211866882985787432) (lf 270365) (lf 270365)) (node (lf 118211393151111) (lf 129755190755376) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974385) (lf 846770192460939306) (lf 1974385) (lf 1974385)) (lf 963877532305375248)))) (node (node (node (node (lf 155659) (lf 878297596123529256) (lf 155659) (lf 155659)) (node (lf 12282306695) (lf 119858042454056) (lf 12282306695) (lf 12282306695)) (node (lf 8634058124478159274122) (lf 990893079467360312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056435) (lf 828760191729549360) (lf 2056435) (lf 2056435))) (node (node (lf 5033271307) (lf 8264898028930557345808) (lf 5033271307) (lf 5033271307)) (node (lf 90673421238059478307651620) (lf 927837185985019950) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16577650839) (lf 1044909887320260616) (lf 16577650839) (lf 16577650839)) (node (lf 1056891) (lf 8117450201319434911804) (lf 1056891) (lf 1056891))) (node (node (lf 10403094675) (lf 954848888546885656) (lf 10403094675) (lf 10403094675)) (node (lf 12416639127) (lf 1135030259721961544) (lf 12416639127) (lf 12416639127)) (node (lf 1843361) (lf 846753699786522636) (lf 1843361) (lf 1843361)) (lf 3473695)) (node (node (lf 85835946946058649289785356) (lf 6862972507520915324956) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399599773) (lf 105013292859412) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040960235) (lf 8560181044298291658772) (lf 16040960235) (lf 16040960235)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 1008913531397734458) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 783720901215895596) (lf 31339370061833) (lf 31339370061833)) (node (lf 16107962574) (lf 1044942878508122180) (lf 16107962574) (lf 16107962574)) (node (lf 2023543) (lf 945859281344233520) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997286160605194) (lf 7895990169053459496976) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11745452175) (lf 8855392014166615818286) (lf 11745452175) (lf 11745452175)) (node (lf 138003407855771) (lf 6789203534629336137736) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 8560199086184591867974) (lf 2023663) (lf 2023663))) (node (node (lf 117108525670533) (lf 963864884028997656) (lf 117108525670533) (lf 117108525670533)) (node (lf 466969) (lf 138553095848026) (lf 466969) (lf 466969)) (node (lf 1925315) (lf 8560136003903971360780) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 8117288054694580748428) (lf 10469572636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441222253529727008) (lf 105015306240036) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13429788193594314358828) (lf 108856349163556) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3441009))) (node (node (node (lf 1006706695) (lf 1080981571400237142) (lf 1006706695) (lf 1006706695)) (node (lf 96218878664843) (lf 1008900880974020652) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092909203) (lf 990907373118521426) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259417144) (lf 1062964968028782640) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154255887) (lf 79172890853392) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861204) (lf 8560172030501967134728) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17249050849)) (node (node (lf 14429642887) (lf 12482723864) (lf 14429642887) (lf 14429642887)) (node (lf 11584825526706189451290) (lf 1080981566367072342) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1892455) (lf 801722100888240148) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 1319055) (lf 954848890963263516) (lf 1319055) (lf 1319055)) (node (lf 125358554259650) (lf 882810541734133802) (lf 125358554259650) (lf 125358554259650)) (node (lf 7584210991) (lf 990895278289027108) (lf 7584210991) (lf 7584210991)) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 1134986279256260624) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124898341) (lf 8855392013067104190508) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832804037) (lf 8707493781512778776584) (lf 14832804037) (lf 14832804037)) (node (lf 68726792364093) (lf 8117414170323392626744) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 26939175837705) (lf 8855401004873196158992) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058533) (lf 138550948364346) (lf 4094058533) (lf 4094058533)) (node (lf 1135030266232471708) (lf 828739301008506892) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3440913)) (node (node (lf 10537361547) (lf 1135023662652096536) (lf 10537361547) (lf 10537361547)) (node (lf 499771) (lf 882780300131205128) (lf 499771) (lf 499771)) (node (lf 62129453998121) (lf 8707664924895688933396) (lf 62129453998121) (lf 62129453998121)) (lf 3195219)) (node (node (lf 6509830169) (lf 7822203205952626606120) (lf 6509830169) (lf 6509830169)) (node (lf 1035941177349128326) (lf 891817741525762098) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577380161132323242088) (lf 990885382684278826) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 1597464)))) (node (node (node (node (lf 1204357) (lf 878304193461829676) (lf 1204357) (lf 1204357)) (node (lf 100067236446342) (lf 138549740404776) (lf 100067236446342) (lf 100067236446342)) (node (lf 12322920488879339913230) (lf 1062950674377728056) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 1062947375842476080) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 6420241635954756255760) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 95665565270062) (lf 130304812884109) (lf 130304812884109)) (node (lf 15034138836) (lf 7231889363602151653384) (lf 15034138836) (lf 15034138836)) (node (lf 1007711) (lf 8117459208518689669180) (lf 1007711) (lf 1007711))) (node (node (lf 14161207443) (lf 774711497837576216) (lf 14161207443) (lf 14161207443)) (node (lf 16577388695) (lf 123159127523406) (lf 16577388695) (lf 16577388695)) (node (lf 876647) (lf 990868890009862156) (lf 876647) (lf 876647)) (lf 3195173)) (node (node (lf 103914386186389) (lf 7822203199355556839452) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332482716) (lf 882810540257738772) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040943819) (lf 8560280123490093989908) (lf 16040943819) (lf 16040943819)) (lf 3195235))) (node (node (node (lf 4630618117) (lf 13826023502) (lf 4630618117) (lf 4630618117)) (node (lf 89464347826477860678565896) (lf 100067101294636) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131956429406352) (lf 909835982755938374) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147447) (lf 891820483057057840) (lf 8121147447) (lf 8121147447))) (node (node (lf 95117487743115) (lf 9297942718657935556624) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695688749) (lf 8265123225404600696878) (lf 62125695688749) (lf 62125695688749)) (node (lf 9224371956933029609626) (lf 6936804508817045258248) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 8707809067571555745862) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 116558232961156) (lf 1135001672419213336) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639529) (lf 16107110512) (lf 8120639529) (lf 8120639529)) (node (lf 7315726437) (lf 8707745985290935238668) (lf 7315726437) (lf 7315726437)) (lf 3359035)) (node (node (lf 8117414157133615890572) (lf 85769960620060) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 107758515421220) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 127550328537124) (lf 139104396091621) (lf 139104396091621)) (lf 3539313))) (node (node (node (lf 10134560903) (lf 131954482544752) (lf 10134560903) (lf 10134560903)) (node (lf 129204227498123) (lf 113261241024556) (lf 129204227498123) (lf 129204227498123)) (node (lf 8929206034056095482002) (lf 1044956072647655516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 6936804531906789441586) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 117657408552976) (lf 9731956871) (lf 9731956871)) (node (lf 63225610002451) (lf 12214796342) (lf 63225610002451) (lf 63225610002451)) (node (lf 12839492374438441811996) (lf 8560199052099731406856) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3187075)) (node (node (lf 31337759285257) (lf 13825064984) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 107764958093380) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577798375) (lf 891794094777827348) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 1564827) (lf 9298239962830412316700) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 105015306240048) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 1044942872669356068) (lf 16175194319) (lf 16175194319)) (lf 3539327))) (node (node (node (lf 79791760605869319544422404) (lf 85771570872336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723179) (lf 963864886311043116) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295802005) (lf 6936642379230459625480) (lf 14295802005) (lf 14295802005)) (node (lf 16980599021) (lf 7748515317645549535288) (lf 16980599021) (lf 16980599021))) (node (node (lf 79724190736521) (lf 9298140877041540218896) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094107669) (lf 14362001480) (lf 4094107669) (lf 4094107669)) (node (lf 778319) (lf 990868890009763852) (lf 778319) (lf 778319)) (lf 3326229)) (node (node (lf 14698111123) (lf 92369446043676) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 990866691188293640) (lf 4094124077) (lf 4094124077)) (node (lf 132506789404841) (lf 8560117993903508357140) (lf 132506789404841) (lf 132506789404841)) (lf 3359063)) (node (node (lf 10805813393) (lf 8264961092519480180776) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 990889780932476978) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194349) (lf 8560118005998136262698) (lf 16175194349) (lf 16175194349)) (lf 878296495806578716)))) (node (node (node (node (lf 1597575) (lf 13087653934) (lf 1597575) (lf 1597575)) (node (lf 126456052433030) (lf 9298167911833444024360) (lf 126456052433030) (lf 126456052433030)) (node (lf 16040714439) (lf 891816086688284732) (lf 16040714439) (lf 16040714439)) (node (lf 16980533461) (lf 909828284765110320) (lf 16980533461) (lf 16980533461))) (node (node (lf 11476885643) (lf 7822194185559232315408) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877763674252) (lf 119858445107246) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1835220) (lf 801715503818473480) (lf 1835220) (lf 1835220)) (node (lf 14093889000144529899614) (lf 8707908141265799938108) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1220629) (lf 11274616856) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 131955623329876) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 6936804511016068513804) (lf 1892581) (lf 1892581)) (lf 3424553)) (node (node (lf 103914654638229) (lf 783712105122873372) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135011022429847708) (lf 909808494965243924) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15772246187) (lf 882798990016725028) (lf 15772246187) (lf 15772246187)) (lf 3211625))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 819749698234925100) (lf 128105521160329) (lf 128105521160329)) (node (lf 102157552558725185994768402) (lf 1044943978019749958) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 1044942872669356080) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293082253) (lf 7896044212248988041232) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688721) (lf 1080959576134516782) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555816989) (lf 8707691939896383438856) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056893) (lf 8560280157574954451026) (lf 1056893) (lf 1056893))) (node (node (lf 1677910035) (lf 954858784151683096) (lf 1677910035) (lf 1677910035)) (node (lf 12416630952) (lf 8043744299713359953998) (lf 12416630952) (lf 12416630952)) (node (lf 7315693605) (lf 8707908114877520871436) (lf 7315693605) (lf 7315693605)) (lf 3375425)) (node (node (lf 221199) (lf 117658213859356) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 115455096930340) (lf 1630403) (lf 1630403)) (node (lf 1135039063399416036) (lf 882806686598234148) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 783705503086870544) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981860438154) (lf 123156845821996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 46734814781461) (lf 630578717038575624) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 8707709977384637136946) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 9664659472) (lf 11745222791) (lf 11745222791)) (node (lf 133602945163411) (lf 8855446061760190873654) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053766869) (lf 8707908112678497615880) (lf 139103053766869) (lf 139103053766869)) (lf 3211529)) (node (node (lf 10330428896601853558792) (lf 15033171992) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 102816351084699) (lf 860280996443275272) (lf 102816351084699) (lf 102816351084699)) (node (lf 1958119) (lf 1044916484390125588) (lf 1958119) (lf 1958119)) (lf 3162443)) (node (node (lf 8191210140627507527822) (lf 774711499716657192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 111063492804656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911055) (lf 1062964968028782628) (lf 16040911055) (lf 16040911055)) (lf 878297594512916496))) (node (node (node (lf 756683911430455428) (lf 8855139796094808195088) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926672416805) (lf 1080958476622889004) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 8117233999950018412552) (lf 1761367) (lf 1761367)) (node (lf 17249050861) (lf 8117459206319666413624) (lf 17249050861) (lf 17249050861))) (node (node (lf 9731940489) (lf 1080943083460100112) (lf 9731940489) (lf 9731940489)) (node (lf 1387141674337337364) (lf 983112) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 1827023) (lf 6789167508031340363788) (lf 1827023) (lf 1827023)) (lf 3490073)) (node (node (lf 8043618171440365453450) (lf 6862963500321660567580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499757) (lf 105012755988492) (lf 499757) (lf 499757)) (node (lf 128108541542568) (lf 7453331363877431509012) (lf 128108541542568) (lf 128108541542568)) (lf 3178845)) (node (node (lf 303139) (lf 11274879016) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 860290895269298232) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952557) (lf 8560136020396645777450) (lf 17248952557) (lf 17248952557)) (lf 878304192388087836))))) (node (node (node (node (node (lf 155653) (lf 1008913529384468508) (lf 155653) (lf 155653)) (node (lf 12282355881) (lf 113260972589096) (lf 12282355881) (lf 12282355881)) (node (lf 981897982089117834) (lf 891813887665029176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 8560181056392919564330) (lf 8255332403) (lf 8255332403))) (node (node (lf 92368641532036) (lf 6715371526736136437776) (lf 92368641532036) (lf 92368641532036)) (node (lf 59927477723173) (lf 8043618181331607306286) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134423) (lf 846751500763168776) (lf 14430134423) (lf 14430134423)) (node (lf 16980484285) (lf 8560280143281303289912) (lf 16980484285) (lf 16980484285))) (node (node (lf 5570207763) (lf 819740897712504856) (lf 5570207763) (lf 5570207763)) (node (lf 12416639155) (lf 1080980466318344264) (lf 12416639155) (lf 12416639155)) (node (lf 1843421) (lf 8707628891700623392780) (lf 1843421) (lf 1843421)) (lf 3522845)) (node (node (lf 51129237020685) (lf 8855211860285916020764) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107741) (lf 882810539720867852) (lf 8389107741) (lf 8389107741)) (node (lf 7315742763) (lf 7305793440084505690132) (lf 7315742763) (lf 7315742763)) (lf 3408225))) (node (node (node (lf 1089541) (lf 107214598504502) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 7600842279266732589100) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101190289) (lf 945863686705791044) (lf 15101190289) (lf 15101190289)) (node (lf 16242213076) (lf 882808885621522480) (lf 16242213076) (lf 16242213076))) (node (node (lf 24740957921293) (lf 783705504831881232) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328842871013457934) (lf 8265069182209072152622) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 138003542139083) (lf 990866690986606600) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 8560280149878373056580) (lf 2056439) (lf 2056439))) (node (node (lf 5704491029) (lf 11543085080) (lf 5704491029) (lf 5704491029)) (node (lf 31339772715033) (lf 131955757547606) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 8707691942095406694412) (lf 1990887) (lf 1990887)) (lf 3506479)) (node (node (lf 121508719730837) (lf 102265050841116) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094107697) (lf 1062930883168428052) (lf 4094107697) (lf 4094107697)) (node (lf 13429734148749317144620) (lf 101158828245028) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342701))) (node (node (node (lf 13221666949) (lf 1080977173353726030) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 11543314476) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092925651) (lf 990902975072010314) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259417144) (lf 1044946171204288560) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 774704907479523466) (lf 981863889644355600) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288670225) (lf 1008906378532159542) (lf 3288670225) (lf 3288670225)) (node (lf 53332555767837) (lf 8707709954294892953608) (lf 53332555767837) (lf 53332555767837)) (lf 1056881)) (node (node (lf 12282159251) (lf 12214255640) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 8265123247394833252438) (lf 1531963) (lf 1531963)) (node (lf 1941733) (lf 1062930883167944724) (lf 1941733) (lf 1941733)) (lf 3522881)) (node (node (lf 10551960966120767406094) (lf 138548935098396) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 11953940559313576148996) (lf 105014769352746) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135039063399366828) (lf 891816085010481188) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3391869))) (node (node (node (lf 13745036271623) (lf 1008885487810838544) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538393350187) (lf 8855364991469339918380) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916693) (lf 7231754255613330292744) (lf 14295916693) (lf 14295916693)) (node (lf 16846119099) (lf 7305757431078695960632) (lf 16846119099) (lf 16846119099))) (node (node (lf 26939175854093) (lf 954842293893496848) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094107699) (lf 123157785346106) (lf 4094107699) (lf 4094107699)) (node (lf 139103322218653) (lf 7231790286609372577804) (lf 139103322218653) (lf 139103322218653)) (lf 3326221)) (node (node (lf 6107144219) (lf 1008922871206674456) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 828737104602660872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500738633) (lf 7748434233061047418900) (lf 66527500738633) (lf 66527500738633)) (lf 3490127)) (node (node (lf 6509830173) (lf 774711502937882664) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173319) (lf 860290894866645042) (lf 127007486173319) (lf 127007486173319)) (node (lf 62129856946281) (lf 882798990016774186) (lf 62129856946281) (lf 62129856946281)) (lf 1080971122617221136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878304193193394216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646889) (lf 123156577386536) (lf 15503646889) (lf 15503646889)) (node (lf 1695823) (lf 1044940129259290680) (lf 1695823) (lf 1695823)) (node (lf 1990867) (lf 846774590507466800) (lf 1990867) (lf 1990867))) (node (node (lf 5033517067) (lf 8855193839290336739344) (lf 5033517067) (lf 5033517067)) (node (lf 103915460059277) (lf 954858784151896110) (lf 103915460059277) (lf 103915460059277)) (node (lf 9076798001593970114710) (lf 1062924286098178056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056887) (lf 8560172059089269456956) (lf 1056887) (lf 1056887))) (node (node (lf 12013707411) (lf 1008892084880637976) (lf 12013707411) (lf 12013707411)) (node (lf 16577405111) (lf 131949449314376) (lf 16577405111) (lf 16577405111)) (node (lf 843877) (lf 882782497342357516) (lf 843877) (lf 843877)) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 783712101901647900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 81370236092436) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846266603) (lf 7748542319452104507412) (lf 16846266603) (lf 16846266603)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 1597512) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 9297942734051098345516) (lf 57728186064937) (lf 57728186064937)) (node (lf 15034073232) (lf 1044942872669577284) (lf 15034073232) (lf 15034073232)) (node (lf 8121147507) (lf 990895278289027120) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887652997285959254020) (lf 8264925050528321617936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452267) (lf 954858786567913518) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675210) (lf 7231925392399170682888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 8707773038774536716358) (lf 2023615) (lf 2023615))) (node (node (lf 85771907383428) (lf 1008900880973791256) (lf 85771907383428) (lf 85771907383428)) (node (lf 991289) (lf 131956428636256) (lf 991289) (lf 991289)) (node (lf 1990851) (lf 8707709956493916209164) (lf 1990851) (lf 1990851)) (lf 3408183)) (node (node (lf 8117414157133615939732) (lf 954848888547246108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1441222253529661472) (lf 105015708942372) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 139104396091627) (lf 111055640854564) (lf 139104396091627) (lf 139104396091627)) (lf 3457393))) (node (node (node (lf 1543577607) (lf 1008926176385433690) (lf 1543577607) (lf 1543577607)) (node (lf 129204361732267) (lf 1080958476085690412) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206034056162730178) (lf 1044950575089516626) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693423836756508728) (lf 1044956066809086000) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 5301739535) (lf 1134986279256653840) (lf 5301739535) (lf 5301739535)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 12839366271999406669852) (lf 8707745983091911983112) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17248952545)) (node (node (lf 14429905047) (lf 589848) (lf 14429905047) (lf 14429905047)) (node (lf 11585104750433446281242) (lf 1080987063925211232) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7449944167) (lf 828743699055116308) (lf 7449944167) (lf 7449944167)) (lf 3227973)) (node (node (lf 1564833) (lf 8855401011470265925660) (lf 1564833) (lf 1564833)) (node (lf 116561454579844) (lf 882798991828877354) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449731119) (lf 1044938474622779428) (lf 7449731119) (lf 7449731119)) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 6420169578360718196752) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 954857687056285740) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810645) (lf 666607514057605128) (lf 1810645) (lf 1810645)) (node (lf 14020102025499227553852) (lf 8560136028093227171896) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10035172900632860393480) (lf 963849493148254224) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094058517) (lf 8855446063959214129210) (lf 4094058517) (lf 4094058517)) (node (lf 794719) (lf 846753699786424332) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 12550643867) (lf 1080987063388209176) (lf 12550643867) (lf 12550643867)) (node (lf 4094124077) (lf 891817738707189768) (lf 4094124077) (lf 4094124077)) (node (lf 66527500509225) (lf 6936804515414115024916) (lf 66527500509225) (lf 66527500509225)) (lf 3227987)) (node (node (lf 270353) (lf 8264925063722461151272) (lf 270353) (lf 270353)) (node (lf 1035945575395639430) (lf 891810589130145842) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242032) (lf 1044928579018031146) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 123158389325848)))) (node (node (node (node (lf 1597573) (lf 107213927022636) (lf 1597573) (lf 1597573)) (node (lf 126456052433064) (lf 8855392010868080934952) (lf 126456052433064) (lf 126456052433064)) (node (lf 13893198023) (lf 882810542942093372) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 846777889042399280) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 774698305577123856) (lf 13624254603) (lf 13624254603)) (node (lf 103365704237196) (lf 113261375242286) (lf 103365704237196) (lf 103365704237196)) (node (lf 15034138836) (lf 7305676339897124077576) (lf 15034138836) (lf 15034138836)) (node (lf 974959) (lf 8560181066288524214332) (lf 974959) (lf 974959))) (node (node (lf 12013756563) (lf 783718697226534936) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 131955220676686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 1044912086343614476) (lf 942183) (lf 942183)) (lf 3227941)) (node (node (lf 103914386186381) (lf 7895990175650529263644) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198956) (lf 882786897200971796) (lf 138551150198956) (lf 138551150198956)) (node (lf 16040943787) (lf 93461709930532) (lf 16040943787) (lf 16040943787)) (lf 3228003))) (node (node (node (lf 2483200005) (lf 14228676692) (lf 2483200005) (lf 2483200005)) (node (lf 12416524425) (lf 7822239236948668891180) (lf 12416524425) (lf 12416524425)) (node (lf 16107962512) (lf 945864786217418822) (lf 16107962512) (lf 16107962512)) (node (lf 7986667575) (lf 909834881834975280) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293049483) (lf 100065222246416) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719401) (lf 8855446057362144362542) (lf 3288719401) (lf 3288719401)) (node (lf 9224371956382669815962) (lf 7231952413996934955016) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 8560280150977884684358) (lf 2105473) (lf 2105473))) (node (node (lf 954848892909928580) (lf 95662343831576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639513) (lf 138554572243056) (lf 8120639513) (lf 8120639513)) (node (lf 7047258181) (lf 7748524300655548481548) (lf 7047258181) (lf 7047258181)) (lf 3391803)) (node (node (lf 270359) (lf 1134992876326420508) (lf 270359) (lf 270359)) (node (lf 614467) (lf 108864469516324) (lf 614467) (lf 614467)) (node (lf 132507057823917) (lf 129749620228132) (lf 132507057823917) (lf 132507057823917)) (lf 3252619))) (node (node (node (lf 1122439) (lf 702640708586242064) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 116559775957036) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 1044956066809110620) (lf 1744981) (lf 1744981)) (node (lf 16980599027) (lf 8560118010396182773810) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745239183) (lf 119856431841296) (lf 11745239183) (lf 11745239183)) (node (lf 63225878437907) (lf 138550679928886) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709890978005) (lf 8707773004689676255240) (lf 123709890978005) (lf 123709890978005)) (lf 3219847)) (node (node (lf 84626873552489231146975240) (lf 14227767320) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393267) (lf 666607518017028104) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257863) (lf 909808493555744788) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 1826971) (lf 6420241649148895789096) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 105015708942384) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194287) (lf 1062957271447273508) (lf 16175194287) (lf 16175194287)) (lf 107212047581200))) (node (node (node (lf 79791760605869320014209028) (lf 7600761199080276983824) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403964941) (lf 8855446056262632734764) (lf 59926403964941) (lf 59926403964941)) (node (lf 1745045) (lf 7231790284410349322248) (lf 1745045) (lf 1745045)) (node (lf 16980599005) (lf 8117450199120411656248) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731956877) (lf 8855446040869469945872) (lf 9731956877) (lf 9731956877)) (node (lf 3825508373) (lf 14630469704) (lf 3825508373) (lf 3825508373)) (node (lf 1843423) (lf 1044912086343516172) (lf 1843423) (lf 1843423)) (lf 3375385)) (node (node (lf 12550627467) (lf 9297915703657241051164) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 1044940126038065160) (lf 4094124061) (lf 4094124061)) (node (lf 132506789388457) (lf 8707691946493453205524) (lf 132506789388457) (lf 132506789388457)) (lf 3424599)) (node (node (lf 15100813469) (lf 819747499211669544) (lf 15100813469) (lf 15100813469)) (node (lf 57729259970569) (lf 1044940128856637490) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194345) (lf 8707691958588081111082) (lf 16175194345) (lf 16175194345)) (lf 783712100156727324)))) (node (node (node (node (lf 1204363) (lf 1008913530592428078) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 6715398563727063498796) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 990895278490615868) (lf 13893165199) (lf 13893165199)) (node (lf 16980418773) (lf 945857082320945200) (lf 16980418773) (lf 16980418773))) (node (node (lf 13624369291) (lf 8264916043329066860560) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877763674252) (lf 123156980039726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1794139) (lf 828737101985349640) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 7748524331441874059332) (lf 2105595) (lf 2105595))) (node (node (lf 1946361877) (lf 92367030124568) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 14228062292) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 7231952416195958210572) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 103914654638221) (lf 9297942725255005323292) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150084252) (lf 945837291984273428) (lf 138551150084252) (lf 138551150084252)) (node (lf 9224444023324234301610) (lf 891806189405683748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228009))) (node (node (node (lf 10000343173) (lf 16107724912) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237576) (lf 9297978762848117375020) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438002440724053245970) (lf 1044943972181205062) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1062957271447273520) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 8264979093723850162192) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288703017) (lf 1135002771931463726) (lf 3288703017) (lf 3288703017)) (node (lf 68725718605909) (lf 7231970428395444469768) (lf 68725718605909) (lf 68725718605909)) (lf 8658034801)) (node (node (lf 1677910023) (lf 1008901980485435416) (lf 1677910023) (lf 1677910023)) (node (lf 1515702) (lf 8265105228598277226574) (lf 1515702) (lf 1515702)) (node (lf 6778560549) (lf 765693303332306964) (lf 6778560549) (lf 6778560549)) (lf 3408193)) (node (node (lf 778267) (lf 119857237147676) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 120952655151140) (lf 1663171) (lf 1663171)) (node (lf 9298240007368016167084) (lf 891813885987192868) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506553))) (node (node (node (lf 1237127) (lf 837748699420622864) (lf 1237127) (lf 1237127)) (node (lf 1053944578930204810) (lf 131952938975276) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 51132995510293) (lf 6272523563778688778248) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 7305793456577180106802) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 138548129792016) (lf 13892968591) (lf 13892968591)) (node (lf 102266796662930) (lf 9298239977124063477814) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733455517) (lf 666609713080860684) (lf 121510733455517) (lf 121510733455517)) (lf 3293449)) (node (node (lf 10330428900450345598984) (lf 16107044888) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 105012487651336) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 1062930883168043028) (lf 16577781959) (lf 16577781959)) (lf 3244363)) (node (node (lf 1318945) (lf 94569274638376) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 115455096930352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911023) (lf 1062970465587003428) (lf 16040911023) (lf 16040911023)) (lf 878304191582781456))) (node (node (node (lf 79174032212100) (lf 702640714760290320) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350157) (lf 1135001672419835948) (lf 33538393350157) (lf 33538393350157)) (node (lf 12618104422856248672278) (lf 8559955857719852957704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050845) (lf 8560181064089500958776) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805715085) (lf 9298239956233342550032) (lf 10805715085) (lf 10805715085)) (node (lf 1396146674501828630) (lf 16912449608) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1843297) (lf 6936741460621285212172) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 1286173) (lf 774704902646890524) (lf 1286173) (lf 1286173)) (node (lf 499741) (lf 105012756086796) (lf 499741) (lf 499741)) (node (lf 131957033582760) (lf 7748479269057321205780) (lf 131957033582760) (lf 131957033582760)) (lf 3244381)) (node (node (lf 352291) (lf 1008898681950765096) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 846777891391242296) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952553) (lf 8707709972986590625834) (lf 17248952553) (lf 17248952553)) (lf 107212853280796))))) (node (node (node (node (node (lf 90119) (lf 1080971123422527516) (lf 90119) (lf 90119)) (node (lf 11745435783) (lf 116559507521576) (lf 11745435783) (lf 11745435783)) (node (lf 1053955576127045770) (lf 909828286174543928) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 8707755008982864412714) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812045835) (lf 756683907067609104) (lf 1812045835) (lf 1812045835)) (node (lf 59926403915789) (lf 8855274920576303972398) (lf 59926403915789) (lf 59926403915789)) (node (lf 16577650887) (lf 882780298319003656) (lf 16577650887) (lf 16577650887)) (node (lf 16980353213) (lf 8707908139066776682552) (lf 16980353213) (lf 16980353213))) (node (node (lf 5570453523) (lf 85766739034136) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 1080987063388209224) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821469) (lf 801717702841729036) (lf 17248821469) (lf 17248821469)) (lf 3359007)) (node (node (lf 51131384569877) (lf 774704905868115996) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 891817738975625228) (lf 8389107741) (lf 8389107741)) (node (lf 8255266859) (lf 8560172037099036901396) (lf 8255266859) (lf 8255266859)) (lf 3440993))) (node (node (node (lf 872488965) (lf 107214866546746) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 8264925065921484406828) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174932113) (lf 945863680263340100) (lf 16174932113) (lf 16174932113)) (node (lf 138554707312852) (lf 891816085010481200) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 9887580933094851559428) (lf 95667175669776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1360147563827027982) (lf 927837188803641390) (lf 1360147563827027982) (lf 1360147563827027982)) (node (lf 138003407855819) (lf 1044909887320358920) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 8707908145663846449220) (lf 2056431) (lf 2056431))) (node (node (lf 83418980732527781374738436) (lf 927836086473162776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136281) (lf 123159932829786) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 7231970430594467725324) (lf 1892547) (lf 1892547)) (lf 3391797)) (node (node (lf 121508719730829) (lf 8855274910680699322396) (lf 121508719730829) (lf 121508719730829)) (node (lf 1441184869865881632) (lf 105014769303588) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 13429788193594314407980) (lf 103358119936036) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3285391))) (node (node (node (lf 882786900221427845) (lf 981902379597906006) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 90068884532267569981440010) (lf 954857684640268332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605361361107) (lf 1044946171204460618) (lf 133605361361107) (lf 133605361361107)) (node (lf 1693423836756623416) (lf 990907372917112880) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 774704907278172292) (lf 1008885487811231760) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583703081) (lf 1080963973643829302) (lf 7583703081) (lf 7583703081)) (node (lf 68725987057693) (lf 7748515291257270468616) (lf 68725987057693) (lf 68725987057693)) (lf 1056865)) (node (node (lf 14429642899) (lf 1080963973643681816) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 8855419057754612645974) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676933) (lf 765693303735009300) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 1319067) (lf 7822347314543632957468) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 860285396771553322) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 909830483788398628) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 1080943082922508304) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131661) (lf 927836089292013612) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 7305541231908302716936) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298289549712696230074) (lf 7453331383668640809016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175854089) (lf 8043744265628499492880) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825623077) (lf 131953878499386) (lf 3825623077) (lf 3825623077)) (node (lf 139103053717661) (lf 765688905285795852) (lf 139103053717661) (lf 139103053717661)) (lf 3375377)) (node (node (lf 6107389979) (lf 1080980466318344216) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 846751503112175624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642313) (lf 8117369114535909539860) (lf 66528037642313) (lf 66528037642313)) (lf 3539279)) (node (node (lf 2214797329) (lf 783718698971414568) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442498) (lf 882810542271004722) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129722695729) (lf 891806189405732906) (lf 62129722695729) (lf 62129722695729)) (lf 107212852920344)))) (node (node (node (node (lf 1106053) (lf 1080971124227833896) (lf 1106053) (lf 1106053)) (node (lf 12282355847) (lf 131952670539816) (lf 12282355847) (lf 12282355847)) (node (lf 43435743043599) (lf 1044936275599810616) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990835) (lf 882803388063301680) (lf 1990835) (lf 1990835))) (node (node (lf 9597722763) (lf 756683910288834576) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 1008901980485648430) (lf 130304812884139) (lf 130304812884139)) (node (lf 15101255893) (lf 765686706665242632) (lf 15101255893) (lf 15101255893)) (node (lf 1056863) (lf 8707746011679214305340) (lf 1056863) (lf 1056863))) (node (node (lf 14161191059) (lf 1080949679992307736) (lf 14161191059) (lf 14161191059)) (node (lf 12282388631) (lf 116562057658446) (lf 12282388631) (lf 12282388631)) (node (lf 876645) (lf 891789696731316236) (lf 876645) (lf 876645)) (lf 3522847)) (node (node (lf 85837127663781805736230924) (lf 95667980976156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 81370236190740) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726091) (lf 8560199058696801173524) (lf 15906726091) (lf 15906726091)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 123158389325896) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 6863008545114027376684) (lf 57727649128457) (lf 57727649128457)) (node (lf 16107815056) (lf 1062957277017636932) (lf 16107815056) (lf 16107815056)) (node (lf 8121147495) (lf 1044938474622779440) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887652997286160605188) (lf 8855220860888101011472) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664260750) (lf 8265105211006091182126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 7305712368694143107080) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 8117513257211776352326) (lf 1958111) (lf 1958111))) (node (node (lf 954848892909928580) (lf 1080958476085461016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639513) (lf 15033368672) (lf 8120639513) (lf 8120639513)) (node (lf 1089999768121016514) (lf 7305793435686459179020) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3424567)) (node (node (lf 8117414157133615939724) (lf 1008892084880998428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1441222253261226016) (lf 105015977410596) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 132507057873069) (lf 115454224236580) (lf 132507057873069) (lf 132507057873069)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 1080987068958376032) (lf 4764803079) (lf 4764803079)) (node (lf 102815948431499) (lf 94566053642284) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929188018558074372242) (lf 1044950569250971730) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615707) (lf 1062970465587003440) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 113259361976336) (lf 5301985295) (lf 5301985295)) (node (lf 7717969971) (lf 123157516910646) (lf 7717969971) (lf 7717969971)) (node (lf 12839492374438441861148) (lf 7748524298456525225992) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304157569248)) (node (node (lf 963870385950048390) (lf 116553870278680) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446215706) (lf 9298240000213807661152) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7047274567) (lf 846758097833033748) (lf 7047274567) (lf 7047274567)) (lf 3260741)) (node (node (lf 1269911) (lf 8855446047466539712540) (lf 1269911) (lf 1269911)) (node (lf 125357547602052) (lf 990885382885965866) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194347) (lf 1062952873400696868) (lf 16175194347) (lf 16175194347)) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 6862891436130552741904) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964965) (lf 8265105209906579554348) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832803989) (lf 666607514862911496) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227422780) (lf 8707709980683172020280) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10035244966473436872716) (lf 9298122862643030704144) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 3422855189) (lf 13825065032) (lf 3422855189) (lf 3422855189)) (node (lf 778331) (lf 882782497342259212) (lf 778331) (lf 778331)) (lf 3490065)) (node (node (lf 14698127515) (lf 131949449314328) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 909832137216704520) (lf 4094124061) (lf 4094124061)) (node (lf 108807456308923179341512744) (lf 7231952420594004721684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277139)) (node (node (lf 6509830161) (lf 8855220874082240544808) (lf 6509830161) (lf 6509830161)) (node (lf 57729259987013) (lf 945860937054306354) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577380161132323209264) (lf 1062942977795948586) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 13087211544)))) (node (node (node (node (lf 1138823) (lf 13087637548) (lf 1138823) (lf 1138823)) (node (lf 126455515512966) (lf 8855446054063609479208) (lf 126455515512966) (lf 126455515512966)) (node (lf 16040714443) (lf 882808887433527356) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 882806686598234160) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 94567664025616) (lf 11476787339) (lf 11476787339)) (node (lf 129754989961386) (lf 116559910174766) (lf 129754989961386) (lf 129754989961386)) (node (lf 1753300) (lf 8560054936911655288840) (lf 1753300) (lf 1753300)) (node (lf 974943) (lf 8707755018878469062716) (lf 974943) (lf 974943))) (node (node (lf 14161240211) (lf 819747494782369816) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 119860995244116) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 1062926485121531916) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 121506572230797) (lf 8264925057125391384604) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150198940) (lf 891817739512496148) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 828755793682972708) (lf 16846250187) (lf 16846250187)) (lf 3309923))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (node (lf 15637881001) (lf 8264961094718503436332) (lf 15637881001) (lf 15637881001)) (node (lf 50033618231379) (lf 945864779774967878) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 945863679390810160) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720901) (lf 8855256889685120040976) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719377) (lf 1008901982096457774) (lf 3288719377) (lf 3288719377)) (node (lf 1810525) (lf 7305739390291907379208) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 8707908146763358076998) (lf 8658067577) (lf 8658067577))) (node (node (lf 116558702747780) (lf 11677319192) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279021593) (lf 16912449656) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 8560181039900245147660) (lf 7047258149) (lf 7047258149)) (lf 3440955)) (node (node (lf 778273) (lf 113260167282716) (lf 778273) (lf 778273)) (node (lf 680003) (lf 108858027065380) (lf 680003) (lf 680003)) (node (lf 139104396091565) (lf 1062947375842476068) (lf 139104396091565) (lf 139104396091565)) (lf 3375481))) (node (node (node (lf 13355786375) (lf 756683904919994384) (lf 13355786375) (lf 13355786375)) (node (lf 837765199746654346) (lf 117659287601196) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132995625029) (lf 1062970465587028060) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599019) (lf 8707691962986127622194) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892722831) (lf 123154966773776) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 8855392018564662329398) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103322218715) (lf 8117513223126915891208) (lf 139103322218715) (lf 139103322218715)) (lf 3285391)) (node (node (lf 10330320810210796666888) (lf 14362001432) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399583387) (lf 105012487553032) (lf 103916399583387) (lf 103916399583387)) (node (lf 1908967) (lf 945837291111579668) (lf 1908967) (lf 1908967)) (lf 3211591)) (node (node (lf 1237135) (lf 6715389554328785485864) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 107758515421232) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943823) (lf 1044943972181000228) (lf 16040943823) (lf 16040943823)) (lf 878287698908119056))) (node (node (node (lf 92918464454791) (lf 7822122127965194256400) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538393350181) (lf 1008900882584829996) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832803989) (lf 7305577260705321746440) (lf 14832803989) (lf 14832803989)) (node (lf 16980598973) (lf 8560172056890246201400) (lf 16980598973) (lf 16980598973))) (node (node (lf 9731956873) (lf 1008885489422041104) (lf 9731956873) (lf 9731956873)) (node (lf 4093943829) (lf 15033172040) (lf 4093943829) (lf 4093943829)) (node (lf 1827035) (lf 1062926485121433612) (lf 1827035) (lf 1827035)) (lf 3408153)) (node (node (lf 14698111115) (lf 6420241642551826022428) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 1044909887320743944) (lf 8389107771) (lf 8389107771)) (node (lf 131957033582820) (lf 7231970434992514236436) (lf 131957033582820) (lf 131957033582820)) (lf 3490135)) (node (node (lf 15100813457) (lf 837761894499958824) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1044932977064927282) (lf 1663051) (lf 1663051)) (node (lf 141303419347177) (lf 7231970447087142141994) (lf 141303419347177) (lf 141303419347177)) (lf 783712101566103580)))) (node (node (node (node (lf 1597579) (lf 1080971124630487086) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 6862972516317008347180) (lf 31339370061861) (lf 31339370061861)) (node (lf 16040714383) (lf 891820491177246788) (lf 16040714383) (lf 16040714383)) (node (lf 138554707312852) (lf 990893079265738800) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 13624500363) (lf 8855211853688846254096) (lf 13624500363) (lf 13624500363)) (node (lf 129754989961356) (lf 131953073193006) (lf 129754989961356) (lf 129754989961356)) (node (lf 51133398278219) (lf 846751500763267080) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 8707755023276515573828) (lf 2105591) (lf 2105591))) (node (node (lf 46731190542357) (lf 783720896249823256) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655849) (lf 138552693194836) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 7305739392490930634764) (lf 1990885) (lf 1990885)) (lf 3309867)) (node (node (lf 121506840682637) (lf 100066027552796) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 990873288258060308) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 1044928579017981988) (lf 1941613) (lf 1941613)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 1597560) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 102266124582956) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 1062958376529264710) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 990900775847247920) (lf 16577650871) (lf 16577650871))) (node (node (lf 6346382602072256233604) (lf 9664266256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 102266795671606) (lf 3288702993) (lf 3288702993)) (node (lf 51133398294557) (lf 7305757404690416893960) (lf 51133398294557) (lf 51133398294557)) (lf 8658034785)) (node (node (lf 3691192343) (lf 1080959575597105176) (lf 3691192343) (lf 3691192343)) (node (lf 12416630952) (lf 8265123242996786741326) (lf 12416630952) (lf 12416630952)) (node (lf 15906709733) (lf 81367081975828) (lf 15906709733) (lf 15906709733)) (lf 3440961)) (node (node (lf 188431) (lf 123155772080156) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 127556167467044) (lf 1728707) (lf 1728707)) (node (lf 1080994218402152620) (lf 1044936275599491108) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539321))) (node (node (node (lf 13355901063) (lf 9663873040) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 11543707692) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14832804051) (lf 630578717843881992) (lf 14832804051) (lf 14832804051)) (node (lf 16846315707) (lf 8560172053591711318066) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 7896161305839299887120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053390700723) (lf 12482838586) (lf 133053390700723) (lf 133053390700723)) (node (lf 139103053766813) (lf 666609713886167052) (lf 139103053766813) (lf 139103053766813)) (lf 3326217)) (node (node (lf 10330428900450345582600) (lf 983064) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7010609527555859234970) (lf 860285394489851912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023655) (lf 7231925398996240449556) (lf 2023655) (lf 2023655)) (lf 3260747)) (node (node (lf 2214830105) (lf 7822194198753371848744) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 120952655151152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040714415) (lf 1062977062656868388) (lf 16040714415) (lf 16040714415)) (lf 13087408144))) (node (node (node (lf 756683911430455428) (lf 9297861653864642740240) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477755949) (lf 100067235512366) (lf 59927477755949) (lf 59927477755949)) (node (lf 12618104422856248573974) (lf 765686706262540296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249050813) (lf 8707755016679445807160) (lf 17249050813) (lf 17249050813))) (node (node (lf 10805715081) (lf 1134986279257047056) (lf 10805715081) (lf 10805715081)) (node (lf 1396180759429439538) (lf 954876376337989704) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 1585337444088922204) (lf 7231889365801174908940) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3391773)) (node (node (lf 51129237069845) (lf 94568469331996) (lf 51129237069845) (lf 51129237069845)) (node (lf 1024061) (lf 76972189679628) (lf 1024061) (lf 1024061)) (node (lf 131957033566376) (lf 8117414150532183326740) (lf 131957033566376) (lf 131957033566376)) (lf 3277149)) (node (node (lf 417827) (lf 1080956277062434856) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 882810542673657912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731837160) (lf 7305793452179133595690) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 878296496611885096) (lf 155655) (lf 155655)) (node (lf 15503581353) (lf 117659019165736) (lf 15503581353) (lf 15503581353)) (node (lf 1053962173196812426) (lf 945857083193573432) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023667) (lf 8707908131370195288106) (lf 2023667) (lf 2023667))) (node (node (lf 2885787659) (lf 92368640737296) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 11677532206) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430036119) (lf 891787497707962376) (lf 14430036119) (lf 14430036119)) (node (lf 9445872513899808129212) (lf 7305793462074738245692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10134659219) (lf 10469212184) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 123153356161096) (lf 135802102669491) (lf 135802102669491)) (node (lf 2105569) (lf 828739301008605196) (lf 2105569) (lf 2105569)) (lf 3440927)) (node (node (lf 51131384569869) (lf 9297933718055750565916) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 1044940126306500620) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181262891) (lf 7748524305053594992660) (lf 7181262891) (lf 7181262891)) (lf 3473761))) (node (node (node (lf 1409359877) (lf 13087752250) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 8855220876281263800364) (lf 57727112224777) (lf 57727112224777)) (node (lf 16175079569) (lf 990899676537126980) (lf 16175079569) (lf 16175079569)) (node (lf 16913301716) (lf 909830483788398640) (lf 16913301716) (lf 16913301716))) (node (node (lf 9887652990688889487364) (lf 7600842263873569800208) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1360147563759878158) (lf 8265096203806836424750) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 120410684874907) (lf 1062924286098276360) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 7748542346939895201862) (lf 2056383) (lf 2056383))) (node (node (lf 117108525670547) (lf 954857684640038936) (lf 117108525670547) (lf 117108525670547)) (node (lf 466985) (lf 131956025983066) (lf 466985) (lf 466985)) (node (lf 1990891) (lf 7305757406889440149516) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 6936696433977169445004) (lf 9297996768450533867548) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441222253529727024) (lf 12818186276) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 13429788191944845590572) (lf 107756703318052) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375473))) (node (node (node (lf 1105927) (lf 1008923977362178134) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 963864884029227052) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410819158163) (lf 1062960569982378058) (lf 120410819158163) (lf 120410819158163)) (node (lf 1693419988264484920) (lf 1044950569250865200) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 774704907479523460) (lf 1080943082922901520) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583703057) (lf 116560447045686) (lf 7583703057) (lf 7583703057)) (node (lf 68725718556701) (lf 8117450172732132589576) (lf 68725718556701) (lf 68725718556701)) (lf 17249050865)) (node (node (lf 12282159239) (lf 100063611633688) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232299) (lf 8855446079352376918102) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876165) (lf 8707628896098669903892) (lf 1876165) (lf 1876165)) (lf 3178821)) (node (node (lf 1319063) (lf 8855392004271011168284) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 860288695306485802) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 945859281344233508) (lf 7584211023) (lf 7584211023)) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 79172890460176) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416811) (lf 8265096202707324796972) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916693) (lf 8559919828922833928200) (lf 14295916693) (lf 14295916693)) (node (lf 2072701) (lf 7748479288848530505784) (lf 2072701) (lf 2072701))) (node (node (lf 18143082815497) (lf 8265105194513416765456) (lf 18143082815497) (lf 18143082815497)) (node (lf 3825623061) (lf 12483231802) (lf 3825623061) (lf 3825623061)) (node (lf 1135030266232520860) (lf 76969035464716) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3408145)) (node (node (lf 10537361555) (lf 116556286296088) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 882810539452432392) (lf 1548349) (lf 1548349)) (node (lf 66528037642281) (lf 8560090972305744085012) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 270361) (lf 95668786282536) (lf 270361) (lf 270361)) (node (lf 963883583311200390) (lf 882803389875388466) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 70926084186161) (lf 945849385739485226) (lf 70926084186161) (lf 70926084186161)) (lf 107214597963800)))) (node (node (node (node (lf 1138821) (lf 878297596391964716) (lf 1138821) (lf 1138821)) (node (lf 15503646895) (lf 11275272232) (lf 15503646895) (lf 15503646895)) (node (lf 12322920488879339945998) (lf 1062954527768805432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 1044932977064558640) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403029131) (lf 9297915697060171284496) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 1080959575597318190) (lf 130303739125901) (lf 130303739125901)) (node (lf 15034138836) (lf 6936741458422261956616) (lf 15034138836) (lf 15034138836)) (node (lf 1007735) (lf 7748524327043827548220) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 85769960259608) (lf 12013723795) (lf 12013723795)) (node (lf 16577388723) (lf 119860592590926) (lf 16577388723) (lf 16577388723)) (node (lf 942181) (lf 945832893065068556) (lf 942181) (lf 942181)) (lf 3178789)) (node (node (lf 86322065875085) (lf 7600842270470639566876) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905906333) (lf 801722103908155412) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906726059) (lf 8560235087493820203028) (lf 15906726059) (lf 15906726059)) (lf 3162467))) (node (node (node (lf 2483134469) (lf 131954482479176) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 819749695013699628) (lf 57728185999369) (lf 57728185999369)) (node (lf 131956429406352) (lf 909835989198389318) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147479) (lf 1062952873400696880) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720907) (lf 783705508053106704) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719405) (lf 963865985822670894) (lf 3288719405) (lf 3288719405)) (node (lf 9224371956933029675162) (lf 8560090965708674318344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 8560235114981610897478) (lf 1958079) (lf 1958079))) (node (node (lf 116558702747794) (lf 94566053412888) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825541145) (lf 138553498501216) (lf 3825541145) (lf 3825541145)) (node (lf 1876069) (lf 8560172032700990390284) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 8117414155484147122316) (lf 1080949679992668188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 107764957872164) (lf 565315) (lf 565315)) (node (lf 139104127639725) (lf 120952453464100) (lf 139104127639725) (lf 139104127639725)) (lf 3506545))) (node (node (node (lf 9597689991) (lf 123158389522528) (lf 9597689991) (lf 9597689991)) (node (lf 129205167038635) (lf 1135001672419442732) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206032956583854226) (lf 1062964968028889170) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615675) (lf 1062977062656868400) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 116557896908816) (lf 9731956875) (lf 9731956875)) (node (lf 7718002739) (lf 131953610063926) (lf 7718002739) (lf 7718002739)) (node (lf 12839492372788973043740) (lf 8707754990291166740488) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3162371)) (node (node (lf 13745439023113) (lf 138546787188760) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648939) (lf 12818571300) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040927463) (lf 882786895388868628) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 1269903) (lf 1080949680529866780) (lf 1269903) (lf 1269903)) (node (lf 1026937276495052932) (lf 1044940128319766570) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194343) (lf 891820483057057828) (lf 16175194343) (lf 16175194343)) (lf 3506559))) (node (node (node (lf 79791760605864921497911300) (lf 702640711539064848) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124898317) (lf 8855401020266358947884) (lf 33538124898317) (lf 33538124898317)) (node (lf 1745093) (lf 6789068426640514777096) (lf 1745093) (lf 1745093)) (node (lf 114852675792889672121417788) (lf 7305793459875714990136) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035244966473436872712) (lf 8265123208911926280208) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4094107685) (lf 14227767368) (lf 4094107685) (lf 4094107685)) (node (lf 778327) (lf 891789696731217932) (lf 778327) (lf 778327)) (lf 3522833)) (node (node (lf 12550627475) (lf 1135039055815114776) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 945830694914506760) (lf 8389107771) (lf 8389107771)) (node (lf 108807751456828358694338600) (lf 8117396136133673811988) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342675)) (node (node (lf 794657) (lf 783718702192640040) (lf 794657) (lf 794657)) (node (lf 40136939708425) (lf 990896933328093234) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192107241) (lf 6936804527508742930474) (lf 132507192107241) (lf 132507192107241)) (lf 878294296783290396)))) (node (node (node (node (lf 1204359) (lf 1080971124496269356) (lf 1204359) (lf 1204359)) (node (lf 126456052383878) (lf 1008898683561574440) (lf 126456052383878) (lf 126456052383878)) (node (lf 13893197967) (lf 891817742196850748) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 891813885987192880) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 7600833256674315042832) (lf 13624270987) (lf 13624270987)) (node (lf 129753983303820) (lf 117659421818926) (lf 129753983303820) (lf 129753983303820)) (node (lf 1835222) (lf 8707628889501600137224) (lf 1835222) (lf 1835222)) (node (lf 909407) (lf 8560280145480326545468) (lf 909407) (lf 909407))) (node (node (lf 14161436819) (lf 92363808899096) (lf 14161436819) (lf 14161436819)) (node (lf 466999) (lf 123159530176596) (lf 466999) (lf 466999)) (node (lf 106994141370981130044981282) (lf 6936777489418304241676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 88521223348365) (lf 8855220867485170778140) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135011022429847708) (lf 891794096455729172) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846250155) (lf 846770192460890148) (lf 16846250155) (lf 16846250155)) (lf 3342691))) (node (node (node (lf 4630814725) (lf 14631329882) (lf 4630814725) (lf 4630814725)) (node (lf 15637749897) (lf 8855256905078282829868) (lf 15637749897) (lf 15637749897)) (node (lf 102158438020456222141603906) (lf 990900776048754758) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 990899676335603760) (lf 16577880247) (lf 16577880247))) (node (node (lf 95117487743109) (lf 102264245534736) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703087) (lf 9298167915131978907694) (lf 7583703087) (lf 7583703087)) (node (lf 68725987057755) (lf 8560117987306438590472) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 8707908148962381332554) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237015) (lf 927837185984806936) (lf 1237015) (lf 1237015)) (node (lf 12416630952) (lf 8043735292514105196622) (lf 12416630952) (lf 12416630952)) (node (lf 7315693637) (lf 8707754992490189996044) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 221207) (lf 116558702215196) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 111063492804644) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 846777889042399268) (lf 139104127590573) (lf 139104127590573)) (lf 3424633))) (node (node (node (lf 1171591) (lf 774698303697911824) (lf 1171591) (lf 1171591)) (node (lf 1053944579064430763) (lf 119858310889516) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51132995624981) (lf 1062977068226936936) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 8117414167024857743410) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 131951059927056) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 954863184614424630) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709890977949) (lf 8560280116893024223240) (lf 123709890977949) (lf 123709890977949)) (lf 3293443)) (node (node (lf 10330428900450345598996) (lf 14630469656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393259) (lf 74773166325768) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911047) (lf 990873288056373268) (lf 16040911047) (lf 16040911047)) (lf 3342663)) (node (node (lf 1564815) (lf 6862963506918730334248) (lf 1564815) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 108864469516336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943791) (lf 1062958370958917668) (lf 16040943791) (lf 16040943791)) (lf 878296495001272336))) (node (node (node (lf 92918464454789) (lf 8264843985735028801552) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055082509) (lf 9298167914032467279916) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295802005) (lf 7748299118475156291592) (lf 14295802005) (lf 14295802005)) (node (lf 139105067180221) (lf 8707746009480191049784) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88520417976457) (lf 9298167898639304491024) (lf 88520417976457) (lf 88520417976457)) (node (lf 1387141674337452052) (lf 16107044936) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1827031) (lf 765688905688498188) (lf 1827031) (lf 1827031)) (lf 3424537)) (node (node (lf 14698373275) (lf 6715389547731715719196) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 1062954524547579912) (lf 68723570860061) (lf 68723570860061)) (node (lf 1080992019110461608) (lf 7305757411287486660628) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539287)) (node (node (lf 123156108116112) (lf 8264979106917989695528) (lf 123156108116112) (lf 123156108116112)) (node (lf 12175328519692063694914) (lf 1062954527366152242) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177961) (lf 7305757423382114566186) (lf 16175177961) (lf 16175177961)) (lf 878297595318222876)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 783720897994670124) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 891820484734795844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16913416420) (lf 1044936275599491120) (lf 16913416420) (lf 16913416420))) (node (node (lf 7453250302387237781643) (lf 774698308798349328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 11677925422) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 882780298319101960) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 8560199085085080240196) (lf 2105583) (lf 2105583))) (node (node (lf 1677893637) (lf 819749693805658136) (lf 1677893637) (lf 1677893637)) (node (lf 3825655833) (lf 119861129461846) (lf 3825655833) (lf 3825655833)) (node (lf 1876163) (lf 8117396131735627300876) (lf 1876163) (lf 1876163)) (lf 3391789)) (node (node (lf 103914386137229) (lf 8855256896282189807644) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 1044940126843371540) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 1062942977795899428) (lf 68727060930605) (lf 68727060930605)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 16913031292) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 7822257251347178405932) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222074355730) (lf 1062958370959122502) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1112522164304265398) (lf 1044943972181000240) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 702640716170477700) (lf 954842291477479440) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703085) (lf 12214403126) (lf 7583703085) (lf 7583703085)) (node (lf 68725718605853) (lf 8117414143935113560072) (lf 68725718605853) (lf 68725718605853)) (lf 1056889)) (node (node (lf 5838675991) (lf 95665565057048) (lf 5838675991) (lf 5838675991)) (node (lf 12416630952) (lf 8855446078252865290324) (lf 12416630952) (lf 12416630952)) (node (lf 1908965) (lf 846758097832935444) (lf 1908965) (lf 1908965)) (lf 3473729)) (node (node (lf 778263) (lf 131951865233436) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 127550328922148) (lf 1613893) (lf 1613893)) (node (lf 1135039063399415980) (lf 1062950674377408548) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3187075))) (node (node (node (lf 1630343) (lf 954842291477086224) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 6789032397843495747592) (lf 14295916741) (lf 14295916741)) (node (lf 16846250203) (lf 8560181060790966075442) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 8265096187314162008080) (lf 1187857) (lf 1187857)) (node (lf 133053122240658) (lf 1135009369000837178) (lf 133053122240658) (lf 133053122240658)) (node (lf 139103322218709) (lf 6789068428839538032652) (lf 139103322218709) (lf 139103322218709)) (lf 3244301)) (node (node (lf 1269787) (lf 16912449560) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 801715506838388744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892551) (lf 7305712375291212873748) (lf 1892551) (lf 1892551)) (lf 3359055)) (node (node (lf 2214830097) (lf 8264916056523206393896) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 127556167467056) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 828755793683021866) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 954870333050617872))) (node (node (node (lf 92368171745412) (lf 6346436645261274316816) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926672416781) (lf 8264961095818015064110) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134471) (lf 74770012209160) (lf 14430134471) (lf 14430134471)) (node (lf 141304224653501) (lf 8560199078488010473528) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 720655664502898824) (lf 774704900767711256) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11437512781245968695318) (lf 963886874261880904) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12987084341976450695200) (lf 7305676342096147333132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440925)) (node (node (lf 51129505521685) (lf 7822194192156302082076) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094009373) (lf 860288693293219852) (lf 4094009373) (lf 4094009373)) (node (lf 1925227) (lf 8560136008302017871892) (lf 1925227) (lf 1925227)) (lf 3342685)) (node (node (lf 3020234789) (lf 92367030386728) (lf 3020234789) (lf 3020234789)) (node (lf 129207314800843) (lf 882806688410271800) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 8560172049193664806954) (lf 1990771) (lf 1990771)) (lf 954870333855924252))))))
set_option maxRecDepth 524288 in
private def p27595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b823d2c7ad0f551c9e3dc87268ee71ee43b947978f8a1f0a399c7c50e651c963e287248e3f1f1438f46d78f961b5a3b8c7cb0ee11d7e3e5875e8e631f2c39847298f961ca23bec7a50ef91dee3d9877a8eb71ecc3ad46df8f661b7a3c7c7bf0f1d1b3e3df86ce8ecf1efc3b346998fa21a623cac7cf0d311e4e3e686988a2f1e4c28b47918f22145a3c7c78f0a2d1c363cb85168e171e5428b41c38e16070a384c70903851c1e38681c28e0b1c1c0e146d78e0a070a005c6d700151b3e367800a88f713bc23d447d89de11f2208c4f108210fe61d983f887f70ecc1fd43f787660fda21ec3b5087913fe27584fe89fb13ac27e4fa983de3ea27d1c39d1f4504d627a81349f170e747c54f95877a3e527abc55f1ead3d0e3628f429ea70eec7a94f5587763d527a3c3bb1e8d3c9602a8f249e970eec7a54fc180823bc277ac5411de93bb626e8eec883f13e420f44ab89ea12aa1e5c3b707950f261db83c888130eec20444038776100a200c3bb08010d961ce836486bf0e741af435d873a0d7276ec0951db911461de845087d70ee41f5448b89ee122a189c39f06250fa61dc83e887cb0ee41f243e787720f9a202c3bb0809101e1dd8406889f0ef422744b389ea12ca257c4f5095d12b627a84ac896313d42584ed587763b52225c3bd08953c661cf8f18879b01041e643cf80860f3a7dfc53f0c3d3ef63c286f78f721bda156c211042e15641564fbb821a04ca7dcc03507893ede23986209f6b148c30f47198f721c623bac78b0ee91cb63dc872c9f67015c0ec4fb18ba617f27d7c06719353eb62d585b10a593eae06c80d700410f161d783c49f5313ac36284fe9f4f355c71581811a213e9606781d88e071d1438149f383de27ca7d1c65906bd140627585009f4315542bc4f9f8b9e17342964f9d8f0a1ede3dc87b69f370cc448ac333064224527ccc0b9035d251e2aa85769237251c48d4f9782d202cc0d349f389d61b1427f8f4507550d861ce836080f3014c03c4947865e0c7c4f9491b928e0c7448d4f95821a113a7c9cf8f1f23014c10b444b89ea13dc2254f8f8aba15643584f8d84fa0a1c673444d877a04342264f8b8cb20d827c4c9c106da2b9a79dc6c71e753e1e1de844c9f0b1e7436dc7810db53e0e01d807e9f030ee42a983e89eff15541094f7d81920a921b1c39d06c53dee1ce865906c53de60b581ac9eef166404e825a9eeb1ad43364f739ee6340c67d82671a55340e75f82631a053dce67b8d0904e234527b8c5330add176e2ed85d70a590f061d783c0848707ec04382429edf22f44d480a314851c6e139871a9edb0fcc29983c49ed700c47b4c537078d1c6e29b8583075e07ec043803104861c6c1e3474f8f021d3a7b3c6851ecb11ac3104f638ea21bc639b86f08ccb146c28e86649dd3157c7744f618246062a7afc53d0aaa031a7aec6b907511f2605c80b30f92015c0104f5b8116090236cc6d90e913d6601583c29eaf0c0c77442d98042050c16c83129eab024c2014f5382da05a42014f5189ee16fc010816703b13d3e39c87218f961c827a6c7830dfb1f1437e40c78caa194c29640c38186003c0634f4b812610127a4c65709ba1a1a7a3c093080d3d163a087898f161e227a1c1ef07593d0601f8ef900413cfe328816506953cf61ce86611e7717343584f3989ea0e7433186b09e6f185c08b82de8363181c31141af835e07140d84f3584023cce03787c18e221b663e086d89e6319643584f2f8b4a3cb63cf87129e571dc43e586f29e53089c1004f278da21d1a792c51f0a320fa2791c5810b453c862c182730b453c7e05e818f032e076278ec35503b13c6e1e185a70e961e7e3d9879e9e2b066c07b80bc8e373c5438d4f198c7a052c1894f17840215a42d147598eb23c563df87469e2717842164f118eb21efc3874f0f802a003c786c0f900f53c2e0c180ac9e1304fc317815b0c923c1e37c878b0f753c16239812e9e0704f431883010c921ca43e587b4826b195c257412f826a00440974083810609e413b8c688107316413f8c8a8103020c00680809dfb0eec77e45a980b6085a2d2c5a90a1a1692780cef902553bfe2c085a69dfb166404e84049df714442b64ef98212041c0ec4ef787420ab2761c4f90bba107a3e4c18f032e02cc0ec8107017e00840c781971d851e9e2df81d88f331a642f687c90f961e9a3a9c7bf0eb11b4636887528edb1efc38d46d58daa1db23aac54d07b11b4e369879888ef1b4c3aa43cf876e151c1e743cd876e15041e643cf88ee0f3a77ac471076e0f3a779cced0a8233ca778c3b707993bbe086846302651bae3c385c38f5a1baa2dfc145029200820a3c5c30a3616fa0a1c14702860082776c65702da12ba775c0c9056a03ba774c05f042d3b9e08582de8c4f01d403b80208c43189c28e86209dcb0cac18b8329128d3b8e7708cf7050a37b2770c27904ee09846814edf99ce36cc1398d929dbb0aa412a4edb82163b6630682de9daf071c0e681ac9dab05a40b684069da7006429282189da307240e781ac9d9f0c0c19d420183f20802766c52305ae0862765c837086a20d2764c6a10d3605ac1b047e39d92207415a87e29d930adc16387d89d8f206415b883a9d8b015c761c05b03b122be15b82c7115d3b0601f81329d7f0a1c13e827119ed3af6138827d0506364a75dc1ef0751) (q (ReplayFast.packedGroup 6 0x447e12b8bc49e27037c789400b810e0414100800b0e2944761cf83a12237157c02f8218a233148400a8218a22f16347a3511580f6444e00a80bea2230a54062510f81121c5437080aaa21b104c77e43d58a9a0f52885c4a11e8d442623f910780aa0faa882c0890155440e2a383c88923140c24851018c16187287fc54121b143f628184989deb010c77a50fb8f3e168287cc39d0742437a87bc39d0742404a87ac19f072143ce30682dca1e340d405550ef810e02aa876c475034204ba875c01b026143a636f8712a1cf182c872c53f0c45438e1cf833aa1c3068476050df8122095286ec3f10a9a01341ed443b8c0a041421d50db8a8e436601e8ef0a1af1a0c1c950d58c163e52869c39f074243460298210a19f0df47ae50cd8e521ce2800d0010401112629183e90892122a813c615204d19be327866ea197140c215424980423eac12450c98a8e3f02863c6190c36176a862cef70496081c29646418c5e1902861c69d0d5217f2860c62f027e11f278ac4b70c9a1adc0f1891b070a3c5285fc1770cc612ba85ec0cf01a200827e7cfcf075942ee36290b983da140223dc13f0c5e11ea85bcdcd1986087c7174e3f9c7e0fbc71c4223844636c285ad0b5216e36f410f8e1ea16f08b41138da2a16b326c65b8221190142ce28090af0e5e1e32858c46109153d060488f40a15f0c9409e90ad8c620c02855d0ab050a09fc6d850ab9a2609e467950a9a152341c13c8ce8a1530a1413f8da2a14f348c13b8dbea14b377472782771a7128562b28a14a147052c24550a183d2056a84fc62f0c89044608a811103b1427622084969bb709fc6ed509b801e005403f50998d7a401e0f49006a12f003400a80c4a12b079c1be86b906520ea2849c39d02d60762848c16b06c5410e0349042a07f3b3481f508f84d62e9a7e5cda51a1209ac6f0423f847e0dac32881651f960d34399873aa11b0244845c58f04b140f61c6903ca09302e414e4f6182d63e2a384c60d0c451c1627181f31ef115f60b184bd1ec115ee2bd85190af91bfe0b590488df7355c0cf8d1083bf1c2407640e382c2077c37d818901c603a438286f702a51bee37f86fb0dee1b5c0728152a0fb41f40b882daa113150c30f50879e7610b2842c06902b541f679b907d05b9420e2cb825aa103055c1a587330de941fe59684c5138141f630a84aea0f700ec03d50799e0601ea83bc167024e06a279fc2cb1e7d41d608582da9e2b3c543364aa581960324552500d877a0eec2564f8d802e04aa3b2cf8d03111d8680687608e0f1c1c3b250738b923df2838c15d200603aa837c6f70e0941b601f80bc8493092477b506b8e621b5c1a5813705920c4a79dc0db1e7541a605390678dc61d42832c6d30e91418e3538686a0c3027412c505f8d723fe41d6505d9df204c2814c39d205140be2da902ea0b700f41e5505982da135c0d65057821604c282ac17706c1414e28d85270c454136126904ca0a31c043a0504f841a413616a8020a097059c0b48626a093091c7bd5047816a3d4280ac161202941160b38169004140561bb9014a08704f40ad5041821e40fe18682de8e13170c384503d82d63dea81dc167024e06aa7dec5011f7a057281cc69d0d461a1a81bc5a7206b1b8c3d1503388e604c2818c6c9205f1964343502d821a118c098502b8c6a1ac2814c65d06c2409e30886b0a04b172c15150238da61c4280bc16b202d408601880aaa03f015403d501d8cae1354343501b848e1f1c0e78f7aa033032415a80eca02f091c3e386a506c54056327834ca027163c12b501183de1b14280500f8f2e1cea806c77308f9402e03480eea01307b403490078a023ef40ad500580820f2a801c6f70dd1400638b87509fff1c843724ffd8496166a7fdc3a91ff33db40ad4ff7819a10427fac66309653fce2d9852c9fe302dc05880209fdb0ad40648fec9fdf00fc05f4fed87563f3c0764feb81a61f1e1238ef68e071c0c3e34fe984ba0a5a7f3c05304293f962aa82149fc705b42584fe180d603ba7efc55f07d53f7679685a69fb705dc33184b09fb304740c54fd783c23f427eacfcb1fa71d043c485009fa31b0c1d54fcf8dda1d027e6c0d31ded3f2e36283aa9f93034c7ac4fc78a7e15e27e2c7a50bd93f0e32b84b09f371d0c3d84f8d8dfa1bd27b6c6f90e813da63c487ae8ddf1bbc0774f5b81a6091c7acc5d31ded3cee2ee8ef69e3f172c1524f1b8daa1d3278ac7970f053c2e3a087891f511c6e7108ddf1c2a1c6c6834f03809e01440ec4eeb80161c2a2bbc53d0aed340e07685eb0ddf1bbc3d8491b8d6e1f4626284fe8f9f045c30b82e08f9300fc3e447cd807e3c7a16cc39f05b11f2e1d78f1a8f8b09ec68147c3805a3c2a3dfc3251e051ee60158f6c8f67195479d47ad85063e323d5cf9b12351e2e1d78f688f030ebc7ac47638b0e3d6a3aac3b10ea90ff601c8f14848b07ec122424183f609021d9c3b307f91d160f58eea87ab0ec41ea43db87620f6a1e1c3af07850f1e1d783c688770ed421d43d787620f5a1ecc3b107b10f761d883dc886f0ed421b443f876a10fa21cc3b50871103e278840e8e0f1d1438347438e8a1d0a397c7450e5d1bbe3a286ee83871e2c0e147018f161c0239bc78b0ec51bb63c586ec8df31e2c37c47178e6e1c5a371c7370dc51b7639b86dc80171e0400546e18f02) (ReplayFast.packedGroup 6 0xe343824bb3803603125d7cf1b078d2eae35f8ba987522e965bf8644973f1ed43244b95803603025c8c60b0c452e1e3418291170d2e26082860508792e1e2a1858d0b812e162c185a697071afc32283ad16ff1d0c3de4b798d7e0eb25bbc5270c392dce00a80c096db00e488a4b6b8022006c05f4b6780723c325b0c03901f2407a5aec28504012d6e24e83fa8b473cb42d14b5980de3e142b6423f855e08fa5a8c54d0ad91e865a887a096ab014c83d4b518dc207f238ec71d0dc243ba3cdc60b1f0d002e1e4800b0f361e3a5a7c46b21f91e6e1cf8ee48f2300ac1e286d900dd1e3e1cf83a11efe08d45fe839f07423dfc11a8bd3046e2d845d580370436447460083ef0a76145c12f82610c062f1a386c4611f0d1c2e29085c08d4f00ac36e8751078518962c185a28c070e741cf83a104ae446412a400b8792002c30185350a662eba301cc290a762ef2005c3c900150ec615a89d285c7014c10c42d38a86187429385b8859f04fc84f82cd9e0e055a023c5430d021872005c00b008d07e6293861e801744741ce8603059a30745d78be5076207e417482ed05ca304c1678b9117fa150c34182d30c4a0e541c98b6708ce067c12f828d005201346118b8300162f22166d11d059a2ecc3018ba9177a0fb417190e317551806305810d08ce3e1a171c39d05ce0b8c5c48bad0d060e541c9817b033e097c1468b79174a00c41e1906721dd0b361ce8037059a0ba417282cf0d4e18041c9825f051a0a4410087150dc20e741c9825f072a05ec8718bc721de2dfa312c39f0742189429182190d9f003400b81308d4f1a0c300d0e317f10b4e11990d2859f086c869821b073e0b3c19b8c0a859f08841138b5a859b180c88e82cf17e60b3410d822721a62d72166c2d3006e0b3410042d3873a097c87b8bc504d2435c5f142cd87da150c38a874f078a114c31186210c161a045f6845517dd011e02382cd05a644741ce839f07420b3c300860317522fdc01b86a70a421b3c108821b0e16080412f826d223d1c2e10d854d0e221b4c2b685e517a11b3e3538521006e0e741d0801500a609745ae8bc5044e44a413682008d4f00dc1ce839f0742084c10c821b002a014c5ae91290402097c13691208c070e741cf83a105ba0b6c291801704310b3e1ce839f059d18061ce839f0c010b4e1ce839f05a618068798be485a744741ce839f07da0b3e8798be8859b0e741cf90f317e5011e0238c29177a0b341678b7285a3024412e42cfa23a30e41f78bbd006e315c5ef821f04f21802166c03718ae1abc35090d3043617f45ef827904021c54370874f0f16114c1cf83a100a60864291911d1da61a9c0e882cd0a06314422d8455173e312c01d8f95021a04b4258802100f605ec04980df015a2e1a166c6af03ae10a4219841f01be03e48968b87179e07f604380a6808f0b44169804716ce434c11982e517f9011e0238b7721a608cc1728c0e808f0b34167912d008e160c5ac90d304660b945e34047859a0b3c0fe85ff0c0a011a167c0370c0644745b68c2f059e434c1f6821b17b10f6e369856c808f00dc88e83db0436434c0238b6b0da20fb43a383c287b744b401b911d07b62dac5ac83ed04da145e10087150e9e0f0a1edc0370c0644741cf83a100a6086428c852107b6080438a87130e221d3c3cf86d30a2e17945eb83ed0785145e2b685a107da199c61984610c3907f61668037075e180c0fe839d0f221c3423b8717008e086c10082e504be09b41678f77178e08cc5ac4047a23a0e7c1d082110426434c02380150a422dac5b6840507da102c3aa42cd806e0ebc30181fd07ea160416782cd0e161c3428b874f0e2e1e7c78b83c28c0744741cf83a10a92153410c805316d50b3e353839d0d5e0e7c1d0825f07b614842cd8219002a0952166c39d073e0b3c1668abc87b70e741d0825f04f209b412b8bc285a70b4488e86af0d420e845d78b5517662f041f690d30a9a086c2fe8ba70bca15b43cd879f05a62edc2c08a9d055e168a169d12d174a160c13385a285a344741ce839f07420f6c10d82270422084c5d78bb31782011c00a85210a9200ac1f9825d174a0b445db840508161d5436887470f010b462c183af03fa0e741cf808b07861d1c3c786cf05a60b4455e43dba23a0e741ed8c1d176630f401b83f307861d4438b820105da0ba412f8285172a305c87a8b848c033c4c10043db96a22ebc5a78bc10c020f6c5db4601805615341f8804d076207f42c083c30e8e1d443a486d10f1e1b7489343db80562d3c2a683f1009a0ec40fe912d174a160c616879d0e1615b42b786050c06180435d85e30f2a1dd41e187470ea21b4436e83db08f601c2616c3f1185944a61f88f138e2a30b63a7878096a315341f8804d0762447435781d7005244bc5a88c2d226244a438a871117921b6c369912d00de15b420f8f12a2630e7410082ed05d2097c5c88c1307220a140cf8b82a25f44bc1f88780a25f00a42a683f1009a0e7c3a887490dba1c5c369806f040215b417282c106762f4a896c39d074244ae2cc809d04b92f66100871117b21b4c2f2856ca253153402681fd0b0609b4100870f0e2a1c44368878f0db6449e369875507b61814301860100e215b42b785c708f61aec3ba87948793151c23783c8a24b229415b88d6a247148420247c18f820802890c2551789))) (q (q (ReplayFast.packedGroup 6 0x179415b8a1f0bba08148a591a91ba947a604781930189479e8d585e51912470c8f3806d13b5479e16289d8a35746ac8f385dd0832477c8d651e78a3614642ef91e584060cea8d5cddd191608b44ec85652355478e88a91e18bba10b28efcddd238e322a8c4c00f2311477615b891ca3b7476c6e94dbb949a0adc1908a1f040628ba180c5e70a8236e410d8c8123ba0c0428d852f0a32177c88a841901be36ec8e9c04d07de1a9a180c56123a618c41808648a3bb320452691cf07de17741028f811b75476e64583ef1bae10648ecc05f1f01475e1998a4ca3ab0adc51050cda15e43341d451d38bba080c1028f81145e47461f78dbaa39f0adc51451cd9b7e17946de51cb804e3212180c7b50f7a1ca43a1830103660ea28e4c35504b5471e1f88dd69dd71af47754c4b8752312c39e51c583ce46ba8e1c2c5122147063a183a8a37f043c0ec51bd87a611f24e9c2b7058a274a8ddc157237306dc0c451b783de46ba8dac6af0d5a067c78051a5a34a46ce0ea80fe9d3b0fc41f98e9ca3633ea47a28ebaa35f1b147e98eba9f0b3e1403751ad856e287a8d5c2c513c546a602686a6a3330b1c44f5115856e0b1c4484345868a466429f91149dd73bac2805115a35244541d18dbca35314fc6e5497f824225fa88ac53f1b9609f488a91a786d228f28d2c51b0a321abc8c380ff09f2034c2ef40ad88d61262054c2c711290006056800101511a9e01586a6a3470afc15d8a0ca3430b1c162887e8d4f1a9c0374f9d9f3a14028cfca5b233b0b144ed5199868a46628cdc361021e189a8ccc53f1bb917a635d86310bd219248cbc7b70f5145f63c387a50bd10d1628d917d0689465607c8c82a3270cac194896ca3231d3c7ca4345868a37348c7c3a31b7d463615585de868b146c1a2917da2fa09f41339175231a365a1a2c51b068a37348ba82631b3e463604882ab04b10d1688a8344a2d3024406051158a3a146c28c86a522d20c0c16f801702de08641558362868b373428e851b0e1a367c88a8db5068a28f28c5c0f92302462600a807aa30f07140e780fea30b297c1ba8a3ca307043c16f518181f200e4060517f83e2069a8bec5e514b545ee20a8f4aa2f301541f44bf397e60f0a8bbc4530c4145d68ba827d04f633d28bacceb04fe37328b9c4191e4945b628d851922d945c6069916f83e203fa8b6c2ab042a45ae00a8258a2d31a941af83610556451e04c82588e1b0aac12b444b88961c32862c5db21893ef60f48fbca157164420342d98a560b623e5c5370f95133e22a84cea07f016c81f50a5a1564292821c1e520853fb60f58fec9f27434c7c951398226451a5aec02f16b93ee62998fb897ef0e745fb50f580620f1a77fc5371dfd405e1c49016a03307ac80c50d58a7643d2120c2730481428e11b915ca0b318f48514f6b86fe44e2794c0291e511bfe1c586fe923707cc82c47b983c6246a1d7c3af1ed51d8e1d787b883f707ec3b14ebb8d8a3aea846c28f21193bb623390d489eb13d4776516784ea09846fc51658726458e1cd816b06c93e562998f94a2c342d410e822b191109060438583048104ce77c8132a2bf00ec098515d8a7e3e828adc54f0aa21ac28aac4db22a9456631882fea2af02440468ef6a2ab11048a851538036004407d819d017d45460b684aea14300f403d432380da0c8c850514f8a4a147c2ba514d80ba0f9a224c1cd038e06a20a2c017028a11228a5c55707d1452602c81d8845f018485a8223845208bc11140d183e203440ec514783a607448a2d02705c113e627c80d503b1450e1dc855f018d428e23090a2a28307840f581e710a5133e24e8b89099e44fe3bd876a9393243c09089c8a27b0b2c17b513b8baa14b289cc2bf1fad44de048825aa26b078c0c551338d7a427a7dcc3ed1f7144c614780c0978f18345e3512f8c1a187a896c34f06252d6e3b887b4887b127421e8b5aa253067c83651278476085a890c2331f21447e0488258a23b042c88cc19f1d8311cc76047578dba1d5a58ac4551629445618182dca1eb00dc1e150e38652435e0ab90659eda0ea2225c461089502ae0c380aaa04b006c099500f821604aa7efc02f0a6a09dc11082009f8b419c0554f9587e61e02794c5351e513dfe29a82009ed3163c12d4f0b83de1b1478583ac9ec7097c1cd47078e0e103a798c05300fd2e2624e8b889e5b042c1704f178a861a0c5f44f1384e643bc833878a9e1b1edc3c94eeb9f3a192262bc1570dee1e142804c518b0212741fb470b8a321c2a616c5451f8111462938450876b00b408183b508b230b47b54c4b8f6e192261ec03720020f1a61cc10b186718341704c2f819a4092616cf63024930a61c786869847304c1d64c1d9ed217b260bc6c3074d304e7e2873e8cdb07bc362864d096e0df4867900f0cd9112e305844a981f13cc27b8496981716342004c0180aa0f9a5feca59096e295a5fcc05f1fbd2fde3638f3097e741942b6470d82221c325f7c5f70b712d6e0448b5a887b145421e4bed8cae12aa58ac49d16292fa62c7828d0b812f962c785bc97c716342024bdf8b32101a5ecc38f05392f5e281842897a702240534bd1869e0b821ecc54d07e201341ec4bcf8b0609cc121456f8a9a0fc42b74bc988460fa25e3c30305bd2f1604485811dd52f0631e90a2977b146c28c841307d22ede00a84048e0b) (ReplayFast.packedGroup 6 0x44b41a287938f2608ec2a082ab040637cc66c8ac506422c2a1a2c4fb05620c040fd827704c209e413a912d0a32483c6918075043203e46958ee1068a36ee0a584969a47146c28c823b0a82336488f8c691a6247b49194cd98a323c42669d1ed1c09332615f81fa982300fc8da4a7186b2076251cc631064a19223c9c2ab01f23b822c2c6c122fa14021a3d06f02ad0a7e36290068487079c08d837b20ca05620fdc1fb14b5090608981d883f707ec8968233056244b40fd80df04360c042e28cc9053e36ec4908a4d03ce0adc36180f9143e090415582030bca28bc9088c111a4637cc31887290e5a3f7c39c87930e1e0ea42c283470eda090a14fd12d0602332415881fb01be086c28d851919a603e48b98a390846177c14f82410bca159473e8a6507da0f4c73b91e714e128e6030821b056e1b0c1208565145224bc53a8203200e04f451c42418a3614bc7428d2116ba00bc38787150eda1b841208bd31be239fc155906099a7473c8964cc9a25a08dc0fdca5b19920ac48ea85dd01a607ec8b04cd1a13a1262664d12d0a7e08ea0fdc301225a0ac411a81fa8db705dc0b7844e83f70adc06f821b1442146c8bd851923da14bc1558cd30bca332401486db04021c3c3b681fb1c060fbc2a38dfe83f707ec75483ef0a8e3a7a664cc9519a207ec3b6870f040200dc0198cc9079e31ea36dc02904021c3c38a876d0db601bc0268e0303f63aa2669c51b22f614bc66c92392436334c0fd876d0e1e080401b8eb699b3146c8bd852f1d56333c66c83ed1d6f151c6654eab80520804387876d1d5607ec8b64eab9d6e0fc475552398052080438787150eda1b6c037804d1c0a07ec755522b80523ca41f8804d1e653c1e0ad8f070c890ac618082b1085a17748fc85dd2456227644e9237856a289a62dcc5b19fe0fc468052358dee0562919c3ef1a6d48c635d87bea45f005c03d522da2e634e669c8d3107da34da915c0a91dc20aac8fc52299a7231a41f88d36a4370aac64b5211924242bc5174eb599b23a941f78eb4a3c71a9434f90fb871a1a1a28bc0370a2d29be014803719211e1e87d871285630ac4896878723c6227415a8a6f144d1bae0f685010dd603aa537c039040a01ea3c3d12d23c6227415a8a270f0e08ec2b0820314f228dc35f87bf12591e1e44e8a4b01421e1a531c73708211e1e2ee8a63125a0c5406581eb0b8a01a407586e90dca170c37b875f0f0e10441e98a6f02b242ec539848d024229a28ffc11323fd46860f083831eb945868b080fe93c327b44e989e083fb00bc8d081fca3c300bc00091a1a1d208028b6ce0507e2381a896d19f060207fc8cf82bf14193c468f68c971c020fbc70241538236054a0aec15d18f50fee78883fa836700cc100415d85da32ba0acc15d0366056283cc1b703153d3626287b91e9a0632445c88b23422784161889c93fb477c02f85dd22950d1628d85190d52014c155870d225a0862180c30113fa41e41a2921122da478403a82372435489e4a5833315f1488e23c8496a43733d428d851905561c349078219069e3c641f585472399485e24c849708ba122a83cc9fd01f20d1483c89fca413099c6ca51a582de189a8b6c301234a45b467a51db827a3fea8d2c30113fa03e44454ef38d7e3fea4fed211060227f428c91a5047615842a0808319ea47b4155921b241e0fbc77991daa34b222c8d281f523ba27b24fed2110602146c28c89fd043608ec2a091ed2412483c88f9226a41314648f685410a5e0aac9049217244601341f791fd01be1a9a8fcc2bf23f127f618089fd0a821b6428c916d23da489e904921707de488a902cddd19160fcc6e94cf5a40a33d2779c27f1de548468f592109ff7079c7fd5225855e2a7290bd2171ba5488e6cd82671bad47f615f91fc817b023c05e52218126030290ed21d1ba541e68c48039017a462435786ad00720ff483c521f80a2122a8e6d21b214a0fb48e6921d84fe33b290dccef243309fc6eb488b857e222a90bc2671b31483e15f920ea42347bc90852158b3e2bea4f6c2bf13d91b6615f86d8a42347841808345057e0c541b3851b0a3248442ef8423236e47ea909c3f119dd484628c91ed057e0aac1608af6a41f0abc547520d82ee0d924fed20d13fa0c024f6c2bb055e27b28efc05f042927f68ef86d9857627f2039c6d900e5483615f8300a417167c50851e186020ac615891e123f1477e28c916d23da0b0690491df04ce36741f88d9a85630b0415891e1114933d66cf826519e94826645920784ce31f2902c27f04ce3392866c6bf03ce4332901c1e71895480602e848707d547fe1a882e0a3fb0af446351fb855e2aca8fbc1e923ed47e615e82af115947de31886bd23ed222e15e82bb111547de280878523eb1edc32251dd8bba10a28b0c1f508510c061808a5a845f08bc8b051c38d6a19128d5c6bd03d21402180d1ab0602470c11b919c86030d148d591c306ce46748e78300a3a30cac18b8a3886030c046df4db99b72474464051cd9bba375c1f68dd2a387470c8e691cf9dca080c8ee832d239d470e8e68329238502f60c980bca3e704f480351f1801a47a28d5d1ab23df08d42bd51aba35647ae1198340a3cf123482d51aba3c614648d585e51912479c8f68dd523d60fbc2a38dd0a3d7037c2a385e50a5e47ac6e851ed8832017c1f451eb8436)) (q (ReplayFast.packedGroup 6 0x429a6a3c27904c2351a66cc3250d7a315c1bc873d1d75315e31891f48afb0dec2be4bfd8d52082478c814b229649042454ac58aae47b2539c1e106f60ea24bac4c12461204e0b186d689fb13f44ba8427102629b68d688949483148c29385de946f046c1bd888183ba22041d4480f856a203a259c4b31dfa0d924c0c1e712ff1afc4c34979823a079c1c184c71eba220639e87410dee1c0483c470383161c0c7ba44fd9246297452c832b09fa1af40f488810f0a1edc754864489fb13f44ba881303f6244c1b3924f234d25d69238a5a89fb1af427e924703f60cac4ba898112fe244c30c897892ff1af40f4897f12262b144c3c13d0c620b324c0c983130e28da4bad247102607ec52d891312ea0d9c2e686a519b225e67cf837b0fe125d61bd836912f113f64ba80df248e204c27e8a73243617344c08a77212a1cec3cb873d0f6e0df419986bf0d4a126450e909f0d1e29b47ba915517f9260635286bf0666079c53b898107060ea439d87970e721cc43a087010e7a1c9c1cd811b05ee0be4164866b18ae2902335c3830c9e058480a866b031214e40fe44fd865613f48a38dcf1475261e09e90d689fb297c9238499130e296c40981fb0d4a45cc8c284fca2e71a94927836709f9261e8a38a27130d451e1be891299b30b5c62bc35f228e0d82516c36f145925de7558976974b05cc12c44fd83d222043c287b709fa44cc8aa8a5489fb2ff427e497592ea225250ec333174a42524bac8132476315c8b98975056a28724bac32b102625d462bd17d10ad287635e8cd9143525d6409917318ae25d450e923786ce244a50ec813248e48dc0fd924f056a46dc1b48a1ca49f1734352816b21220d8412c82d7249d315e35e837b18ad25d615a8974a49f00747cf46b78d6a1ada926c1cd02691ade0f186b6a49714a42ef47a78d5e1ab407f80b5032602bc3d352498b26447a35bc3850d6d41e683c81568d6f131427fc6b709fd491e40991d4a47f153c2ba51d7856e25d2799c0291e663ca28cec5890b7944ee2ec913a9d6f079475b4a6394c61d02409c813247d291e19490d6902747748ce8a5d1246204c2b286bb0bba294419988ff091a2952409c6bb23ae204c0f390c7149e12345239245a48a1cf4867519d94ba248c35d919d14a6079c1998203146218c409e924291ff23fc69150d783ce435a922c7b7213d490e09082cca3bb174c8ee44318bba174c21850d782360dec86b5241877a185c296519da33a48fe2e98a5a9bab00e403f4b9f9baa0fbc6e848ff8c5e1dc45cf468b88861262325c97f124e048c47f46478c961a2c323523d83f616f23c1c2af0f0548ee44f82b5145145ce8b9889a9fc703740ec4783857a228a27ec6bd09fa1ade3c287830f6e1e5c322868f1ee907ee0fd8fe30d6e109c30d8498a473025412c46b783f6174c35b9239055e2a8291cc6b714bd18ce25981cd09150c8e09e8322828303340a086328d6f07ec7f184270d6d27ae15782bb13d548ce3db8797213948b615789348d6f48b415786b703f6174c49a46b783f648b42e986b7055e2a6a489c33323891d8615d82af122518ce1e986330ec127be15d82af13dd279615d82af13c9473e24b91cf093148b67f181fb084e48b2918c37d236148b64918a590d6f1adc0f485010f1a48a63a19094a4370acc51252118d6e401a8fdc37d236d117e22f848aa3f30e0c4c051e78d5247b410c805b0915473e2208bc0a383098464b4ee186ce470267acee119e946fe029807a9fc73f8c0fd85d3112a46d615788a49fc70af40fd85d32359137626e8fe2a35b0ad45104eb780d23ada8bec2b5123945ce15a8a24859b0b34322516d8ba210aa89ac0eb2006410a051c0a3131944b608d8f4c9323046c090899091031af428047b981d21ee21d8c3b111020aec159889091030ec443f82af11010ec616182bd07611ee608d83850f7213143c287830dee1bf40aa81b722693d361c28f4ca22b046c09089c692ff046c4bf4c5783d214043c186fd0236315c7de81b701d206223abc04d21ba1d5c03750b3827e1d9284ec66b0d1e191267cd09d19d2098467c509d84ee09946ca506f84ca33b22f4c5650bd1419608d89c88ec31d842085061857a21927c2c16f237e0d82795c0fd09f13c460f884f89d6f04fc6918f2b02b53aae262838323613aa63188a309cff12d42584d23827e348a700c13d22b137c625884ab02e23e1a6e7c6bd19b11d9608d87649a470f4c317847c99b307a48594cd38d8214023b2c1dd0eca055a664c4d5096131a6101833b04752b161bd8976944f0dec8db49e1837a10424e9c565246122768fc9115113924b64f089ed13a60acc51341fb8a8607ea3c9c3f307e2373a2c2d1ad14950d1648e82b712590c062b28584856300dc1e341fb85621e4c1a28cc9060207ec1308279225a08cc2ee80df043614bc11a82050556486c8a58e07158a00a47028b0b809a3e145a84793a25a0d143c9823905620c040fd827704f2483c07c854724591e4e18081fb04ee098413c851b0a321e4c9078ac5223e47b49144ac58a32325c70383f119a51e4e28d85190bbe0c040fd827704c209e42a0920f0a361e4c88f8c691a6210649194793992e38041f784191c090d16664830103f6098413c82b1225a0d143c982b103f6146c28c85df084647ea1a2c2b119920c040fd826104f2) (ReplayFast.packedGroup 6 0x1ab40878240849b35844ad87032366419429287032366244c1268ec7133d09362928d610e0646cc8c980610d4a04dc0e681d5234a4264426924b06ce0da414c824d15d5469614f8f4c9ac3496c38191b320ca3582614c6a50d3e138c6144d619ac210a28cdc2b7212a2aea6b0d2510a4a244c763813700c2466c84c8d609d8f07c435784f902d2059c7638626a3371c0c48980d503e246cc29280610d5e1ab47a686c1200e04dc27c909324c94196211899e9f4b1abc3568c1124c23e924e8c17323490936126919a922746cc48984230e06267e14b8593249d25be36183a892271494030923123ce464c4b7895b0d7e244c4e6496f8d521c0c29291b32462479c4b791930d4a1a7c1b38687133e0dec486499f896a1afc83284b500c23ea43c286f702b211ac88a496fa32627444cf896f12d5267e0308ef3026e04f44cf8297053a0e541a79266a3cf496c91886bb23ce25ac93181ef0aca14043c68743240649741b3922ca40707bc4e890b2a3cf149491891b30e06480c92e83670716479a4e6c2431399499e1198312a3cf018435786ad01ea03f48f381d924cb0a5c930c09918214976352869f015b02b434352038a4a48c48d980610e0603d407e86af0d5a0a5c14e8367072a0d5490152318a4a01847a6888124622b6492e925fa3261b14121525d8a4a22047a6806124b649663608fbca49748ec8db896aa4832ccc75589bea477018435786ad01fa480e0ec91e7826e3bca8d9c0f90a493e167c28626a1671afc1d44f858d5e1a9435682951f0a304283fd07f1669419651b89cca09b108c92745258a4a16242f8924f0bb2108c20c925e92df2434755896e85f704f417d4f35856e2a7a56dc3031e692b66440811b2461272e82689cb1821267e56d899f1d562b624e4d0651391312e35f8c4a9e6b1a941458361182136360148f349acb1afc9014d6380b63b8235bc32d0d6d358615b8a9a9823164c12e4b498a7e48fa5a2c00f1fd12abe0f880b901fd272e00d82e09373155c1f2496d838e46ca440c9b912d91d9628c923a8a4b49640fa88810e061abc35684230a4a49043b2924f0476164c14b80f302223fc4104833a936b0adc5554765958a220492c84232482290428181f50e061abc35286ad249e08ec290851b0b26164418a8297052a12ac05080b901e63f041b38c1123ce187c333833b1d9e0c240ec815f136a48c44e589b90eca04fc55749cb969242cc4b649b9856e24fa4dacb4513961aec92889b522fa492c2b28cd71b1a363c2678d84936b1aec08d924b0aca26e447f89b49397256c6b08d6313961afc0f382ce9ac707740c486fd0e761afc5394d61823626fa5a2d265168a1aec930925d24952d164df8765023604fc6b18d651ac212745a2526592b64984931c2b7126549862b28e5f1cba0fbc657525b86560ca44ae5065a0ca048c4b35259a4b649642ec925f8932125c23091e6a4bb046c8be51e79782479a92dc41924b32204214468b8d521a2a92bc95b24a30adc49a496ba4a225aa345c48b0d160ef489d52558e4a1cea928c2b712753b4e10482d891031c0c92885f31101269e1b4837b06fa269a440c0b1016e109c24b925504763b4c18488809da73b4c2df8880a4ab173c8f65253827e435a928c42724a203fc0e385cf23da220624c86a91101494624c85cf0ba21aa40ea80591101493e2ac85de955f0adc5574f1d9e3a2c12925c9af056e262a923caf7056e2a1a828c37b14e641440c6523193320adc4e749cda4622732920c6af0d4a1ab434f915b247e48ee28d85dea4630adc4ca522d9d76486e39e91c18f6e191a8c5c04d07de14dc353517d83c20dec5399051031126261bd8369131126961bd836913491496292924a93a3274415b8eb386f60df44cd49d186f60df44e84cd78aca335c75983ef1d4541e606a84289e9b2d2c15b8ab49e3b0adc5464ee18ab20862703c37b0ff5381635786ad1a77023c04681d893c31abc35687a724723c7202cc05907d111f631783d313c211f2691d1c11915325e2c9825898af182c25542c18582098413c8e071c0a0fc464b4ad5813207620f1c1e31e991dde0c780c48e071ddc27e8703245926062c88f4a910342c424b470389fa0abc8be8777153a1ddc54f87030eee220427e8379122522062138a9a90870ccc4bc481390261bca381c4fd057a1c0c3bb88a48e070abc27e464d8c9a12fc0b1870289ff1af427f482f9a76099c6a147a78b26095a3bbc77722fa174c4ad47778ba617740fd86a50d3e45f44218d23233a1e9c86384df10a220bc34381e70d7e0ccc77087768f4f174c8be8b310ba645f40fd88811086348c8ce81f501a613f4352869f066641e490d852b15aa080c4c084e30d0e12543d3833b00ee462c75449818666174c62b899f222a260262bc333023a26045674ad586f20ccc35f81e707521cf41018c5715a9486e2e9883b0bb541e615d85d31419348e421917d20f2174c0fd884d214e176a440c5d322fa13f415e88d690930dfc08e84bd1101210e8be921b0ba62cc2417c82f1086348c2468848a437174c27e917d0576283459985d30666079c1c08f5d0e7a1edc8e1863123bb080c56751cd827e18bc8d6c32d248545f615f84fca2e707ec8ce4d39a39a09dc69c444589a6111485f468b8d16122a853c619093141e627d91dca02b099c6cb4ea9a152)))) (q (q (q (ReplayFast.packedGroup 6 0x138c45481ac85af07943f1832d23ee21b443c838f0d4a05ac1b082d7115a0a72474c06902b122a6930829291432284078878d104625d419686bf056a265c12180e911512286163897490fb131c7ec47d18d6a1f42436c8e911411f9e1bd836910d906363f385f10fce06344c98a8103e6174449d80f110fa064c10486eb15b62b62556c1e70d7e2aea43ec0f10fce1c0c0c689930b9a24ec0f98a8110fa2a46168829490fb1abc356816b152221f2552c5b518512a4678186ea950324ec5404a7f856a2adc55c8aac90fb08ec53f81cf10f9264e078916d0fcd24de06580c915450e161c2864c920301a42818c78831b1f9c0c685d1014217140f582b51326220448089370d7e0cac53980cb12661cf43a087b70dda1cdc0758a8388220fc43234993831a0ad40f587e715d603c42e880a108562a0c4cc898f13160cac0658eb700d2264c075848d0dd2264491a4a83856a07ac38185b50b9a17447a580a10d4a1a7c54886bf0656046c552917d096a057c0b181610d0e12c41c58a82954b046c8284a9183d62a94548811b065201a48384aeb831a25e415a832b167e02844c686bf1d662bac5394b3f856a24d2575c73d0e821bdc38088c6831b267c0788703031a1f9c2da88fb15d6217434f86a50d0e0d9c05081e721661cf43a086f70e02231c4384aeb8ba2432a56dc30904752b6635786ad1c0a3f8a280c61b0c323e7a0c6c0f10fce174447d80a10a02235446c86a50b9a3d2c42e818d03ce23c435a88e3157742cc39e87b7213e2342478c48d0c4121f611d829501222b6a0c6c1e710fa1afc471811b14e645f43a0815f02c61c044788e7f03192ae635a81eb06564912559cb7f213d1f9e280893b01e21c0c3f380bb01661f8c319885918522a0421685d908321aa455981430c161864457c48b0929216642c88b1058e2166078878d11f6235c41188af10b22ad632392290f7927362ac89cc95030cec54047e781e2208c3f3878d014222a2456c559156522a619686bf11511f9e078882311f6028435f878d0fce22b2547c7b523851f9e8a087e683db0cac0f682b51d6646ba542cd6b1ca20bb46db4a7f816629fc0b5819318220a5253fc30901661abc3568adb03b2066c14a45018a02174427d89cb81e210aa432c16b07120d8242cc56510b114064e780f10f1a14044324879858e0ad48d783691509140619680a10a01219653f80f10fc61e344e787030d4a1aa443c80bb016623ec432838f151e082476981430626082c4e582951567162454fc5b70a592a3e49d8a8090f303c43c681e9139e1af405088fb10f12a0611d80531dc129fe078878d139e028418a850112eb03c489248658d7a22bc50e89750cda18bc469886522aa233a454c2c7056a22a44cb48e9858e23a243cc8ad0fcf0adc3f388790e82046c86b837b0e0246e24e7c979133d273635786ad1ac63ecc10c49b58476269601c91be93330ad44cc499f81e223624bcc2b5153d25ae15a8aba927b2dac76041f7833607da49dc5f31691240e08b844e91f70ca41958866864318c41908c4a8dd700e403d45018dd61402450c8a1116923ce034913491c70df41bd887c90f7219c43d88fd12f2238a474c2b51501228615b88a0918f077408d91ba8dd71af40349009037a1baa458c2b5153922be45882b711f514061638500915b22b443586c31153046c86b81b722f9216642c88c690cb22bc45446338c660b1c43246338c6623ca457c2b711d122ae15a893a91470ad455a4881856a24fa432c2b51565216615b88a29047208c45782b51571208e45788f88f831f04038478d8f1a0b1c15b88588fcf29cc43c478d90ca0ad449e468b8d160ad4759468b86f621da319c2b7115517a600691128a4b2dac1704501856a2a3a16cc6af0d5a0a5c11d833b06120b640ec4241835a11b40d340f18482109c07844f98d4a1aa431940f18a4a090434585d10b9a173c07884f885b30d5493040f18a4a03f412085f101ea1a2c381851f05b203c46dd86af0d5a07641aa8fa489f3125c1198bfc81ef0c8448140f1853a02c407b80f11f090c0619087e685b303e42f88296849b0c7c4114241849a16248268241049a16742e2896b110207bc4ad830124c50906120824d0b124132120c525049a162403087030a0217a40f880b923261a2c53f899f0d7e090409b81cd03aa052c3c68b470c5e48ec0f38a1d24860d9c5a68b3f09ca06b2120c1f100ee01d435786ad0d520c4c92780d509f2424c120816905b20b824cfc1f100c21abc5a5885120961b143c68ad88d17269429245e98bd21494280824d00c21c0c35f91930d16273411989a5133e162403086af0d5a1aa41c580f90f1a0c4c927829301aa0d6407e81d8934b01d4770499f934a46da345c5250a02464c2f486bf00c249044e645e98a0214944e78b4b00c2497a280c525049a167438185c5133e496c28089b50b6e0e3c57585e9092e10a420c814b0d152bae35d8703017207c412685890a4a0184356878d249e0a4c06a90931f4926d612685891225140605c80611e9a1b042808fbd071e046409081af09ca26d256cc4f9249d267e92d899e94ff08cc292478d826e401a280c6c103d214043c687432335267e126852500c2171453f86bb0b3a27340f7899e94ff3d3456c9258933f0c0492345e99e3a17a415b8a7e9227150c2dc42418d5e) (ReplayFast.packedGroup 6 0x238a43cc53b10f1266632b8cc8932f0c9470049958b963fda386c5930e19264e29c8b5c89bb195c26e49918abe477a4c7c59122f526261c68f608e0f13c438349879c3e38541f68e1692f3015490f49758ab227f24b5ca0510c22bba49dc419229524de09e8ff8922f0b1415b89e690f721ec198832f12b922e6008801700fd19ae45c866a91773b7c45d8ee304d6345245ccebf117124562c88400917322e4675826d19f522e614288b8921701548a5490385662a7247ec54521b123de0ad88f59eda0e92439c05310e523be1e384c90ef71dec3a548ed85660b1455448eb81a603fa473c559042523964ff8333122d17ae2f5863291c715648c648df922a283a46ec9110666278a45dcedf04da3b8a45cc273050e365a456c5570832177a455c55923da219a454ce1f1c2a0fcc64d48a7a36e277a451cc6507da319a2f5cf9b0bd522866738d3d030636ba440c9e9056e284a43dc919065a283a43cc5370a66377243bc5350a7214ec75248738ab20852112cca5044a31fa436d1b7162d21ae6a98d571a9e2c546aa481d80222eca406cc7f04da3232404c809058a0acc40e4809901a0adc40448699bd638b41348db090cf219c6528ca107da327a433ce3f07e20fcc71848618ad615a4598485b8556325a039c781005601ca42cc2851fb91fde67683ef19dd1fd630b89028fe700cc63940a78b0609cc0439037014d1fb670a8e1707de326a3e9ce3b1c820fbc653478d8fa61e323f3cdb11bd609b472747e399ea13f23f0cde304da369a3efcda904da37923e9cebd1bda09a46d947b984de3afc6f6478d9bc238bc1368da48d6b1b0c6098fd68d5b0784190468b823a255a22fc49908be125a153c325130d03de07b82a68cd734ac6fd826b1b9903de19980f68c9b334c2b28c1c860315942f6424d86020932319c6c30759145e29d851686030ccc18045eb8d8617aa316c37f074918ae7e98f428ac70fbc69a44f983de1b147ea44b39f363f42222cfa3174a3e2a207c1ef03ce0784485434d848e05ac1c4836285f31b0c7fd42d7848e0e2c14a42a793420c7c487424d849a1fb20fec97911b107b6393913c836f0e3c7a4418d83da433a0a2c6bd1f3a44ca09dc6af0d5a164c12e9261012a076209cd159036e0d2a078c139167e03c209cc9cf06660a9c16b8703027203c415a8aa50ba22a845438a93212a3adc39e8a970dee12344748121152903c6078885d05ae17c407887dd02720a9c16b8703031a173c2e681f3133e0ccc0f382f9027607f429680f1168a1afc2e886a9219e0df450e873b155a1a3c3cb848d028a3dd409884b524ca06a217cc2a705ae1c0c09c8aa501e2236a16cc2b515350a9e16b85d1139504ee09c8703071212ca09cc13b167e04ec09c82d7088a0a9c16c82f90a020cb40f282b50d7e262c4c4899107523db447442f9856a1fda16cc13b054e0cb40f286bf06f613e485942a792f204ea0fec2d7031a1c0c16c840e82771c0c09c82d701e2097c10d88fb088a04ec42987d310ce216c28091410d7e0dec859816110be1cf439c81230e4e1edc398917d05f2191432385350d1e07f41a6413b888a03c4381818d02720b5c47d85d10b8a079c4cf813b10d61f54439886f0fce42cc28080cd0e7a1d0443a86f70f6e1cdc0908a8302b104ee0f385b50ba2158c1b3811b04be086c2e286bf2166435c121873d0e821ce40de813b0e4e1edc39b872105f2191c79983f1052e104411e82a7114d158e2da829c85b30b5c0c680f10e0615cc14b8c11012a462416c44458e060b5c09c85b5071612ca207c5b3053907b65bf91c2827307b415a8139126907b6078813910a621a41c1914110ce1ad40f688fb219e1cf439d87b70f2e470c84f868f10c23dd424684c710bd04e622280f105ae21c44cc85d10b8a079419982b50d7e266c3f987f5131e262c065837d212a01a439e87410e76287477986f70f6e1bb439b87970c5618b409c813b02b2191c075840f213a047c2b18bc489671c0c0c6829c888b12cc2228333056a1afc7598a7309f31cf43a086f70e02090c07488c6888b12cc0f682d701e2086c27c86330d6a238c47d88430cd60e5422287df24a612343f0444583ba210c35a85cf0b9a14b408d92530c9a23c446e844511c919ae381825f0d6a07747ae873b0f2e1ce439887410e021cf4393868b0236494c31082f9091a19ac45c468b83ba3d7439e87270d6a1a9408d92530c420bdc326848d059241544724633896613e407888e311f60b5c0c687030b660a5c11e86b503ba17147ae87390e4218cc15388a48c6706f486b44f981e223ec25981ed0d7e494c47888ec896725e407888fb01e212cc35c81ed24a623ac246887a896725ac47e43f58f9e2f020f6c2d70ba203c438186a5096607b445580f105ae17443528703096607b4451863303ca24dc15a868b14fe42544ca8aa30e82210c08d8737154e193455884410b8a104420783d107ea13e20f6c0f105ae17443528703096607b40f78881133225ac3dc912c8967097c10d88fb0f1a23d443186bf11ee21dc8a088e32166494c08d88430e7a1d0439c873b11ce193446f87270e021cc43cb88ef05ee0be422082c90cd622ec0bb84b28f1b23ec0f788e30d8a0ea43a0878911b2236c3e888708c670ad455b42d7831a03c438188a110461e344ba8859071e0b5c31981f30e0a)) (q (ReplayFast.packedGroup 6 0xef45f640ab8ffe02ac3fd437786ee19ba21ac5dd07720eec06d841e86df07340e381aa850f3ae422c8d9081571f9400c83b700261f5403d806901560934663845918f1093622b845518e502ae1db83bd18ee335422d8cc4804b109c00c801300f6004c00e8427004a0284210801f00320ee41de87dd106220ac06581eb015620d45e087e9103e093447940ab815620dc29583b707720ef421a83d31d3633341f990e51d5d02ae0b6900c804b10840f9842700323b5c0d78ed112363de483d8025106e20fc415882709760dbc1db83b91d123a441f78cbe804b17841dc83bb077a199c2949039106e20c4415848b106a10d41e98e8f1d5a34cc7588ea7199a009414385a5206a02aa294c01d0a5217c42fb85b504b63bdc761880f0fae0abc3ec4ec3876e0ee4433882a901f0af44074b5b81b63b0a322cc330f9e044c09a447b8c5e0ccc23d8b5b0c89222615e8888930b29d453d8eab13093ace7598ef69ff30b0c46d4ff7858623527fac4c713793f661ca829c9e573cac0404f579fb22832795cbf91dd226447958f57088d3cae6438bf91dd2052c4c883a11e562fe47748f19190e264479d88b906b230ca252c6b1094a3fa244fc543113d3fce2098be29fd3183c2274fe19fc2221a7f1c6770e1516262c4858b0d613f8615a89e69fbb34ec7f14fd18a763f427ecc2c7110d3f5615e89da913f176c296858f1ded223644682bb113d29c61868a70921b4454091890c9fa716242c78fcc9ba30b1416188d683f3146c0fc4945862e251243cc60b089d21de43b88791ba614c46e84fd1806e3f421edc7110a220f6a7e8d001078923e647c82bf233125161948944916322c446b4fcf8b2e0d82251c4a306c13ece01883c2851b0a348454fab85860acc4524fa5806a0f0a7cec0d5019e10127cdc9db058622527c5d15701893dce2e980f0979f0a74048829490ff163c14791368f8b1b1c7d847b986ce3dcc3e287b88f5b0d9c3d6827522e91eb63d68db30502345227ec4fd0bf9215e5e78f8b10fe01b442b4f8b80d601a44884bcf93b2224c03389208e3b1c745e744a38b2a128c2034f858826321a7b6cbdf1e76100a7b0c097082e100a7aec5230a3a15d27a6c4a314392ef65de84131de20034007912307d13d0e20983e8954b18bc55243f587ea3c6279ac00f00723fa2799c227245502ae04480aa97df14f45f74e518596394278fcc0f182513de27b902a9e3b150c2de44479e32080c1a0417182e2111c2564f1b801e3282771c1f10355378601d8de095b31aec39e873f0f6e1e9456c864886eb1a3c1a5413986ea04e256ac255012a2b5276fc7f517811fa63f480209da716342034917856e2b3a481c91712062832763c53b0a6a39d2762c3a10d96174c3584ebfa08a069a75ecf9f0bf93ade29c85a313252a3e77c915e90c7079c0f588628283172c0a049a1934233740c28d088e6b26dc58e84c5162d193e83487808adf1ae41958f5d0e7a48cc39d431b8a6a089c79490230add04e618d82cb0c62193c54787290e6204e20f6c1ed0e693ace4c880db190d3a960b681f309ae06aa409c81302ad39fe0f880b9035905d60ba8e7e9d471b243104ea18c12182c8a84e7f82e2008258fc1771fe92c4627884eb1621197e27684ef163d196e32d865f0a592cf679a8b30964313bc2758b20966f13c427684eb167a123459b4e45801e409231ac5510c6a14b271fc48d164938f601e901e8b0f00c41fc87590785022e27884ed0116161c1d94e358a4216f2718c25f01850fe627884ed07f1381627884ed0b020fda1eac4f109de0f521fcc08907f1380678d8dec9bff060c6f6913f099537f60c184ca9bdb13b42778103087137961fc87530ef1378608680209ac31b4486e4d57809a0f5a648c5ad1fe52f7e04e8bde99131094643c05f190d2e560088b94990b3b1410c4b9f9bfa37fc1f88c908f2732143c98b9e990f157c1f44c85991232141f68c869aa70d5c8414d358a42146c2bc4cd3a04e0b72664c015042d184e14580c28c1f184c30786b0994718d43588613091532862a28ef098cf035c77b4c658aaa085a60ec94b117a019c4fc4c138c12181c3584bfd846602025e2c2351f412ace0f586bf15660eb25d9c65906c92e961c083aa96ff0b0c0f58fe096ef049c0948faa96bb033478f4b598a7a15d25a6c3ad037a1cf437b8b3e953f16bc54f4b4783d63f3c0774b45858e18ca59fc1e521092bae7b6863295b31a4c2f64abb86663d0a121c329048526e61f289b90ab7156c3584aada2b615d23d4c37d0f512a0e30084f48f5f014c01046418aca172454186408f530da456f43018d760c023b9c5c70d7615942f687a90f5e1dcc5564ab79f9e03b2558cea308ae3a82556c73708f92a9e2a18b770b7529e62aa85749497148c2ba489991320b1c15e8a68947f47f444982c7149523e647c82bd14f123861bc8369147d226647082bf11312a962b2864889a31dec2684a4f86f20df45274aa388b638d2541d1970bd92a0671b83f3194529fe71b8e4508b2355a50ec5950801284e16285c70bd927fe352869b0bf927f6352869b139e17f2326c6bb0c9927a635f862b83de18aa391c7370e45273e2b88573018d272e02685e50a6208b42a683f116b126860c181871a99267e7258e3d07da38da4cdc10f207d08fe0f7823e917733d445d48e38b26) (ReplayFast.packedGroup 6 0x4c010452d802614b21bac73d0e721cb439883748ff33bf47b6891518cd1fc615582970fc51fbe13b82791a611fae0f388f68fd30cfc3d58b8883a707440e946bd83d61af223ec38108f91f9622a883e8bdb17242f647dd8716406a3edc00b1e3d1f6635d8aa48fab032c5bf47958d7e1e523e8c2ab0ee11ef601b87fa8f6b07bc431479983d62d12279c4f31d89039604880e48f2b0ccc929477583ba21f23b8c59313c11d7e1998d648eaf0ca451b472f87e21d5a37fc3331de5112e305844a8dfb07743e846f5864a410a2bec1e10af91bce18f90cc8d8333dc1348ce68d7b0ad41d646998d924072337c369062e3942324c03121dd19066a182e71b6918ae5d983908a5740546e6452999d609946cb451f84c209dc67d44d58dfa1cec1d244bb890a0faa1bac37505fd127e35f8b46893b0e3c7cc448f83e613840d4447d8d720aec1d343d387a61d7c3b884110d2646f223dc555046e3e4221ac47f17f110362f885f918250ef622d84591d010eee29d85331b610ee61be89c2876f26847d34347829618f490b424d9ba23d5a0f4c6c31845062e0c58cbb07e23a2a0c5c3ef07da33020abc3f11cdd04b6362862a81cb0a2c6a940ab996a0fb465b402587de0fcc73d401f8e8a3ffc7be401987e6380a009c01300321ff2009c0e5109e007c0f4883d0d7a004c1dc83bd106604742498bc1054e207a00fc013107100761958ab280332ebc23d88271312004c072852b003e0ee41de848e8027007c00c801d00261fa405583b9077a00945e08baf08f620f4072851f104e20cc337881f0cb210342768631027a0c943fe81dd023a12f40b18157068e1bcc37a87290dfa0bfc0c582c906ce3e8c1b081cd09161aa425d8831019a206412386bf10922052055c3b9077a00945e08baf107a039405584e3106619bc40f87dd0faa1ff4276813d064a1f6408e8812815720ac00c801300f60eec5d7847b01ca007c28f83b7104e20cc3ee840d00d204b4055824d023a31e2055c01f002604b405543bb804a0ee41de8bc1175e11ec41e80e5003e006428f801d0026209c419866f103e1fa409e8325081a1ff41dd84bd0c9214a2206c70913110eee33784ed0032004c00f801d0fd2039441983b907760ef43fe812d02c6077408e8d8b081a361a012c83d004a192441888350fba10d42108819107620ac15c86bb0c81009601280e5093a20ca012c82b004a0f4c41a402588162ebc26a8845107a03941dc83bb077a3a9c2818ead106619bc25e849f08fa0092337c47b07760ef44138b1f106d1276765847b07760ef458f8826891f0b7c5e0848e88f714ac28f80e50c3a127426a847a893b20f423d883709da194424e847d0cde039441984bd0a5320ac3ee883302f6007c00c801d002601ec3f4812d023a240223ec01f0032007400983b9077a109c41d882b0d761f9429485650eea1cdc23e88351782207c3f486311e1a28e2337c49d081611ec012c83d01ca007c00c801d002620cc3ee87fd0fb2138c216802510560e3c40a832b0d7e0af45a380690fd1127641b865109da11ec41e83b9077a192441884350842206441d882b0fba172415c86bb0aca12743cc4649884620c2294c6bb07720ef43f28795093b18bc318866f106911ee24c80e5907a039423d83b9077a12745e0884f1b9e207a24ec49701cb0394246883488f703945d783b9077a1b044238bc110421fac192847b0a52213440d849d10061a6437c87bb0c92159441646998fd607741dc83bd1782208409e811b02ad1276410849d109613b4360852b003e0b7c4c488290ca20b2c34c872f132d11ee0f38325027a11ec39490ae88f71b0437981570dfe20a41b4847a8dff1bfc08d88028dff13941c687b48daf3dcc2fe414583de0cac0a244bb87720eec428449d89b212ea0afc1f1017223aa072c84f065a18bc5d786bf03ce494c23d836706f20da424e873d0f0a0eb40af80e50dfe1b5c3f782c510091bfe1bc83670f7a1ed440486ff102e0b1440347bd86d20de41b3881110160b0c2398cbe81cb2ebc35f832d24a618bc0f3847b093a1e140af873d075a0da41bc836701ca1b1c7b986d70f6a20442da85fd0ac24124784882500d21f6a3dac6c7003a004c32c816b0d0e11cc2da81af1dc6030236bc6c70fe240bc3fc449d865a47d223dc1e70d7e0cb45d4415f896a139426f8fa91005039623c8baf092e453c26a84df0a121afc196925303ce04fc31784ef076e0ee41dd847b213e0b3c78387bb0f6a1ef408c80610eea1d0c86083ad07520d9c1bc836901ca2014703880107e2335c1f7849d1d3d03960d5815f02d61b5c40880e5197f3e643ed4ca987da353a3eac1dd03ca1f525c4ccf9171131de6ef8da304da388261ec37d06563aea5d7c52b0a3e187a5c4cddf1b4609ac683491b86623aaa360c3b9077a18bc31886c081d71b94075484589de13b442248f39b46145c70a485181aa107a420c6b9168d17b636182b70bd9206e2e385c9108210d440d47d9819603243ec484f803e006400e80130fd1074e0e986b0907f00dc29d8baf171110fe27784ed087d203e29d8c3c8b4700a429c85a304011ffe29b87808ff714ec10047e58b92171c3ecc819086a20c2206c40d068d135626a84ba8faf0bb465446c190422f04423466f9782207a294c529109e1b0442845298d761af442644bb8776))) (q (q (ReplayFast.packedGroup 6 0x32846e083610beb3a2c1d1807f1906372c11d8e8e80ff095407c825f1c823a2c8ba908b0b1e003c00a809904ae2eb429e807f0bea16f25d6ce4104be3a2c8ba908b0132025400783a3175a09546e580fd194207646e08e7b055f0abc5434e7b87da39ec6e14e8b84aa037c12f8e41074608a413c8e8b1d36423488f8cc30a42146c74f83cd1d1a14ec2ba8425190e474c74a4e9f9c82097c74d911f0a360e8c13c8e8b211a330c11d8e9913ca0fcc7e08e8c9d3709dc13c8e410746097c6958361074609dc74582791a56097c720908b001e32846928c61047634a4747c3f313c93a2e12a80f904ee09e472083a304be34ac845858f001e005404c82571d1601fc74785f58bde17d2747c279074609dc695825f1c823a2c29e8be49d17097c7208279074609dc695908b001e09541148d290a6a3a2c90785e1084a321c6938b510f3a1d3c65090d51a493a2e1d1825504be3904845800f012a34a404c8b8101fa32840ec8d2507da349c73dc55f240121d679589e51a4e0fb46508d2484ab097c72083a31cf621d411d8e8f06c245d40488255223e320c44e8783079a17ec6e08aa507de3a2c6e14e8f84be0d8413c82771a56330c12f809104aa447c1b0889d0f060f342fd8e8d154a0fbc74a8e8b890a2fe21b0c5552116163c29e80150132095c2968ecd0cba0d8273dc25f1c823a0412f8e7b1c8239bc8ba4e7b84be390473d8e81807245a273dc25f0746390413c82771a5639be8c4908a9c830e8c7208e6f1b2e099c6e68e7b16b208ea73dce7b1cde0e8c6cb826501f233aa73dce6f0746365c1338dcd1c823a0473d823a9d0339bc1d18d9704ca26946754e6f8746098413c8dfb1cde2d662fb855516b139ee12f85f7113939be1d1851f1c8208ec02980f91ca31bac28f4e41874627b47208d9704ce37342fb83a304ca33ac1338dcd10ea372c4f28c2d1b820fcc8ca4e4193da0e8c13082791bf617dc13c83a304c237ec28f88751bf227946168df507e603e46474e07907e08626edcbb30181217e41f852c87470e8c42f4ce98a8617022fac5710a7a17d45a2852c925303e411d487584be0ec242fc85f04ea098c13e827b1b2a36fc8468ce88457042c010422990be0874114822b190627846e5485f9b6e098413c82771bde39b48468d1890a7217c090812310a5217e42f811b10e91ad62e386b48283247c48e8921124a05044944cf199e2376c6d74e0382ea12ba6f0c65b09553746087814c9b6b0a5c1aa829c8fbf1f7c7204d879d52361a6c5ce1d0306341a6c3d0a91c41359685f912a9a77043c0ec4bd3805e2f4a1fdc58107f534ce5bb82de895312a40e94d3186b6097267dc65702f133e65bf839a82e705cc0b7802099af0544114807299ab0c7c1998ad086bf458c1af4abba3563d1455d4cd383e22dca666c34f0f9d0ac629d82b0998f016c02b81d8998b0d640ec497592ea3acc4c84cc18266063c0ec447588ea438265fc03b0d61054e0f0832902a532ee5218cb7a42a2bda65ac0fb1011328e0ec88210d61242e7278e3b07e60fb4653890b1c8132466898d0b07e60fb462e890b1a19321630e8a4b0c0e18242f98c0f8bf60892525ca4b0c390176607805c8ab7303c2ad43d3981e0f4a206cc0f081931e66078cd298cf303c7ee4589981e1622252cc0f0949308e6078fe894e3303c5384c13981e417256acc0f15a92a3e6078a8e97ef303c6514bd1981e4512556cc0f15592ece6078d3a8c1f303c30749b9981e26e25d7cc0f190904ce607813281a3303c0684ba9981e456a5bfcc0f17ed2dde607902696e7303c8494809981e2022088cc0f02212d1660790289653303c78147cd981e1f323d9cc0f0f652ad66078f928f93303c3e44aa5981e3cf2358cc0f1e0115f66078ef8844b303c35841d9981e0762111c315044608bc11244d583c20dec26a857c953f303c0c78f009473303c02e83e8946f02747ed49fd8c1a2f424f0c053046e3f924e8c7110da62d42291c5230c45273e1428516934300347c6443d8ea61d9c21e499784da2e12472c32711c9245601d812a88a3114420449018a6600d41e348f783ce256244fc8db096e234a43ec863165e2c9425f89bc90c7218c4e184b71375218e25c84c516511476293851d0b7921460068b7281d70794075484f8196172c15a82a2909b0cb455a484b8a7e44ba3f5c13d0fd521262e481e880bb01748a44599904206a204ec09d0b320962423c16b071a3b8a422d117080e1654343483f981e3e3a0f6c1ed1e7d20f60de815a90770244898483988ce439a41bc65b02f11dde32d835b02f1023e0478776906b321c1fa43d38a5a1ecc2ba40eb819604fc03483d301d51bbe0f280690dde0c02232c38f035d010e021810d08ca04c22adc5570ab50636195818c8027004c44f483380262a7a418c0131bc1196e009865a8c6b004c31a482d80263af20bac01302e920ae0098ebe8f5f004c3d74829802627f2413c01316ed209600990469043004c822481f8026273a40dc0131921140600985009033004c4e848178026412a40ac0132275204e00990c68493004c1244811802642f2405c013218920260098f408bb7004c2ed48078026413a402c0131fe1200e0098fac9003004c7cf47c980261f223fec0131ebd1fee0098f50818f004c06341438026050a2dfc0130b7d189e00986268043) (ReplayFast.packedGroup 6 0x2fe402f882480df14a407d80f900fe034c06f808d055e08e41d0806f079a1b641028235101225cc2518db7190637346e0853719ad128e294808d047209f403780fb00fe034c15783a10db2081411a8359901236fc178897280df023411c806f1b9a372c2f28af680df14a407d807f011a0abc12f86d900de128c05a835889470e8406982051012080c1558091018a208441281d903562fe46e8841f09463dda037c52901f2023411c827d19160abc03f83a101f6034c36c8205101225cc0138ddd045a037c6438dd7009a01bc36e87511702010443b87811ba52e0604682af0a5201fc1d080fb01a62024048825f018a2f5c4108ee28beb005c3d7408d8a5201fc12f8b590bea00e407c918122d202348ab8f5922e517d62948c2d047201fc12f8b810ba6455c1bc8c831b82372c647802b0a6608b42fa80c1018600fc6508be4996b073c0e481aa9943097c03f83a10b1e0d822fac5e101be17d25f2cf3b1eb2073c0e490cb03552e06294807f04be45cc8ab8b81028e10cc21680c1018607cc2718f3b01b600fc1b78b7310fd2e067e98f1c9367121411249af87020dfc4d9452b833a06540ec42af84720abc295408f81f6023a403c0d3074202d40b5898916e6201c66385bf1ba125ce11c8d4304fa34fa2ddc2bf11ad016e048805b20d914a611c807f0742097c8ba85290b1e0d842dd47cd87e22c2a1acc2bf06b116ee12f823922ea14a42c78f1c86b30dfc4d7427586fe0e044b940138742150c00982670b7501e601c823700f108e63e6827904ea098411c8dfb00fe09dc695825f05520e8407d8359011f00fc04743599b020bcc1768e6d1cb20c0c30682dd05be0d6469d408f996a023c66347cd84f209d411c825f04ee34ac1308dfb00fe0aa41d080c3172a2e0402dc0910f9a065c02d88089703360417982ed1cda2f1c72c48b58de622d25a8ce9307e632f24f6cfd5110d21d684d825a86c3217c674423980fe0d8411c858f074221d442fc5b10d8e1034338885e90eb08e42a6c58f04be33a228fc2bd11090d8611c858f04be3c7213dc899091a10ca133c6791e3d08e6130827500fe3cec28f8239190e37dc13385f722cd099e2f08c2d1bea098e01b82210a9a0fb45f9423980fe097c11c908700fd08e67e9923d1f9901fe13d836100fe097c11c917504ce098c13e88751b3d099e1b0823922ea09ec03f825f1b9a099c43a8d96847308e42fb827a847308e413d836104be45d44f6826304fa39ec6cf49ed86c245d413d825f1b9a099c73d8d96847309ec03f89ed0472483c1b0853d17ca098c5c0908d185a31f45a883ef175a366a5f2c27b0a7a01fc4f68239241e0d846418b81211a30b45a883ef1b862eb62a9857497030d8413d853d04be2f94294479d857e48923c1c04122d109ee1bc836104f645d412f8dcd04ce365c88f851b1b961e74641878301be3f046e0802b191e272c9078c891b851e0e1b0827b22ea097c6e682671b2e447c28d879d0f06323c5d6479d86c209ec8ba879d04c609f46cf80f904be3a02537cb2900f51e761b0827b22ea03e41b0827b22ea097c6e682671d02365a157c26304fa367a13dc2af06c209ec8468c2d16a21e7406f8a6f04c6367463e8533045a0fcc015920f0bc210946438b0b1b3529be157836104f642346168b510f3a037c6e58c83191e14cc116802b241e17842fac425190e2c2c6e142af84f603e43ce427b8f3a0d8412f8a6f0a52422c0078cc319420abc13d8c5919da08b41f9920f0bc2109464385f519dd0abe6618b81055d330e12f83610a52422c03f82332135121e24383e697e714cc5f945298a52098c13d8ce48f3b1e0c1b0825f0f3a42346168b5118c2323c1318d9d07e631f2647cdcb07e6320a630d18923011e761b0825f14de1e745c0826304f6339462c908b07e6003c6508cec97030d8412f8ceb190609941f98d971b823c6c845479d86c2097c3ce836104be33ac1328e6f1b2d2d466e082631b3129be6e5827b19e51e76131827b1cde33922fac53316a246443ce436180fe097c13a826104f209dc1b085f51bf634ac43ad11f0a362f122fac36100fe08d41b083a38bee27b21b0c27504f217d474c8361074603e4661825f04c237ec88f851b1f823a341f980290a6a42dc06f920f0bc210946438b0b1d2917d6130827506c242346fc8c2d1bea0e8c07c8c8f07e614d41108a6f01be483c2f08425190e2c2c6fb43a386c209e4130827504be0e8c6fd8e99223e024428d8fc11d1a097c3c183f32302330a1d1c26104ea42346168df91bea1e0c1f683f31bee323c02a8e5086c30d8413a827704f234ac12f851f2116003c6508d251a5208842fa85e1084a21d463083f3074615346438d2690eb09d428f825f04f209dc695908b001e01fc1198874874714d41d1856c8beb09d413b82791a56097c28f908b001e32846928099012a163c5c0920f07da0fcc6938c6101fa076490085190b790d8613a827704f234ac12f851f2116003c6508d251a521e0c1f9836087471e743a790d486c34624630425596e6425a114c2150aba2dfc385407f874608a4720825501be3a2c03f8c8306c242346e685f5079a37047478425190e462c6e14e8f8bea0d84720825f1cf7447c28d85210ae917d6720825f06c2447c28d8e8b074617d45d6cfc11b810d867458e410746097c8ba908b001e)) (q (ReplayFast.packedGroup 6 0x16c12f839b11f20cea66bc25f00b6425c6508390999f17f4363839a99433164009805b04be08ec650830b07361c0c5bf4ca184323b842ae8cf8921b44544868964992b01741f54c8f998e084263ec0e506aa2eba63ac2772431318e0f881a88cff002c33b867f23d22eba62cc0130f3923e602d825f11f110f662c82c08033004c3c9843d04c2423400c4c59a23e0104628c51b1de123e633b867f11f12ebe41f8bae91f3002c185870304491b666918279240d0e5e07d80f303b101f6301918722de07c491c8521175d004e02d80130db2333c1cb8fc90bea01f401c8cf511f200ec7ac81c9039e3cec12f8c8f073523e63638c630cee2ad236cc397002631441cb801304be1b644458fcd03f6175c2de88f898a33f241ac839711f23cec6438c51185a099662c827704ca22d412983f118f923e61cb88f898c7174c1d085ab0d8e16c433b8b1f8b2a08922fac0150be927b648c811b12e1228e66b856398c6228c1f9856289cf02d4585427f9a7209fc13c8c74872f004c27380810552004c2738c95199e3ec41cb88890d8e1b2c1d0805b04be03f424b814b19420762444c33f0f563aa2273c013111227b222ec4e909ce117458f49ed84be27b2650c355072527b615d89ec91130e5c6678c951f621b1c02d825f01a645bc1cd439784be016c6678c951f621b1c1cb80912302222465086130336333c64a8fb10d960e841548dbb03b1328612f801323020e840698c8901f607641848143045e010421e89f89113004c6678c951f620cfc12f805b0d8e0e5c3658ce9045e32844444ce980263ec43d5833f0d960e8402d8367191203ec6638217045e14647e0843d236e27ea645cdbf191635ca672c497069e111a66cccc30449335e13b827f214a471c0414c9580b61a0c64a4ccf8026468a665c81d1d81324e1d08c92998718f424b4c958576325265ecab5045d3256009825f00b62ddc1cd839306ae051c3858cbd0026325265ec5d30742034c0f881d9198e085c18885f90449328612f82bd10aa223466c8882992b0af44434c93844a20fc2ca821698eb31d46764c639a5a34bc1f88c6298b741bc6cc425399de09946cd40d79e7610aa009c01304a6080c1038c692242097c7ac80d723023b945c44c5998b6098445a921318b1323e86581a898f71974296425380b6094c00986c70d063ec22fac00d0be931ce27b86390a59094e02d825f0726094c6398c69040e080c10291210dd633a46414c7599de0fb46794c7398d2080c103912118e603e46414c7380b6097c1c9825319d1317e46c885d0de622ca5f9c86323611986330852c905f04447c3439786aa064c1cb463b8ab60fa231bc6371b0a31ec1f78d888c6f18dc1f983ed18e918de63983f11b05165631d86370a591226240848903b20d541cc81791eee136425544b182ea12c211ccd47105d03162ca82248027080c0628bf30026317c10182391d511fbe3f7921c99170bb472a4c839dca3aa25f9c0f918d123e679d8c87058110f63c98279061d0afe21e87468027320c62f82050406081c63480130dd62fca009c25f0e06163c1548012818b097c47c82bf0189320e12f8703040e034c7e9801298bf08cc6344c519e76321c3c9826100312fce11c8b8897cb163c2964b9f89ee125a45acd9d04ca33ca15fc05b06ce0af415f88b49703122424b4b7786aa02647b44b5183b212240a64b45857627e2116c22d17e5272e09e8a4692e7207c3434809996239841f78e628c4f317c68d83ef1a39025604a80dc8b77073440c8ad48a53189c408809e8a3f1a8435785fc894716fc8a6430f9d6a3a7466583ed199d00665cf830f0032324a187c3ed07de3252157c5c10ca614b20c5c18b16a23a1a13ec2bd0b7509ee36387030bf908e615f8944818b0afc830408d80162ddc18785890a5901fe15e91b480f3024c20280c50a423d4c037c00b03b2050c5d7405b84be14a404682af00de1e0c11c807f07420aa402d8973094609ec6e68dc1006a09f42aa807919060fbc6e1843524023e146438dc71b8a102c22c878b0e8e1d4c6288dc90a56030a13ec23904be14a404682af00de1e0c13d8dc109462694647427b8946023412f807f074214a403782af0552016c4b982ab0f0608e413e8dd30a3e155403c8c8b07de375c21a8bf91bb2121422c827b0bf608940618597226e05ac5a2853f0a59147e11c808d04be14a4157806f0f06128c4d29204894701bc15e88bc86b30aec28f406f8a5203e403f80d3011a0abc04882390742097c0378c8906b2202413e8c830946370c1e683ef1b81202607c8c8b1702375c1e683ef1ba50d66046825f00fe0e8429480d3055e01bc04789731912109c07c80df04720d646418dcd1b86009c4e58dcb079a370429b8cd7236e2bd21acc08d04be01fc1d0852901a60abc037808f12e632242f080f901be08e413e8c8b1bae009c1ac880922b92c2e10b882102860762404c235231d0d666ee822d161614bc7e0887680df14a407d80f900fe034c04682af012208e41d0825f00de0d6464184a3079a37041f78dc323de017c6db880912e6054415f895a894703e464180fb1b96323c1f88dc11b860104251435980de14a407d80f900fe034c04682af012208e41d0825f04fa322c5c083cd1ba60fbc6eb91ef00be0d625c0c0f9191603ec6ee920507e201046eb84a3818a) (ReplayFast.packedGroup 6 0x416477091f11399085e00987e080f315c42b9808d00323f2412f85f7084a109c07980fb0be617ec24b8079042e01be0578193016a01ba03cc00b044a18d431e859b1c0e003403c4239802631da046c239011a17e421384250bee072c2f8823b093207dc24b8c87230e097c19d839b068e118c5e041f78cee20fc0fb42bb92be252409c894284fb2574596921116690236119808c84f3004c5e1908f16f5023607a80fd047217c42fc8427084a01d400c8fc904be321c00582790416125c171814b0c7a2fdc5e0808d03b208944018cd11032199213cc00b04323f8c7034239803222ea0fdc0131bbe38841398d0683ef2e7c40140e5806a34f200cc0190b1e097c87b8360803300648f280e501f208ec00c82030ae6039407c821b00263b947108da30a72326c06f8fc1191238543f691a91c2d039600c8203067600641018ee51b0d00662138019084a125c24c833b190e416206bc25701071ecc1c94019803224a404140c1825a2bd2041c019084e147c12f823b1b0e03d407e85bb03b2125c0a58ee48033006403fd25b1b0d006612f85710ae617ec301924921be0d543f780fb072e0c4463e4013810609f400c801280b702648e44013802601fc1a04013818201fc1a0805b0106004c03f808104be1c0c1d891572252035c11c80e50742222c69a8359226e0d3c0fb8f19092e1b2c5d48fc683ef01fc06b80830026158402d836704be1eac0fb806900da223444181e70641035e15e80830576215203fc07f010609f2060d25b1d5101fe0098235018201fc75482031dc9030603f825f0106035c365870322ae030410180c300b600340c9819b172a07ec772867e83f70e8407282a916a208920fbcc8104f232e206bc013046a01fc1018c8303f601fc04180d700b6064c04181f704be1c0c1d0801301ca0aa40ec8b81181d085e2b985710d46207c1cc407f810601fa0fdc25f0186020e04181fb2345020e00985f700260e8c2138fc9042e07ec02d825f1a6a020c444909b19ca096a146c447092d020e10b80130aaa07ec2bc8541010632241468b448747109c0fd876113de27ac91b805a842f085c0fd8340842f0e8c06983a103f6004c02d821703e202bc0c980b50aaa331c5854217874607ec12f801300b615ec1d08fc90ba603940488555212e085c2fd8225062234d48e483968747097c02d83a3033e332a1d1c3a303f6016c40e819303e21d8412f801303f6002c3fd823916521e7240ec81d0747004c0fd83a2903b097c84b81fb0ec2004c3ce87fb9a6a447a3cecdd50471198629f8675155919761b2865d0cc1187e29f8f1f0c3d0e663f78398891316242de41fb8912004c10381fb0db314fc2ba448983f61e7211cc6d90cfe054411c41fb80b607ec2448427092e1fde0058193015e02d42df83968913004c2fb8427092e004c12f8703084e12640fd881d0ae615c402d8391073a17ec21280fb01e612243f786a3170218d42cd839702ee3d523f7c39d044a2a9463d448981ca024424482248fc7166c31a42618d4609820fdc0130bee07ec1018235190507ee00981fb0bf6097c38181cb00b617dc67a8277044a109c24b863d0676320a146c7ef07de31d43f783ef0fee09e469b427f9cee32e41f78e7c83f708dc00940198bee004e12f80130fc60ec40fd80f9003107ee12f80190fc6426c00981fb19ea096428d8f2b13ca436413f41fb8fc6004c00c8f2b00b6426c14681fb13c90b8e78c82e28fc7004c03f801901f2097c3818c5900b61f8c36386830bf91f8e12f80130fc633d400c8c590a3e03f42dd8427092e03d40ec814b0676006462c80f501fa147c12f8cf5002616ec0ec814b19051f8e12f870300323164009805b0fc609dc8458b7721ee033c21385f9044a03f45c081d88fc7097c02d839b18b217e462c81f1084a097c381801900ee01d402d80f5084e125c00588170ff6076404f8b8118163ce41c941fb99ea006447e81fa887b014c70342c1815e209213bc597058109862cd859484a7198c90641fb83f610f41f6825304c209dc67f47718d8e17f233fc67f1be609846df467f84f24822307cf1f2111128e2428496870b046c1c2443d98b6098413b8cfc85830d5c12b42658c1e3e1a00cc013003201fa0fdc8b504c209dc680401983f600648b7896d18b2099421381f1084a004c02d825f19ea48e43b885210bfa016434e918712da19fa00cc01318b207ec13280af016a016c0c9851f072e0b04212825f13ca0064251843c858308ec56d833a84cb097c02d8c5903f6109416081cb0bf2461c4b680d11942004c8b780cf051a1f8c13289e48fc7004c02d81fb0582461c0e5896d01a231642fc842703e2109412f823b190e1f8c10c8fe3175d1f8e185867f892e485c24c848b08c7118c63142c198b207ec212805b015e02d40c982c1185a002c1cb80198026279425180188583016c0fd8193016a004c05781f104be002c079839700de2b6c33f870a83f73164009805b04be23e465e8ccf03f6173416087e304b2003c00a8ef11276228c4f242c184be016c62c8ccf0026492484b893b0582279265ec8f918b217c421385f90026016c1b3825f07360e444f586770b6216ac5bf8595067232f446f91b6994318ec7f183e88397072c0eb80fe91f3016c12f8cd711f20e4462c825f00b6333c2e6801319ea45ac65048f98476))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e43858fe71f923f4c12d8339092d0c8e0f8832301e63b42191c0ff03b202d441042c18736334c1c9414982920b0218ec21b22ba109c1918019063a0acc13d833f0b560e841b0431d884e006418e851b825a296219fc31d103a1b1451243238646006418e842714b225f47558a5e8647109c00c855d04360cfc191836703e20c7440382b3103a3f24069880d0932146c7d08c890436430c85a85a983e203e42fa8f83048206bc0e692168a37146428d8cc90b522dcc12d480d8e16203240eca251436247450f806d23e520360f88fc901a633242d48b731ed1201e18e8923025a290c0f38a3514ee01b409e905e8647109c00c8323063b0cbc18e891e8647201c00c8ebb0e7a1bdc49183231485201e4958a3514ee04f435c8ffb00da2922191c32314611fee1bd897a8fef07841d647e39e3e43923e6c12d14e91e86096892a8ec304dc09e8b73145a28ea315c6a50d0d180e8fc8a768abb1afc35c8a7a8a9b1e8479044e7a36e29d21d3c6bf074d0ec635187e286d713e452c435f8c560e6a198c4970c7a117a134c331065e24ba11fc00b107d08a649191c514b101e68db8a4880df156c64a401980f217dc273876100f20dac2d885ab0d8e08a411f801904be109c2f880fb00de3f2489b83b10cb20034649406f8be230b43638013211a21a41af82690a9a157441f8b7f0cae01ba2a6c6c705c6084a134c0130a9a09a46f183f3191915366d383f318fd139e03c85f70ec215321b5c0790bee08a403c80190026097c3b08c2d0c0643dc846809101a6153407d8c890e16219c4d7836b198e139a2a6c23f0a99180e3b0823f0032178406f8fc900260de44c886028ec303e4114c379045201e411f85f70a9b004c2f080df1912180a114c54d00f216c4363823f04de163c00c825f0be2014c3b08659192608a23b0d09b1ed1153603c823f0a9a09ba335c1ad035e00ec410454582ea12b225cc1cd013e050a13cc4b915e9088e11190b4847f109c12f807904f2151411f87cd0be201e41cf85f919b109e633582790ec200643f4c2230fc30d0485a466b84f21d8400c83670026109433587df990e219a3e9cf1f0c391f3600c87ab04f21d8406f8427067e004c70f8da3193600a485a849708f21cbc7748e168f7300d466d47ad957e2be4379894a8f3b174c43943a39c2a386470e8e091c361f946d1427981f201e42f880fd01ea01e42fc82790032426c3ce85190a360e8c3d68fc91fcd1eb612f805b1aa6076418882248f3b01e400c85f9084e09e412f823f044a1e745f484970c7a1fa23cec5ab0b2a2ad23b0c5f700f109b66f78db704da39b21a3c347092d0dae4d7816b06d51b063f788368d5b37cc1348e6c8cff0e6c71742178026085a33bc597044919ae27c89fa8ccb04b44fd45bb9f62239c2fe45799c26368c1418e20890f151c778446380ba121c0ec425998a209621d1c0191f210d461298a1c86730e7c0a5863d03b20d6c1124275873e052c6628f1884af2bd457d89a9098a09564f98af4841b24645058abb141d035e7168c9d07e6388a041c7b90cd501e60418fc904aa095c07980fb084e109400c835100261e3412f80788107095412b80d70032004c2f080df19120ce41a090c304be3224048851f01e603ec00c80130bc2037c1d182230106118c106857904ea02d40a18b728af3430c3638b7f1f62325a106c0910032097c86f9137041e08343d984e704e9020e048851f2186020c1aa83970286216c05a8cce8107020c89b433986720e8c11188de8747368c7108c9b1c2e387c85a85390745095612b8427084a006412a857906a316ec009878d092e0d040a58f19106a0d441cb4255803234d407980fb084e097c87c911f226e0954146ca71051909562aa8c650b52095210bc2171c75180e6d28e2d193a089c23145c180261f7c3e9821707de20322ddc01317862f841368ba68b27154431f45798f560cfc11c425781ae006412f81cb230e25b415e88bb04ae14842c98d35199e45bc06880d30429095e06b84270032125c12f88bb057a0d0412b8d87069e150678c8ee484af0e448b8825681af03f407a80f9084e006415e88bb01ae0e741aa81d9068215e46c340d781f222ec15e801904be1504861851f07261f1406b45799b761eaa2a0cd3510e90ec643f858f211a02442e088071f150e0610582e286d70e041b58ade811f344c68583ed1a1900661bc808f0762006406f85e10436004c64484639b4a38b464e8e250a6a0e8e01487cc811f08d41d8823b0bee0ec41d1823b079a109464380130436037c00c878d04be002c079808f06f236947098e2f1c4a32747118d4d0a7205441f78072876303e41d1c019057a09bc2c7827904be0d821cccdb11b520fb46d3435f80262f0c1348ba68503004c6d182691bbd09be009835f07320a041378d928733004c360427984be43dc13c435f80263f2a1acc0131c26341c1408da285c716ac2d880c7163d0af600987ad1b4a34241428e2e847f19dc2c585c080fb45c403e41f79ab232a46a8408d960e2b0c35689ac80f327fc03c869f0d8e333c1c98b7313360d7a03cc00b1c0e47c45d7406f95e62a1c57a823f15b9006604680191f92097c21380f301f601e42fc85f103ee1c2c037839a83ef002c0fb407980f21094643808d01f6109c00c8fc904be125c24c82bd0fee3d8a15ec6c70bfa) (ReplayFast.packedGroup 6 0x906206881a83c717cc2fd81d28397050c1894179852e0d3c14e40fb8c2e1b6c3e740ad8d7e1d5a046c27d236e1bfc4ac4019884a0064643824080fb0cac194896680330cec0f1817900fa16d416081cb1dca002c3638425190e125c12580b70172199c10d80190bc203ec07986b10476158440f85730be602b42ca83670afe02346dc827f0a7216843d187170f7a06cc6b6424b879a08ea0e5c2c10676078c03e81790b6a1b1c10d80190bc2072c4b68ee506ae15842b985f3103e089424b80ad090a16541b3838f0afe092c0468e07001a3bc4313827f1d6e36e2046d1b701190e06165816106e90d5e36385fd21862b141c042c181f2078c03a807d02f216d43638ee50886158440f85f3053a002c112836707160e3c31482c1081e0d5a221cfb11dc217f20bccee503c616a424b807d09fa02c405b85bf0932110c1e680b90ae615c43c784250bf617cc0798397190e2fdc296880b0432005c2dd8efd049e1ddc0bc8cd11eca12aa2ddc5710ae617cc64383cd0f1e125c2df85fb17ee14b488885bb1eaa05dc1ca45bb87621b042cd444380fa02dc05885730ae216b41478fc9103616fc31a84432236122a1abceeb06ad16a60f1833b125213f62018ee509f91576318818c89fb01f414e8367236e0b0215dc2bb12b9117618b83291281078e8ae807d03c616d436385ba8703125c858849883c745740f1411382260762125c07d04963f221a3d1b714150c8e0b7839683c70c8c07c807d0172028419d8223141627b450881e312e10c8e03e8381053a0c8c03e838907020d1c212833b04460a5c77e845d1fb625c45058a111e2a28221c0c5f90be20c8c1ce860e868f01f41918f5b21a10c8e19d807d070202e423d87ab04460d1c19144f786fa28421c0c4f708f60cec03e829d04460d9c1c044f780fa16b423d833b04460e041b389a705262abc0af80cf04b911ee7c8843d8a323ed21c0c7ab236e0c8a1abcb2d1f1246da1a3c9a7236d0cc657c8add15f604e455f432393e2286450b813913ed0c860b78804863b002c60942e383e21662160cacd12b21bcc5964175982200547704171896a218c0b88174853f026412e417589f605d2107c111184505d639a84c10986270a03ec0190c0605d403e86c7053e083c1cf84270be6330c146c81f0449083e0ba829f0ac201f400c84270bee248c40f81e7015a0d9c27391b7064228d2056c6c7015905d603e86c702ea0a7c213820f0bfa082449d8241892e416424c420f8be20e020bac07d0d8e05d421382410742174c7d88207041e125a120c07d0032109c18e86c72236002c12089ff087a0d5a120c15b00f9083e2d886c71006031c27b4175841e0064213833082b7002c2d5885e80fb05d4107801900fa474410188dc80fb05d41078019048205d40ad8561084e174c7e4820f003211ec4918331040a125c03e82e3058226120adc175041e00640ad82418406276a0adc17501a6109c107801909320cc4102824102b60d1a120c28d047501f606983a103e201f48ab882482b7079c2ae806101fa03e403b815b0646208453a8a3504820d9c37943478032248a198c91113c6277c6e789d4863b24843f48a4882eb109c00c86030032296400c892303ce05d414f85730aaa17ec2f98561236e0c7477586290fde4612191c331236d05d600c89230b5205d400c84270f3a1e1452c8019041e109421389db0412321c00591b7025a0d9c27e9185067e3b241a3830d064505d600c84271246002c10780f901fa03d44ed85a902e91e16146820f0032276c3c2823a8fd329346e78a2e8f0b0064107842723a2276c00587848f3b109c14680190f3a08ec14f479d8e16002c7f386030f0b03d407c80fd02e91d861f68e828c07248c2d4c33314b905d60ba8a588adf03f407a81d886631d84803428d8b5215bc363829f046a08cc2128c87084e0c5400c84fd06760c24198828c8b5315bc14f85f106760e06363800b0701165663982248adf0a7c11a8233084a321c213831500320cec1848303148629648db836708060cc427e833f1d924612198c33110cd100e00585f90be2183a1abd0c30bfa13f46b1845f10cd0ce690d8c3c858346ac8e0878482eb0c7435f892300ee01d403090991f7a04dc08c81d9058220ac40c8175230a2fca19ac37d0add0c7653d837d09cd0a7e107801913b5056e0ad813d146a25dc51d415b82b61bdc39e855d053e180c1d442e394ea28d430186f285671b1c343418b8f2618dc17a818a851b04b452442698136100a107c21b04d2083c2f987e8841f086c8ae820e8453331c10a420f884e08a4363831d073e00642fe82e3041e0cd2134c42704361e74212821b063a08a484d86c704d217f469a89e11f92330c5bf825a84d3086c64385b10b5616545bf849706820fd2114c427003209a411485d3056508a610d82291a6a109c18e839f067203cc07d85a91f920a3489b4339884e0d5c00c85a901a645bc19c45a9803216a23f0c0af016a00821abc229063a0e7c10d801913c23f2421385fb01f2426c69a8f311986096c01d822506720d6c1ab917e8b53109c19aca5d12460cd4159ca5d14b2288415989e88673297452c8a5f123625f2114c21b0452006413487e08453109c19c90c304361094643801904520d9c24c85a9067f25f41c18a5e845309a411443398436426c07a80fd063a)) (q (ReplayFast.packedGroup 6 0x28d40c3818519bd03de8e880f700260eda010c129024e008251acd6b1cd2060c68c40a98152296a222c58f088a404a3e4c00b0f911a8e0968b4a8d3b1a743514a2d80623f124a3c9470445289608782da813f05a404f42dd85ba0e7c1838588943b236c1638b32943731b46ac83f11aa109261028248833306640c88b28943304ec20f4a179d223a5c1f68e88942b00449174a13917a0b1c57b42bf8906120415f4a119636254c3798ac694130e7416d49fb901e38e20d3ca8f034d1aae33c86aa916b22d468549f78846321a191c39d064527ce4d3911a93e30f7c24b49ef87da32b24f6ca811c9527ae3388679155904e65718139165d2796129827c906f20dc42f49d583ea23aa4bbc9e514fd20de4ea86c90b5e16dc338833b047e20dc2cd8ac512ed279622b8aa293c700ac01a8c6a93c347941a04825825220924efc0bb0041275e17588831b4127564ea885e82133b04084893c93ab0d044ea84988b23164431141098212041c1cb49d58b5e0cec4e7c20b0b3526be54d82b7165526b6185833a870b331c1848384934f3cec643499b89ca11924cbc1cf0392069a4c8c09717c522b600588ac8bbf177c11248ad8b1222b411249858c622e0a4bbc977092925ee11f883292ef150c5e0860b220220cc2d7855904e925c600790ea8bbf08fc2ef4577975215da1b6c9a906da2b7230ad0751dce1854848496d82da12b2355c6190ce2156c41946a38d461aa4355859484af0e0c12b4967832e376a109c19d032a319a108c213047e196400582130422323c11f8015002e33ea4a0c32b062e2b5a497c6c711b924b67fa8b2e9257384c65880e91a3124a67108e151b46273c683491f88e6439248dc41b147109861308fc692271b1c4b9491194ba225400e8a5482af042c5e840ab87ca0f9c2908bb6804b055c01280aa91f3004c53648ed89021292473c8bd056a2a1a116c3f30459237e00c88dda2da17f245cc0c51e8d103e00c840e916b344c1f98c5c9147067c7f74677a1f219dc89b489b825a226a0abce7502ae32ca25cc1d5097118e613386710ab6200a138c4f913bd09b631c827104d9166e30c861b0a5902fe5d980be84a302fc04982510b35209609382488f0f1e1c100481d8d02051a140c2811c2519be4ea866f13ad1c7600c842a857f0afc0ec46df975214b2356cca718fe0a1462e427184e20a0c6ca46398d5a36fa30bc013174915e60f386328a77450c11244e9821e0b8226cc0130af112a69058a0c88d711ac274447b86d20df4574438395f60e0c4d443f5942a285a1dcc37d16390cde0918121120d0ab61bd83b884eb19e433888368003020407c800084c319d45d4411f8336064c0ec41138d520982087c10f0225040e244814681f70c2465140018a7612a438e857b020602040008f2b092a0d0407d4103866e020445c81030e3a21ec08f40fb9e320e7c0a580fb178105de40a841e823f240c39a82ad048e0b6c3c28860800305dc1a084530e3a040c040850310f615ec06f80130f0a20747418d211ae236f473a81831d8e000436f811f0e960f1a0bbcf2b01020d0424b817704ea1c7421483f521a23cec5ad8f9117be18e466884d9249a122a1fac3411e5602040bb849708f609d607e80f5073e3c640a58bc104ea185c2b791ff052505de1a08177010109d613a83f482ef1c74081892d0e063f3424b80fd01ea3cac214841f104a2f7c13a8cd10cc605dc2578ab509b21b32430cd711b7a0bb47294855802608847e84103a136040a41fc0c508011f0e3c28e1e8207040c29dc03b1e6112a601e8f30867b353c22a8d54857f12a410740fb81f615ba081c10320b6040c38e857b0102037c24c8503067a1e1471c8d591c96116c15f433d8a86188c30687850dfd040e86d810311723b6419e887b10e5040e229871d0af6020406f846b02061e1415fc8770f1e38e468990a51ab2392c1e390670f85040e230846b0f1e114c38e857b010220fc3c28e391a2636c46ac8e431c96391c29d83c702060afa41fc83f1da621545f147858f0a21845068565141d2236062840691070bd444146358c6a377a444c8bb069e0af2441c2ed1c150876009821d0a2d220617982e71b4121d64a6811b135521ce6d18d4b05da38222c8ca411e3d03162c880c490d3160c6c947ab84be1eaa431c7031f9a24b23c7c78f006a00c466e485f83f2244a42dc10d122905e60bc8c32900f00dc40348558846473a41fc413224645e241bc39f163d20d63818fcc904b3cec7bb8b5a8f1b00dc3c6481d92b60b1448c480d91da22023dcc0310f71201e017803319c51fa602a893a8fcf29744918abb14b11eae04e88ba8f4727e41628af68f3b0b14595478f9a1600b46a7478d8062339a3c2c9f915f2159c57b47779cc639ac1f68e608913150c33c84888eaf146471a42ada1a6014c86880d305591cd6009919e8e3b006404046ff9ab236c41768e0e8db7004c7cd46c180261f9a19fc379067d193e29c8996884b1b0c212463580623c4a313c0130f190a2600982888b7700ac32745a983ce438a2d0c019085113f600c9160803f0ad400f44ab873e29c2221c2730e39109e1428eb6884b15a4509440f9f563f821c2c0dd03b10d5e6d38e3b050a342a160c0131a7a356c1428cdc84ff353c6d382ed1c190066213801884fb2bec57c89a912962bcc125c1dd0709) (ReplayFast.packedGroup 6 0x40e431588b91da20a6477b88f8810f00bc27a847300b20e3c38188f91e763bdc04b8408805f1b247768f49071e1c0c086847300b21b2432b8a83090223b441c851f1545008e23981190d92138c27d866702f6021c7768601021a182c23f849b1e92067c31188390262457c45d852f10ce008c068802f07861dec266408780b21b2427184f5010e067c3f5408789ea016428486c909c6021c0d686a1207205a4446408789ea11cc02c811909c613ec33380870776165c82984210801021e45d817b01a200bc3c680fb09a100be45d8d0b1c76378c6d38b85010e00bc87840fb917611546d68d0f1bce3924067864e81a305ec71b8e4d1bd22f5c37d40cfa06a1922059ce211a0e18d470a405980b202cc2db85af01a21b2409387c90016005c086810701f502ce02c80d10166063c01f80cf071e142436484e318521a84343903908e614643f18f1f0cb23cb40e58157198e449a0abc05908e6034405c8a1522bd034602c838f053a01641c785b70b5e13742718509035a3bb40e88ed70d920344006812901f7125434e848b127614ea068c059071e138c28481ad02ce40ca067c38f0a121b2427180cf035a00fc59786a10d0e11cc8298659026215f414a82a905a1033e1c7818f165e0a7202cc4dd0d92055c136841d033e0644211850906760e7c1a0801900b2033c0688077025223ac2c840cf88e625c202cc33b073e0d0402c80d1002a033c07d4059873e004403b812901fe1254611805881a30e7c816814303b20344010849500b3146402c8bc0883b107401f80af06760e7c0a18a4a883b108c28484e3035a3b44206c81f09f909b613681570676052c239849484db11cc005851904da29ec206880284db055c4b8826d20a6096c28c8c3909ba3bb4367865100160c5408c85090d9212542d881910cea0cec0ec8447083a0e122d8c4e32072020c2458a431246225452e83e911d2108437c8a5b0f762b5a20ecf3b083a260a136c39d12ce1c120abc26d0032055c2d885f10a121b24271865108e61a0c33881b103a606b2328c473151d09b60ab847314f507b6005858882af137408c815706ce067c0f6848d24b6361c52e8a5517a2248a0f6c19f071a0d9c08c897124b605940fd905304b5059692d8a5d1246295c51e86bf03ce13b40b2865103da0ea42d48bab14621ce40de862920d5055e1e784dd0d92138c343862b0d4211cc77686590caa055c24a8f1912e23b9412d8b1504da469a0a4c50909c640e4350848b02923b5a244c6a90d5e12243154be9990e2f02267ce0b1c4e388c71484cf1c552f8e017910f1695134626883c697c3086c000822297af192481a8b8497a304fc35f85a884d33d5413481a89787461c40fc817000117be0098a4284cf1b1c29f86710b5617bc13386de8fa714fc112881f0fa52ede79b90bf20f92c567328e671cd22c54730471d858e2d32214c71d08511e661638ac30f312ea6162832f07592e0e0f3862f06662e0a377c0c90b920ae43774b4d83ca01a435f8333169a2d1a5d3c58d1e392e9603a8000949703cc0e283968f73201c3dc44b3856e12cc2f648f783de23da3b2ce15101e368a34fc53f149518ae34f862a8b231d942c84b9f8be61f8a5bfc01922d92dee2a98f4296ef11541584b51844a0c1c63c4b4b805e08023e0c0290f812d165fc8b5a9677140c38e8bd6965f16d441b4b1f8306267a06ec04f01b912ee4288543085a051c3ab8489233a12ec20f49db9c1e32641138da0895312a44ed4983844a0c2c70343458032260c08d834494fb1a4c775491796320adc54a47d1922e29f213bc2770fa20892585c2b715412c1636185a8946f28dc1294ae9966a167c5984ae392fa294c25e8a5695bf006492349838026260a417c483105d0d1600980190689199600991d514b516160628f9c8317004c0c585848acf0a148f043f58ace0fd43324a25869e289256cd2391f9e2b5242cc53910b2264a2adccbb1c5d0fae2ad83ea8b2f3d74872434790f60d1a04cc09903a6165c69843f58ace0fd22d0c0d50b4126364df82b713192b5e2b2864690c700644314ac59dbe3c624c1d1d7130519de7148e2b1c462c5471343f78ea60fda1adc1d306b619da3fdce73077a35ba291c09b0809146628c85228d47195c6f84409a0a61022350c6a120c511461bc87fa87ff24ec433427987fe14b212ac255135209e45794115822a1142253c0190d45114604d84a708a1159e09685669587159456c46a3a0f203fa2b3c56715861a8a2b3c56b0ace2c121fac12d07e92b0e2b48b06957749541d2424f849e0a5255acf0b11a90eee1dd8da70a6a38e2174c2e91a9129ee2a18a7a954b1d5c31f848895471c0c44e83a104492a7e1cf830b09112a3e5ca8a70910735344418da495032d747be88cc941328246994967818600fc4b34a7b8a3a188a44bc0c9019a225a458c8b122490b6616c88d494ef115c73848b1858e22c253ac4eb09de13c459d4a71807e04c2536c23f04310bae7048e1305d6352a524c95b14830b1c42e489f913e2352093c1270f9102561548094947731c46bf82271a7d28b65168fb292f71864338867912f50d5e0098356838b07440e246178d72185a294c0770a510ec635483b08cc319f43304a39807e3302422c53f190907160e28a9e8fd7024c422433986560ce2116c31f0fd5061e015822c830b))) (q (q (ReplayFast.packedGroup 6 0x18541ae42af8882134c85f429b86f60da44d14299814208f414d421390a2084c061426d8b160aba134c535044e3ca41f889d084bb14d44e881b2838b2684027800d038a065c594422983062f8a0e9c19b1236047a0e8c59507d5072e239915e836f005c497843280b306dc05c818b002e016421941b783162f620d5c019163106860448eff206a40820cec6551ff906561958329127d06460008be1115223ca0c5c191031626940c88017031646fc01d899b093106460c8818b071e205c3408e7e832300040c5c5b5002e10cc00b81f10172129a0b2c5db1821055e00b849880df005c03781f10172428c253406f80de053600b843281bb19ec3398f1f0dbd01be00c8017085601bc06e84e50ba2043636380eb80161f8a06ec5d10b6a1b1c0db838f0d0e119429f80c70fd6154c65a841e80df01bc0d085b517b101be1c786c70b6a055a02cc38f00b21abc2e9862b0b9e01bc14e819d032a08a2037c38f0b9a18ac27285d10ba6006414a829d179e09740ce819513121834872823b01ba12ac4e640598d8e0e3c02c85fd12e6002c2728b9e80b345743b8402f90ae326a011c069110d005e01780590032062c42880eb092a138c2848023002e0434210851920a60fa47a584dd10f22f0410c402f81d6016424a84e30a12008c00c818b002e04340378421005e06bc0d4844903a205b456a8879029a2fa419d414da4b60d9c0fd892314a604840b240eb89c61424011805903160434037802f0d9212342808619032203ac0d781a9089219d40e88ad503a606ac2c985fc81d7016400c848d24b604340c588f9029a0f240378421005e028442890df0dd603ac1f385c083570164210802309c6142423084f504d2186c01785010d92044c112820b018d064602c861b005e14043648fa10bf9062e086802f0046142436484e3071e30a40d590390133026414a415792e64572086c0590d9200bc0ab8829021905de29c878681d7290c528889514aa03ac491415780b2174c01786c9029345742fe410d89e6174c1d08f1f040617f45cf8087891a164a00bc011002e2e542cc406f805e1b24271805b8cb243ea02cc3c90046138c284806f0352059c0b681d1035e119408684230d92016c24690531daa19d404380591139021e33a887900b221ac4bb815712a5016e01184e30a1201bc0d4810d0d920524229925b00b6148429385d50caa074c043863e829b22f45788ab315f1021e01184e30a1201bc0d481cf08ca0434211802f02f62fe4185841f010e3cec44e80b280b7114c01184e30a1201bc0d481af08ca1c140868423005e05ec02d8ed5168a2274059833b139e0d020a4c02309c601bc0d784650e0a0434211802f20a6052402d88ba80df043401780230a121b24271800b00de06dc1c78c29017606ac34387eb039e208432a841f07c60f842cd849480df00bc271806f0c561b2401185090356043475287eb039e107c0a6848d17f10536271802f00de18ac08680230d9214240d5903906b63cec0868423172a008c0378ea509c61b2401786870ca6113c3f583c90046142427181ab02d63a9408684230299055e58c8aef152a2c6c37788ce829b2274435867712ee2382037c10d08462e541e48023071a064c61981770cc201bc3818415083217542ec84dd0b3621e44338495244e2f040c8406f821a108c330819302ee2e541c68c330cea21441e4802f00461424364822500de055c0c584610c3613d40e58f61023e0c440a641cb96b6227486f8867022611740c8c33b10e5062e33a86c9044a12540abc6c90a12064c33a806f0cc205dc1b383c909022f0419d8ee5004a1eb2037c48500dd04361e4810c80b7008c28484e3071e44dc02d4149912a296c163891082830da4570410d885a008c28484e3021a06ac0b581cf0d9200bc81c862b06de06bc24e835b1dee055c64391390626189c0a481410652199417541498046142427181ab039e00bc31586a10d92123415f814882af138c01181af0a1206ac0b387e102630cec1048340821b10b4098810d0326002c1cb830906750436011850909c604340d44131804614242718157026206a20abc193001605dc0ab8661044608ec4fc415780461424271925b02ae06a40058c8702ee198401241778a1200e407c8a6e82af064c098c42d021b073c206405b80b606a207dc7b9078d00be34180230a12138c0d581d1021a00bc2d58360805f138c01181af026230b40868509035605ac43f84891f9a059c3f087570a3a05a48c081d1039e03ec01786c90cce05ec2a186710aea188c246846113722a94274818b04122a7c5f08867099e27641b889f4826303ec216410d89c6008c07d8f990b6a10b207dc02f09ba008c28484e30d0606bc1b781ab039e07440b380fb0b6e02ec410810d0d5618640bb410d90f2017c20f86a9115d03ee011850909c61a0c0d581d1039e06bc2118421005e12ea02ccb5b0bba26cc5fc402f80461424271858d1daa06a45c381aa80470164011858d08e614240178991080a003c18e402f80b2008c2c68ed50a12138c210802f0a3a0e3c0d68ea1222d00be02c841700160164011858d1daa11cc28481d9105e13d44b88406804701641e7802f010e008c068838f01720a62068c019106a1992017c059005e021e3648bdf1e9206dc1c68f76805f016436484e3004600bc27a80870d42) (ReplayFast.packedGroup 6 0x2cc206ec48d140d02b60bd811b066e254a032c0dd167a1afc0fe81e7015a0a3403291cd122d019606e80ad051a01940fe88b1167a1994132818d0f2a2632056c06501ba2cf40fe83331162199413280ad122e12344d78a27131a063605c81f1071e139427981ac815b07f40f380dd167a1afc056818d0c6204f48d640ad80ca03744588665015a13d44c6418d81ba1f42056c00b00ca037413280f10c7a02b426184bd135e1b24112865704d1019603280dd16162cca056c0dd167a02b40fe406581ba01944d78b3d228e07f2032c0dd167a07f40f38065051a18bc0c6428d96460adc54b406581ba2cf40fe847900ca2634421848d122d019606e8b3d11620e740fe81e70666108c06f866504ca086c1be8335109a42540c685e50e761a3c3498a9d16261e5c7ba80cd096a019408c858484d32c9c15b8a9883fb495c06ec019051e03740f3801903fa23e4146859d0b6a0cd4134428d803207f419988f904ca03c4861844102b20b648fd826881bb006414781fd11f209940788561051a213413486c701b90a3600c828f03fa1584146884d04d10a361328561003223e4078815900de18a414d828c856b16d48618158851f24d415a885c851b1d7c0fe4159801616d4363828d0bf9019639e87410dee1edc39b81590c8e1044032872e84cb103c4814263857a0edc1f140ab882602aa0e8c00b08fe112a0c3d12b143105c616188bc81d3060c24e40d181a20f246ba40d19a7e35340b88d7f01d231c40688d810026179411082630f7a35dc389855f09121e7c2be8d7882e303a48518c7081d334fc07480131a9903a60748d7f07e6018451d851681d303a46a68013043e145c1f7853f175a35da074c00b01a236046a68013043e1ef4389879f0bc2203c2d284530cce2112054c013015103465a78d4d02e230b4670818703a235fc87f8c7101d217dc21984d101a107460b888fd03a230b46708d4d002631c40748bbd1af234fc5e990e91fbd07466168ce11a9a004c6bb88fd18e203a47998d3e830f05c46168ce11a9a23f463880e9030e03460098895097603420c3cc711a9a34fc10f8ce101d21344443818711622d6463441879a7e31c46a680130bee10846bf8f330bad05c66a680131aea16c400c81710bee10846bf818707e60fb46388d771e56300410d847f0b1234fa0c3cd4d002622f416185171a7d05c62d885e11aea35342fb8d7f02e235dc1318d3e82e316c42628429081617dc6bf85b50bc235d46be8d4d082635e40b88c7107e63e540c38af515f61d1c28884b707ed05c600585b1098a10a420d84130bf217c42d985ad0b6a00646ba8d7d1e56015410d81d1051e196c1ef83610812114c22a817104ca35ea204cd4d0026203c69f43618dd606ba147c21b0b6a00646be8d4d002621f444f81af051e3d6469f840906c20b62262c00b0b6235d46be8d4d00261c0c2ed85ef0bee35fc52c842907e60fb46388d77082614643858a5f221212dc2628a5712da25f22f7c5ef1a99176e6a68013148616c46ba85f7084235fc1f685d7990e35da2e0c703147e3f341ce45b19a9a16c42e0824d1162080c1198ee51ad517066a684bb01f20a4c06845b198e235d46a685c10976034441b8d6b0b62489a2e0cd4d142616c61f98b591afd0b6e00582da86c7046c2d84321848e3bdc10286a50b720c841b145bb83ca2bac59f45b9848e0a4a2d8c3291ad5166671b85371c99165e29c85351c9d16565bf8432819f14dc13980cf0c49164623f879a8b171b0c3fb406b843601aa2c4cd751afa35ec22a880e8b0b02e42798c6280d73074035806d10b911ae2fd85f30c3d10760f08b78873f0e7c31e87b2834b140c0d2846a860b14b406385890d0d0b6e07c841c838b03e40e241c7839a071c0ea810f060a3dec16d446b8d0a11aa0e2c1c520f516060058a3887f714e41fd41c5801607122bec5371e4515360f38ba883af075c2c2453b8016259a155c5f7122505d61df87b8812b0aac0ba405780ae0252293c83b0977006425d4385873e0e12128c2510185148610d894684c319f41304325864a25fa16ec52705b9042600581088a3f0d9c4eb45198d8e18e213ac54304e913d605c838f09a113ce40b918689a3006414e84bb05250e7656f88e6849f16d426840dd8ae616d41ce838b12e6093c06e44e3a2aa230a268c06f099f1b1c46f44cd8d8e186441640bf807e067c05f43f587ea387a0c2ca79047506060c28a351a3e06046b744bb8b1e150c2dc85430b1e19e425d852d0b361f6c47184bf8846126225dc6790ce208fa0a9c1e706f623d40a944ab8d7e1b14583417182e224b2250c6c30d722cca24ec02d07861d443788a2d0012049224dd10b0942149c7b0844f22a60442244c41322f10c6e1f98533063511b607c89a487f702244c983fb0b020a145f184bf10b10c6e35380050b750b3e29b854c84d3102446d4201844e013401487c10402363418d826903ca1c3c35d82cf1ac1119610d800088bb00e491044418d961b5a215c0c31a1110763758b6d009e0144295440d985e2bb2204c2b515410fae0e781c903510f8e0d7897c879f11cc24c83c7825e005c31043a18c1620ba1b8cbf910cd06762eb819c86d311b472243618982203a1aec00b0add0d6e0098cf11a220a1472643118a86099c4f54309969214fc305880085d70df457d42bf82d6)) (q (ReplayFast.packedGroup 6 0x36e1238feb0d4a081417d82c906ca20640b78805230d02a6043802500ca0d9c094829a813f02a40328025010e070c333809f01b30a6c00c8907137e268c0f3832901c502a6032802504060194012808703862af40b4899c810f021c0a480a90cce027a054c08701b602a406c8149055a1284524811b027a16a2054c0871492021c0a488d701b622cc156811b027a2c12043c02500ca080c00580650ba6009405486cb026e0ad40ac87e31e3e021a09bc33b026e02a42108ee503ba0a6c0af8c870f5a0e543bb415f826e02a421081dd0bee47647ec8ee505362db41ca8809066104de01280a902be077419d813682bf15cc2d98440826f43647e0823b0bee3f62054c13703ba0a6c032802503fa002c2e986c7056a15cc78f80a9085104de0128065040607740af8907128604dc4a4415f9dca057c11786cb00ca077414d91410d7e42cc39e873b0f6e1e5c12186470de6158455e899d15a63ec42ce83768487019401285d3056a05642b086291895057e0ee8ae71382257406d815f15a108be0ee829b004a01941178b2d04063b948d8422f83ba0a6c0128065045e25643798203159908be0ee829b24b646da0fecee5228241fc8598c5f0e7a1d0437b87892176256456686f515e907760128065048e081c10185d30f8e073c79d84290d9607747d88573052e19745b58a0883bb16b42d985d3048e1f1c0e782070a5a1fbc308865c831b270c04fc06503ba07f40c687dd0ba6027c41b82d6831b07f40ee925b031a0094032829b15ce22dc0f086bf21660b1c39e8ae50f6e174c15a81590ac218a432141fd83ba496c0c6802500ca00640e1829b15ce2b940f090b30e7a1edc56b8adc83bb0ab459a8065004a080c56986f312bd070e1c58128831b04dc0b4c37302c2496c0b181dd0236036c56886bf216645f439e80a10dee05a445988e9157d05a635f80650486289c03089d51599058e01280650406250a09bc1e1062e05841b98163059605a409b873882d30dcc0af90b312b9058e165872b0e521ccc39c834b0d120ea20afc2cb06e605840ee811b027a0c640af82ff0d1e42020afc3730e561c9489e41378e620d2c34782fc8253034c19040db804a080c032408d8016019404f80d3004a023400b84a101b62abc80b8061102e15bc09b8203002e11ec92d8ffb0575036e01280650026296c4918a5d1486159410187bf1461023604f802500ca023410180da811b002c03280d3004a0164557901700c2205c2b7813724b611ec04640db8026248c5188a591b9e297206cc2c7159d02a606d880a813f0094032820301b20d9c524809f025202a446b88b3116e079c071c15f12dd02a605480e300b22874094809f149207941638acf15ca433c0afc2cb0e7a1cb417d40e38252027c06c83671492052408d815f058e2b3c572813d02c20b2c07183750d1a29ca0afc1492282027c06c83671492235c0b188b3116e0e044b7412981520194123815e81b300940328203013e292406c8149023605a40548065058e0dec567836317f604f449e80e30b722b9206cca49065202a402c8169058e0364250812900c2009403291db23b90366054805902d204a4012806508f6091c80b8203057e0364375899682d302a40b4837d06f6236c02c887082d329240b1816900c20ca417c88d682c70094032813d02c505a6524832911ae1b0c054802102920dec53983630e7224f43988293004a019411e8247116e05841a482cb02c7080c459412980420524524832906f604a41b1893d125504a6010814906f6292419482c70236450401280650252091c572816104062b3c09e82cb01c60dd434683a8825300840a4837b14920ca4163811b228200940328f3b04062c4c56784f1019604f40718ae5071612840948a73025e1d040e1842f02c62c9c12984d3176d057e8438064825329240108149023604a20a4c9bf058e21c2094c02500ca080c04f80210942292409488b3139621c2094cc6f149201a4509402180b21884032815f029210cc005805900ca057c0a48025040604a41c482bb06ce317c04f802103e6284c21680691e76036c6378a250fae3202094c06502be05240128203040a008402c812903e613847cb903b13be06ba094c00b013e0194366842f08623cec123847b18f22a12010c14900420164310409f928a0ca45204021804a01941028827104a008409481270d4a17744718169013e1fe426d902d095d0526005806502921b2c2e98059004a3c7c103881b1f7e3ec20a4c06502e2009411d8065055200942e98573101617ec3ed40dd8a06285a012c87b029200940fe80dd236d05c679d842881bb03740a4873481bb0004012814900ca10a421980d51e762abc123829a804b0d040a48065049a1cd406981f5000221ec07f8aaf016e02c43c2857b0f460374735829b048e269c0128c2d222103760a48341049a01940fa87a3031a15ec3c280010846034c07f887b0e6a0a2c148822f134e3a145068919140600942f388ff01ba40120a4c14908520064132817102923fdc36d818d10f6093c00c8ff90ad60ce2127c0651e76091c00c8ff7049e0a6c8db426582920d1c00c86db029201942e984f70fba093c14d4149801601942e980190db6052436585b50c1d052603286cb0ba605220c4c11b031107f63ce8a0a831b283c0c682c311b106365078019058a) (ReplayFast.packedGroup 6 0xfe43a98747018a0c7c22981e3173a11545cd8155174214cc7ca858716a60fb40e88b9682ab0c9c0b6862102be09a40aa827683c7114c193816d063e13b422d84591892078c629862102be005c34589ba83c705b42848327063e14cc7ca8fa516e20fb461b81d188fe300420d81d082bf182c283853f0c42266432b86a302be12040f143278a0605b2166c4591bd909de062831f057e2e645d185370b0d05b65a7816d09d626f406282bf00422f740c18b8c82db2c4406284ed036a070434684eb169e06bc2248367164a00840b6827712b223541d587410dda021c57a40c588e6031427684eb164a11cc16684ed018a2bca166c11902aa0316062812f09ba18820aac02109e213b40da81bf03822c3c4ab842302aa234a062c473078e0312153c017025d031606282a71642046434a81b5037e1a342758acd1e320c5459682cd12b10a9e08c81b50d1a13ac59682a712b1058627884ed09de13ac5a18421167103165a78c391db60c9c23380c5001e415a062ceed0c1a042c76d844d0c7a031420a81610a0e3342062c429080a3a8c062432789e213b485f865f161e104c5e0408981122e8a190c4ed09d6310c5cc8dff1881022662a8089188d0c7e1e482ca8633115c6f6409b8826015404d41a989ae05b40f981a885ff0f5417f8b74820b1814082843e862f16341348bee862313b4275845b006a14dc477430587da08c47dc42ff89e213bc6ab408b8126024404542fd9c0a1d643c542fb83c612ba17cc01317a904560108bda8113022427884ed1bca0b0a02ec47f08260f9c53a81150a12017216cc2851e51022e5e5808b18410b2e0108bd4858b30ac1f88b68858713b42758dfc857f00845be42bb8bee14f43ab8574855f0fe43ac90f4815711fc05542319e4e0f520eec3ed07a9026e2148f4d0a0a064204bcff30826025c04d81dd0851081627884ef009a0fbc1eb415580d2021c801815483ff07ac55b418796b6061a0d5c6cb0bf904a641e8b4680db006409481ff00da24e4554880d065e15e439e87b715162b5c555406d897e04a4036800103fe034c27e80a1155e06ac1628205129a24244b0856906f61ad2102c6c3065e153439e87410e7e1bdc38087a5040a0dec4634205935610944e241ff82522812036c129140a006458c823103fe0c9c03641ff83de079c4b1406d92a62bbc00c8129040a18cc39e8719055e01b42b481fe84630abc0948327084608c415f81e703c20aec48487b1002e1d0c23e8968857f00641028aef0c661cfc3d2842516190aee4a6842512c108c600c820512ca079c15d873d0e322c0c036896b03ff07fc11842bb874a185c1bf8b41002e271a157c019025229a44ee89270d8615343a0873f0f121e945228425202229842118a66840b004c53482c513b904a654a8129040a004c1018a33124e00645348a4513a629aa116c2b510d50816116801915de081410386d9047508161038205046a12640fa842307d223ac8028866845b080c8f5807500c20abc00c82bb06f2081c15f8ac1045a253215fd05b2146261c5e4886c857729a44938a3303ce24dc2bc42af840625020a0c1f1102e03e40d34129952a0abc1b3812902810ade2df8490856b02b44db42af952a080c50840ff863a00ec01f80fe83bb14240ee42ad84160824063824e85531c0c77b889c8527014c850429183c225f2005c00b0935071e00581c6851f002c182428d801611aa05fc00b017d0a2e00583a084ef002c7884133801604ca134c00b06210666005819883a7002c0e942138016084a133c00b04cd099600587d284c3002c13b425380162d42127c00b130509360058ad88497002c2bb41a78016069a121c00b0bbd09060058260845f002c2954225801613a2107c00b1119043e005810e823f002c08f40c580160312100c00b107d040e005810283fb002c10741dd8016118a0ecc00b0cc1070e00583968323002c31d418d80162eba0b7c00b194505a60058cbe80bb002c02e416380160f4a0b0c00b0949057e0058aac82b3002c5d94111801604420a4c00b165104f600586b08273002c112413780160762071c4610d3d036e0108e1306f2064206cc2e505e6359c6ae83ed1abd02a617282f31acd027e50d8d3d1aa235646368597040102364078d3c810f07948054065876e020c4be40258c9a159453e402180260084491802500ca29740438a5b040628c44e98a42810f0084009802500ca021c0098021124604f452e863106661afc00c889503ca290c0348f06810f080c5184021810e0094032808d0ba6008403782b4804301940128203011a008436588f700ca021c34d834d0d663b9400c847b013e0ea43a087892172317a010c00b00ca023401280211f62081c1204021804a021c19d82370041027e5968139159902360328025010e47940464087810e009403280db004a0194101809f01b2021c56887951591027e06c8087013e009403281370152038c101899d15a2188435b824b159a0abc56540e3804a01941018abc8153021c01280650152036e101899c815304dc06c80db010e02a40714137813e0632071c161004a01948d087410f121c043ba820315a22b1c37e848d1599036e01280650406335206cc163010f027c043890712be07842ae895c810f04f405480870032027c2508065004a079c18f83a90e7a1cb406d8a4701b1)))) (q (q (q (ReplayFast.packedGroup 6 0xae0f880170056129a023c0210fcd00ae01580470346139400080f50281011e010804722de005c2d0404783e2005c00080750cd60d9c1c7836b000201d40f8866b23d61a0c03f402b80562f0c631402b83e2005c253800100ee01d4342882a801711843cd4009804238ca003c53f0fb614b2002c19303a5000e5a78007000614fc2a98575003217dc00284350bf617cc3ed852d0012378432d8b7b22a200341284009800e000c29f85530aea3f1c2f985fb09da13ac0b084851c7e0992001c003176a000c0048b4f186d002600180070a7e002402e8c348013000c0038005079a307c29f8b770e8e1d9c1668105172e2fac2398708800f000c00280070012432460f40098006001c5da8c3b014a00141f98009172e00fc8768c37205a013422a8c348013000c0038bb51876029408a8c3508c2002461b82f50c4230643338683062230fa004c003000e11843058c3b014a0fcc5da8005008e002c61f808b1861001e21a80c501562d3c085800718a6303462682f3174211cc0048f85188900260028c0d05e62e8401f87e50111001e0858b4f086a031405580a500c200141f98f85000e31246218115017e2e7462a803f0a4e08ec4ba4007844e0fcc01584f109da13bc09284550ec61d1c3a887490ea61d9c36e86d3087210dc00480070a2a144c03883b31ee20cb46024125980e08745ed410b969e10d406280a5000a13c427684ef177e2ee45dd83f3022a11545c5803f08e62bf457f8b0107c2104c2a2410188c21642062c3c9176202ac5ff82f31726031408582e517cd03161e48b9308e60312055c0a501560f246158bb1169e0f3c6138b93086a309418c876f0e2e0402055cb4f079e02ac6298ba1024a10d46264125977e0b3436a874d16ed02ae1e78b4f014a10d40928115173a11540554125814a0fcc5cd8bb91892116c42a8bda814b13b42758125014a05545ab8b4f079e2dc45a9845b05621d1c3a687670efa0b342648b6f0cce11843104155800a03e45fe40a5800600140528b6316c2300a052c0a516ae001417982e505de2d4c5af911d16c904960018005024a436c5b08c1e824b00148648b68822b1164700876282030be479440e383e63eea05fc7ff0eb23812055c4ed09de1d8c3a38767087204140808bc7171d0136299802b078a1d24369874d0efa1d4438b87470ece0014050869709da06d40e0868d09de13ac11388551e522f6c21c8437000e0404289879122323b0423a856d02f6340c26582831835000e001804d014a02ac05f83ed07de2dd205fc3c9058902ae23090e6814b11b4002400380060452026c003009a0452045ce050eb24352026c3c90596013402ec46117210136002852f0a7e01340ee82ff177e03e40558bfd00b9013600284eb0da21d1c86a87811f4a2d5c5c58f0f10b620c40c78af503e60522001c0052192000c0458b9308e60132045c08b000600142788ded0ed211dc05f80a5185603e41ec8b68814b029405fc53f178a2ffc1798bb0814b00142788c2b07b226945b4408b80060014229804d014a115c61381a5182a0bd45d8404d8006001407181050ed21dac23b875b011601340e28b68809b0014876803f09e213bc02690dd07ba30ac2a48fc70a7e18842ba8499092a0aac00c85090b7e02fa071c11917ce042c062c00514e2029600290051725000e001845508b2114c06281050ed211dc05240c5818a081436887471f2a001407190ed18a62fc429f870881c743f45ce40c581c6001406281c50009038e0028b5321da2dc2062c2db1739022682b8bf48007000c3a386d10ece37b4052400389da13bc0448ded087210dc00181010a1e17fc1e283ed07de03145a9891f16e903160e58ba116b21e2c5d140898ed211dc04480a583ba029485180ab800a07145d040a5840a0f3c5a940898ed211dc102830501122dd429f8bc516c60bcc5ab4089860a001407c90a317fa2efc02ec2f3181900160b6850301c6022415f831f09da13ac0558005014a060c26587790efa1d9c3a68319075e240402e8097062e30ea02ec089187e017462740a5811203147c28b96800b0afc18f8089018a057c0028ba1062e2e8c1d782310e8d001615f831f00621a5c34884f109da06ec0da81bf038213bc275818309961de43bf877d0eda1b4437886e30e9a08141d782b121ea0f04286850b07ba00140039021014a049400980ef0dd21b9437386f70e421cc438f8b3f054a0b9c178834b048a0a22055c0e3018a0c7c5ce80ab02aa30dc18290a318a505560b685070112104c02a893b18023c940c887db091a2cdc32b861c81572dc45dd80c5173a02ac0aa82f3181102ae0628b9d01c6022418f870f0da21d9c1028ded186e02ac624415582aa314c0f1c53f178905560628b9d057e3ca416c82f504d6315460d8f171799038e18f815508b6116462481e3186e038c0af8c5281c70c7c0aa845b08b2038c6244155818a0c7c5ce84551736078c5cb815f02aa2e82118c6d1040a428c5a941e380ba02220afc31f0a660afc01883ed04620f0a0aac0c5063e2e7422a8b9b01c7182c22990e481130c9c06282bf063e13b4275808918862e640c1845b0642132c3be874d12020ebc6228c470bee09a40714089864e031415f831f00620fe43ae877d02aa0bf40448b59063e0afc1578533018a314c1618ba082ab05b428482bf064e) (ReplayFast.packedGroup 6 0x1fca01dc03b20f6066409540e3809e047a046c08d1a9d024e1da8dad05ce33346d0403f804211cc24c8421190e1b2c2b98bc5092a00fc77a82370ae21fb42f98ee50c7a2b1432d81388117361c3b2403fa44e3bd42b98bc50bee086c01f8021125100fe0758573178a17dc00c808b01262f3c14a803f024e3fba01fc03f0032126424a84210b7e015c7f781f30b01024e01f8119003224844498a4d08e607941928499092a28bc210820902963c645f4822b01c60562045c03f033e3bbc88e8ef50ae62f14082809306d2022a082c019114503ae2b98bc50bee006412f92271b0e136411c80912251039600986ac817b0084131407f80fe0412059c039231202f41fe80e4814f361c0108764808b0434310402b86ba03d407e88190449006e332925b0e35004607581150c1a47fc008830d038500461e4802101d600ac78280df022a18348ff86850cfa1a0c333878f0022006c09a804d17be011415a861b022e029c4e08907065a02cc1838079102a080208bcbdf1a2a342c67b85370f16160c3a5879f1176169a053c1830b3237a40538e4c808b1e3c6ad8d4519ba353c29b80a680370044075802b022a18348ff867d0d060d9c08b87cf08c23e1c241838b0c7a075c09240118c1a47fc3428fc3002211843fa40118c1a47fc34280eb00563c14341804d0036004461989fd0686496c38d83410a52011200dc0eb0056045430691ff0d060d9c00d838b069e0b5425c8811024b04940ed813680371a14075802b1e0a18348ff8fc30d06055408a866702820c1c00d41418722097c082401b8c1a186c03c82e10036059434180eb00560a5c1c840eb822a1a1433e86830cea183401780db01d605041c58c390f9e0b84322801b029a0c1c129820f0042055430d8165052d0556026822c829b1a0c0a0838b0d0a191461c825f01d6036c0178667052e2f7c082c021020a496c6a58e151a0e388470c811b0341050634180db005e0d9c1c89141024b222430182c9111200844be892302362aec17b41158c1a0b7c8799183022a0c8c06d4115a1e60d3c34188bb21e60e2c1c691d105220084518898514b9042e195890e820b496c4838d8b1a9503ae306854708de188a06dc02f01b60e2c06140db8c1a00bc29240c5847e0852044c5171b6501be06481fe80b710641f2402f8112016c037802b002e0d040178367071a031406d80eb10f60fd2075c00104461f143b887a710f608e413840db80b6090401740c59116090413d402f80b60224037802b005e222c8ae827a805f016c1a08001011201bc015887b09b200ba044c05b06821a0434180c5035e016c03784730a86005c044887b09261c245f083591e32262433740c580b61a0c062808910f630b406d40c580b60d02044c6710cf2099c125405b818a041402d8197007e11cc18e405b820a0314075808900b61a0c037802b0216180c0ad82a91a96384c17a8da28217041406280eb207a016c037802b02b6150c3418679055202d416e85bc820b031402d86830d0201bc01581d50a7632d2062c05b0d021a0c0d781050189014e11d805314d90416303854308e6188a062c017214e016c3388679027207b42a185590a59022602d85430d061a0404481af04de163c062860d1db62f942ac8274818b016c2c786830ce219e40378989088a096c0628139102625c2062c5430c0e0312044c02b002e10cc075805b0d06022402d85ab0be209d2044c33b1dca0222075c05b0a86423443f89890c1a03161038be480bb38446d982ed1ab5016e02d805c8007000c0ef40798cfa19d409c405b82ae186430d80eb018a00ac00b87b500de1dc415585610ae20d9c0b1862900b6004c3018c4b09cd016e01580c50ee203ac155836700de005c02d86030f42226c03c8b4d0f99016e06286c70ee215c4003801700b6041419d405b82ae03143b886190c3615c40b186c7000e03ac02d82ab00de005c0858d870472064c0cd8edd170204da085c0171dca04161cf849681d7005c03780eb0d0a0412075c0c50cf619cc09c84e500de00ac42880eb0dd626b411d40c5818a00ac00b810b0be610ba085c0c50a7e174491f40c5818a17642ea859b02ad0316015810b018a26d2085c06f002e042c8f1870d1176011a062c11523c60314037802b002e011c45d84310f4d0456062810b802e1a140378105857a011a062c06f0e0600ac00b80c50d0a43b421892490426071c05a40c5805618ac0c9819b018a039463440c58c56066c0c9802b020a03144e64105805618ac0c9819b01cb052437540c595b605641c240bf817e03946d340bf806e00cc6a740b59106147c1748d3c80df062c037802b036d02be272905281572d5411d40a59e761fe2045c02107450226009828080bb00ac0a6404d92ee0cf453f402b82ae11cc01580f303e2017419d8341009a04dc0b382090fc1013602e8341067600ac02680f900320dbc0ec8ada80bb00ac07981f102ae18640268847044a186c05c80f90032005c290808910f601741b78367114e004c439405d82ae21ec00c861b005603e405c852101e607c430c822500ba013408f903909b20c4c337408981f200640c2405d805603cc0f884bb207a02e400c851d044a055c02680170c363f0400c80b90206330c00c8ba701f20cec772846109760e8c15d823b10c5013601584e5016a02bc07982b7045d)) (q (ReplayFast.packedGroup 6 0x45a018c031029900b60ba802c80b72e9407140378aae016a014c037005104d6230813482df1b0c2a6415f8b5e06720aac02104a9054e01082568183008406040fb877e03ea0a6c273059d04f61948152826b07541454127824e36446c284551b1d049e558845b050d048e5748a5c823301a442081bd0b7501660108025026a2562012c94b003a188492d802510ba04ac4ad879912b90096095895b08462544010895d0ee6046200ec01d124604ac4ad802106f2009400b811f1fae1cf43db895d24b62b5c4a54025803a248c1bc802109f2256200ec94b0256256c00e887b00420d0402c811f0b161cf43db81e10136257401287d912b2046624689548137047c0978122803b496c4ae801d10ba252c095879912b5007692d809b12b2257400e8059023e0784095895b004204f204dc01d00b2257408f81e10256256c010842312a2252c2e3856524b607a200ec12b12b6008418a8119002e047c2c5873f0f4a257400e842312a2252c2e38300803b0cec42e895d0256256c18a80210232005c08f858b0e721c8439e872706f6049c04d80ad003a0bdc4aa82c9088e41cc49a41278232005c08f8b2f062a008434c895709aa254c26f86190c361b2481c820b051d026e0958119002e047c1bd885d12ba256c18a80210b161ce43908127013601e2093c61b0c3217144098815024e24d208cc959062a046209ec025129504ae0958959004204d64ae925b13d104ae09583c91296006442e80cb0816257435f8021026a018492d8b46826b04d401087de826b008409e8959026a04b209ec00910f6006442e81eb004225745bc87410dda246400c885d12961f54095c42112a1049e0108a80824702b40ab410f804200bc34183b7023d04361c9802f0721041e07c8b6c81ff0ca448740dd82ee08ea069cda718fe0fcc6d8402d900e33b40168d40817b008464d409b8c52043203fc009088101d61768c6c80cb0084716404b853a1c0c131404580aa0112024c285101d000e024804b0005011e338815e805704bc0ab812310e9006e015801b24b647ac07c8d86808700bc527401b808e47ac07c801b08463bf4021817b000200ac10d925b004238646838e2102c2368a021c07f07360cfc000807703ea006c03280d10086047a032d00f027a04ac08381cf01a60932021c07f0032046c4af812712b5006e03f800103ea00ac03a807701f2006c19f839b010625f402181cd039e05bc068811b1245010e00d80f9005601fc1cd808300320cfc05e84230002428c03b8043122a14a4068864b013601943818fcd0689026e25a809b09a6037462884008087140c00d80f9005601fc1cd808312fa0cfc0fa80f502d203440c082e7021d006e07c800100ea01dc07a801b01fe140c171401b80fe07d407c8001102e03d40aa83930686108c015807500ee006422984e1091e0534294817106a605cc7018bb70086080c00d41738056000403b80190ff21004628801a82e30e4c1a8916482ab069c27081ac829b138483b40bd8b82053203fc02f017a000403b8075072205cc03f801106bd01fe03f905b000201dc03a802f017a0e440b984231dfa2664364817103ea0064342802111c603d40fe815480ff03e42118efd005e000403b81710cce00ac26f848700fd02f60008077005e05c401580f90306137c05e4183805e060c4be864b06f603420c1c2bd0057000403a84bb00ee00640a3851d005e00ac8f5818302e203e4137897d103a180c0c0418389760e440b9835d20820d7a0b8c1f501ea04f2015d1eb00321d5c25d851d000201d40b882190002125c0a5802b1e31043e07a80f901fa043c72b81831a2d062e3fd83bd14ed061642982c7121905de2aa8158806b00dc4f14033806a00cc8e5406b92962be45c18af0804730740358023123105b614e80bc82cf00644d24165804208320b1c021053638aa0b0c539050a2f8a0afc6790271056636c80091f8d055e0108d4a829b053400c8f6f085505360a3855a8247048409189048283060408f4005a402001209ac00910f5049e33385e1028e248c2cf811f00420e1c33f41258012056c30d84cc823f047c00c88711352270448380211699047e01089c1120e0ccc35f81e7075a26a456189be823300840964117806214dc38a87130dc21d3c3cf86490f16131c5c241158fe203c207fc12f03e203fa086c1eb1755038e2f4805101c50416004823a81d71afc0ff40939ffe213a037d14b1f0217f2022c04f083d00fe546806f1189002610d85f7046e0f245a78009007e03ac11a8093004204144078453009a0c240224105807e08d42b981048127004c160835b057a039445d8d8705e605446d98ce70306024a075c28d003200bc718866700120434075821b0bc23cbc3de410d8ae600fc11a8021020b368c69e82e705e236846d28011225d03ae01f85f7022a008402e4009969e0f2411b85730ae2086c2f0810d01d604140108e371b4e327c68585a307f615fc2c180090a5a378c30386090c160bec5ef4105879217dc08240eb804203aa08acb4f1096004415540eb81d60f2408a83c901d6046405f85f71c76369c0868b4f043600642f08667005e0aac0bb86130b06378a08ac119109609fa086c0eb079217dc00c825f00260d5c10b8b951b4e38ec1418e23023227f413f4105804238ea075c3c9004200fc6a740298052) (ReplayFast.packedGroup 6 0x32aa021c03f0682010a041c01b1179010e00d88bd023a00fc09589f900420cbc7d7403f81be00fc07a80f90d96054c06f803f01f21b2c07a92270042056c57c80df007e03e4365869b0d66489c00c8021008607ac1d6873d0e5a020c0de8203215a2afa041c0df007e03e43599227004207ac1d687410dda0024077806118d1010e4628667028a03f433684e3118100fe09580f3007e059c91380c0807f010c0418019244e0d9c04e87390e42037c01f8297047a02bc21080b68177049488140b78042103454340af8012037c00c88dd0d8e054a01fc367244e0064010839b07223dbc05784ab007e3c2c25a8011146e0552057c0191ede489c21080eb016e22f2041c0190142489c0218367013a1d043768701228222f4010901901da262c49981b90311010e06f808300120194067804300423694717829504be086c2f083cf01a209740d98e250e2644343cf8f231c4d020e06f8043053a0a5400489ff244e006404180af070602ec0b5886501923b3c08240c98142008403d814903e612ac0a340af8012037c4ff87710566174459d408385a20db405787a88087020c06f80430192189a067c5350a623732064c019117a08f400c9227013a1ce43908021150e0324150409d80420e9c1d281eb1191010e02180a10032224c5268a1f0d7e3fb2041ca4f005e1142021c1230086048c0bd801901be0274041889303d6489c0108a4d16f21ce43908a1f0192002410d85e100ca033c29a816916961c44369856d0a960a92067c0df0bc2365c6e683c919d6033c6e0412381be0274041802108a23694004845100ca086c2f0853502d22d2c388816f0da63bec0b0409d8012086c2f0809d08a20194091853502d205bc4c983db02c3178421340af81be02bc159409d82f600840178a4f1b4a293c04e821b004205a40b781611c4d05be06f80211c5d05a60108d08816f00840f580b703fe03b435f85c313621cfc31640eb8042224c52680b701d5059e00b8afa82b704b45844147825a00fe010803e8287037c86140f38cce008457c8b8315e223c4079413d803610ca002c00510cd04c60108e14824700846d2412181be133a08ec0930932114c00c80810526269410d80df0341024e08e84210d96037c00c80610102002407c925b0042059c090809301be17f43f489868243002410d825f11e6321c4c3405381be03e400489ff00a5047600c82928127037c00c8a43117a2bb454381fb0e8a08f4049411181be051a07ec8c9118a232c45f837d03de130427f40f980123ec207ac0df00121f12079c02115ea0bac27c40f183ee023c4cf8e33077608a46d340df8bf217c43ed815b211102de06480cb151101ae0d7818106b225f200dd25b0036008400c812d016e016457a806b165902e60908058816f04b459540b183460162035cac30af1006e0bb801b00d602c411d406b90f601aa03bc5650ad2283a035c06b00ee108c00c80590042079c05b8a9d162602e4390873916f22cc205cc02116b902de0f380210af21cfc3d280b713ce1e142f640b78042064c2128a9280d701dc2118019073a01645438aed15ee01ac4fc80b702dd01ae05c825f00d602c403b839d150e108c57685cb00b2079c00c8af70036037c10d83c9244e07a470a8d070636326a05cc06b016201dc1ce8a8708462bb42e580b900322bdc5218cbb002e047c7b587390e4230bc11e9227171102e600c8af700b2079c91385ea816301dc21180b1073a0c5400c8059150e2bb457b8579016f1ce43908b5c8163006c1a083cf079205dc10d80d500d6037c058848d10ee016403689f7061e18dc2b18793023a159a058c01b079200840bb8370813306a41ca407780d607d400d88ea80d701dc0358340811b43244334077803201ac2bd84230036008486487df11ca1f0a035c177003608ec4f0817700d643242118c87062a0084211801b0032219c5218aed15ee2a1c1bc8b5d1e9e305a035c423190e02dc03b801b219205dc06a80b1017203cc0fa833b026231a40a1830b100a070c088832317d2141c03580f1027a0262035c86700d501de00d80dc803b32ec2b28122803747ac00d862108a6007486d8001043603e40d0401d8032217c00dc00101ea03f4017816900ee086c0cf84530c36006c12f8ef10042023400e81a38236047a0d0d25b014d067e017925b23d6026a0cec04d00d9066e3b08e78833319046df419785e60b946b4410b9f620a7a07fc10b065a03fa0c1c0c90d7a07fc0c187388317062c0ab4033806635020c8c12f121a055a09ec079072904660048c6881ab03540ad840301a9011e0d8804681ab035408c843281ab20dc2a18119085203545d38103233a128c20f41198a8620dc0a386c9233a1d5c13689ad027101b65778197163201b446786c3004201640348119023e064418a8b47037a04f20c8c05902320ca404d41198322005c58e806d119e065c58c802106520462036c06d0772064400b837b023d01b602c81e700da065c58c84b30aca2c6a0c8c059065206420cbc019119e01640108b4d1635064e2b48848832300840968b16831f063c4f78cae831f0fbc1f98e5e82270ec4089859283071c8414c82a2822f045c02c403b942a00ea0bace3d08bd05ce0d7814082b3056421e85510a9e01e20b8cd6517bd0536223833a822f296c44a8a4314421bbc52e40e384e6))) (q (q (ReplayFast.packedGroup 6 0x462006c02101c60c540068019807e04b404c8b2d169a016200ac2330239003600480ab01be01bc3658421001a024c1198297053a015c284801515b604dc6da813a802b02541aa818c801b002401f806f0842037c0108015001a242c6488019013a01f40668273050a010c1e8839880330064004806f0b8a007a00cc0c1007d003606f800d1176006405d8a5e8033037c00688bb00fa199c0048421002a037c00688bb01b2024c18a8021007e01bc2e2801903d600f4022803110820eb41f88a62808b0c5406c8044807b2494034803c802b0054010803f08422a4c05680cb004a496c022c069108100560108009007e01bc21080151922288455080ad005e028a00ac021007e108406f8093062a003445d8a23015e247451580cb010e00bc2e1897d14521cfc20e400d80121b2c037814301be325c006800f01860f2c23884691dc214240258adb04c10036006801504b1010e2e589950e460a8a01ec49f14c900c635c893080330f24004803d01d2178402080e3062a086c0108059194a219c71c8069008627b400c88b5006237ac6d8910d00a5006600c800500ca01b2021c021096a140c06d403d81c6002410d80df0286002c21484970932114c01e80430072429401089fb1b61010e24b803d018603ac03d85bf00be01144bc921719a22f7c3608043004202da021c043230100f6061803d0b7e03c2074c00901be008472740e3823a0412049c0930209031e0ab83bf0316116c080819a818b04c486d80bc80cb19a403240c180d20162019c6c3006502fe06a80e28173037c45640ab81be27fa046c2030559022622d80e88107035416b407981be29ea033c0df10bd016e005823a80a3037c09e4043800a0a5201ac94f1402019c05540338b92060a014c035005200ca01dc02f0171001601080510086078c02890c90076035402d800510ce173c0d589f108510146028805b80b62d9a028c03b027a078c864802f0c4210f4246800515e22bec0418ab915f100ee864808900a2031c01d89e50729014601081e3020e031c062808d07fe321c4f98bf9086a0c2c03c8b4f0c4201444f6848d10f902260608bc6807702e41a080c700420424333821b04be035476780bf007609fc28b88690f9500ee0448e3a8037006c01d40f1803605d2077c01b030902ce00d80b281db006c8a040eb80361652071c01b1369036e00d8ab481b3006c44b40578036015a067c01b1429008e00d80228193006c3c140c78036184a062c01b0bd1030e00d91888183006c5b540b98036030a03dc01b00f502be00d8890815b006c45240ab8036232a053c01b1109027600d88cc8133006c46a408f8036223a045c01b10dd020600d842c80fb006c44a406d8036236a035c63705da0272028d0bf072a195c33e8bed0c36186411f8278809f02e403640499916065c0cc400b8036020410d90db02ee140c057807d009e01443f4806b079e012c3108453091a002c010808b007e10841cc808f12160a1402480f0811701641b38315003601842508ffb037a04fc5a388d0801701f4028850303f21a94005801b231242ac20a8523095d01ae028804f001602bc281817721b6006c040821b01560454026925b01150146027807d001602bc281850702ee436c00d85fd00a210b4010804520f602b4246843d220e107c0e783eb095a047c053827c80a3141c05781770bfa1f6c027807d21b6006c8c4808100a202648bb8233003617d483d85070bfa140c10d8203040e0304246863f0272083c33181a9072601aa060c8991282022a04cc01b0a0e02bc0bb85fd00a217d483d804f00fa0a7414b8bdf048e0262028c04f001602bc281801b00a102de7258e391b62393c6f58d1301c61ef2028c7ab02e20a5c08b404f801602bc281801b142a020401c8b67009e263c22e824900b605c414a404f82ee02bc2848b670292013c0288b610a0e006c5b68c6100b62dcc14a8187085a06ac2e6810a80fb006c040823300f9029e0fb8b1f011d01f605785030a0e05dc86d801b0102086c05589a500fa114c246861b17f202dc77280a6816f006c4d2811d005e020410d820b0406031c3438011014e006c8c9922711f603fc0ca82b901b2228203ec01b02ee269404080ab023a00bc00580af0a06436c10d80b700fa3b948c99227009a049c1018565104502de0ab818b030a022a005c01b142a118443c8509026a002c24081d1015e140c283817721b647ac5aa89a50352188400d89a50102195c3438139002204549338ee5130e00aa057c0d5003626945aa80df0a06141c05b849505a619c4341823f02e60304081863d015d030606a88330c1a150205bc0df0a0602dc4bd885e816f043c08840af81be0354553802f0d0601ae07b806a815b00840ce406f81be06aa029c3fb1c85010601f8af6803305dc090801908422cea00cc0df003218ac0bb87708033010405786c70032049406d80531e321252020c0af00121b1c06f80190cea00bc092877116d617a4061893d20a617447b98981016e010403780ac8083037c05780090ee217444c08019005e184c02080c0815b097c18a80df01f2002408f806d009a182c22784b11e6a02b404f40af803200bc2f480ae81831b1c06f83cb0a8e140430c882d022601e2057c6c701be19d405780c4816f037c1c58659056502be0bb8fb0813b063c72e8e5b07e2) (ReplayFast.packedGroup 5 0x2e364800b007600ac01a85af0026101c0078023082e1fac06a80170a1204cc0a084950076004c04b80d500162b147724013807e004c3fe8036802700d4011803d10660f7c0094037806a16dc011803d102a00ec06a800b083e072401b8ac5092900de364802b000e005c108803701aa3b9405f8140807f00d401e88330d9208fa01ec03b0016035400386c90ca6181c3ed860b017212545628d63091500ee01a80230b6e195c01d841518ae205201dc035001616dc0234007806a00ac00580070d3216dc01185dd008d001e005803b000e005c43d809a80770d04003c9e1006a01740af86c90046081c2ee800700b500d600580790056002c00b869920620004571816280571a0c0058495002e00ac09791eb03c60c5436486750022414c1a0833b029a0824185824f007a10640008021009e027a015c037006a055c1b3800b002e03b4015804300ae0e94361873d0e7e1edc3d289c9060215943498642806f002c15340359dca002c01a814b092900d601a8011062500d631e8012802b15ac02f4013892a002e00b801324b63c1400540138c32186c01188150d920d04046833a801702c40ab400184be00ec08880010016189c048825f230205dc00086270016004c006825f002a032406b828301a50056009806f001900060058005006e002c86481770026003401d8be1002a000402980bd1152167c01a4015801608e4048825f002900de0bb8315006e002c12f80b3047500de0bb831517c2004c006803b04be00fa00ad1810475002e01d8fb7058200dc00983c906ae1e3400680150c4201b422984610f161d1c3b382ed1b5a10ec0059222806f00dc160803b1f6d00de0728013001a00ec02c8151215200dc07283c906ae0fcc0f190a480df00ec01b406d802636841428d04807700ec01780b080071e043a886dd023605fc0be8073000601c201dc06d0076004c0ab8d3d05ca0bbc6a4801101a100ee06a83cf0582097c01d406d805e3c1200cc4fb003101960f383ad0e7a1bdc094405f80ee014a02ecbdf014900260048af6803b002400e405780120642029c0091419012e0048a5a808b00248c94043801203ba01fc009095100f60048242807300243c24037801232da018c0090cc9008e0048080803f002454e4019801204f2006c3cf0019005615e825f11120432006c00d1d9e0172006cd5b1c420bcc6d940098012000400680090681003692d80bd004600260718015001a002406f8233007e401400c806f00fe22aa00cc499002b003400a80390032030c3d74019819e005600690c90042041418a80150842006200ac009007e10a4433806f091a00da006c00d002a)) (q (ReplayFast.packedGroup 4 0x36c2015c00b1b4d00a60058d3c804b002c6d740238016369200fc00b18fd006e0058da28033002c6734017801636a200ac00b1b55004602080330115002e00883cf001500460088014801705dc005821f04420062005c177002e002c00d89db044e01d2008c00b01ba0f3c00880210037005c0bb86fe8023006c1e780170021006e10d83c9004200042b083cf1ece002c0148f7f0e2a1d3c29a8005002e0f3c13f800101f6145c0268435002e002c0354019802e002c0ae40179d9e05dc005823b04460052008c0210169002e1e790db001605dc5b3805500422d3c00c80110032000423281f7133e116c407400b8016005a00cc00b1a9e0bd47114017801e2d3c0b6400ba1b6002a008c00108ca145a005d1eb0036002c008800f0092033c0008159002e17940228018802321cc17282f31a91002e8f5846d019e3b644fe8c330686004400d800f005a05e4232801504060e6c018800b02f6007c6ef84431a0d007e1798d450886337200cc061018a11947b38517018e203a00bc0a910c1005602c8017141e006404780a7002a213200cca0f00a6016438e89f8802f001c0b2401380322a1c54d8025003e02b416386c300d20ca4032400f80a2001c033400b80620032003c503001600d40159031000e1b243438655152200ac005829d0069) (ReplayFast.packedGroup 3 0x1081770006001406a800d062a0004025802d0a36001c00e400582ee000c000804b001e00343f38603000e007470f40038006457401080390059000e1e78177004200b400d800b0066007c00183c90055000e0148027001e0c540068531043600240508b4f004a000c00280b500460c0c879866915f6004c01780108013003c7ca87510dc61d1c3688029004e002400685e30a62097c00c829d06363d9c07380e1004a00c40449105145a053c0318015010a3e143838755002d002e01983c9001500ce119801b803608ec019800f08da033c0bc4033910200a2005c00b01a500c600588a08027020c009402d8016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27595 : (runProg 6 (evenMask 217) (s27595,get4 s27595 0) p27595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h83 h88 h90 h96 h100 h102 h104 h108 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27595 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4172,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z5276 u100 100),Z887,Z887⟩,⟨(R Z1918 u102 102),Z6458,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2927 49),Z7451,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4769,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1093,Z5440,Z1093,Z1093⟩,⟨(R u108 Z2218 108),(R Z6752 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u122 Z3220 122),Z7674,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z406,(R Z4906 u76 76),Z406,Z406⟩,⟨(R (R Z1366 u19 19) u31 31),(R Z5769 u100 100),(R (R Z1366 u19 19) u31 31),(R (R Z1366 u19 19) u31 31)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6943,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3456⟩,⟨⟨Z688,Z5084,Z688,Z688⟩,⟨(R u32 Z1515 32),Z6058,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2706 49),Z7126,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4456,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z983,(R (R Z5318 u38 38) u102 102),Z983,Z983⟩,⟨(R u104 Z2064 104),Z6539,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R u122 (R Z3014 u90 90) 122) u124 124),(R Z7510 u88 88),(R (R u122 (R Z3014 u90 90) 122) u124 124),(R (R u122 (R Z3014 u90 90) 122) u124 124)⟩⟩,⟨⟨Z247,Z4800,Z247,Z247⟩,⟨(R (R Z1150 u19 19) u31 31),(R (R Z5480 u38 38) u102 102),(R (R Z1150 u19 19) u31 31),(R (R Z1150 u19 19) u31 31)⟩,⟨Z2326,(R Z6797 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3252 127),Z7756,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4942 u76 76) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u32 Z1401 32),(R (R Z5803 u38 38) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2530 113),Z6979,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3536⟩,⟨⟨Z715,(R Z5125 u124 124),Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6159,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2775,(R (R Z7202 u82 82) u88 88),Z2775,Z2775⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4636,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,Z5359,Z1046,Z1046⟩,⟨Z2110,Z6607,Z2110,Z2110⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z7537 u88 88),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4862 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1198,(R Z5610 u100 100),Z1198,Z1198⟩,⟨Z2360,Z6836,Z2360,Z2360⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z4981 u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z5851,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2570 113),(R Z7043 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3618⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1734 u38 38),(R Z6226 u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2804 u102 102),(R Z7238 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4745 u76 76),Z141,Z141⟩,⟨Z1077,Z5390,Z1077,Z1077⟩,⟨(R u122 (R u108 Z2165 108) 122),Z6720,(R u122 (R u108 Z2165 108) 122),(R u122 (R u108 Z2165 108) 122)⟩,⟨(R u127 Z3165 127),Z7633,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z354,Z4886,Z354,Z354⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5673 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2387,Z6890,Z2387,Z2387⟩,Z3378⟩,⟨⟨(R u15 Z621 15),(R Z5029 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z5982,Z1496,Z1496⟩,⟨Z2647,Z7099,Z2647,Z2647⟩,Z3683⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5205,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1809,(R Z6394 u88 88),Z1809,Z1809⟩,⟨Z2859,(R Z7400 u88 88),Z2859,Z2859⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4196,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u83 Z951 83),(R (R Z5280 u38 38) u102 102),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z1923,Z6479,Z1923,Z1923⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7489 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u1 Z201 1),Z4780,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1098,(R Z5465 u100 100),Z1098,Z1098⟩,⟨(R u108 Z2225 108),(R Z6761 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3232 63),Z7693,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4914 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u83 Z1375 83),(R Z5785 u100 100),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6948 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3464⟩,⟨⟨Z692,Z5090,Z692,Z692⟩,⟨Z1534,(R Z6102 u82 82),Z1534,Z1534⟩,⟨(R u113 Z2727 113),Z7142,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z987,(R Z5325 u124 124),Z987,Z987⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6558,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z3018,(R Z7516 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z271 u38 38),Z4807,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u83 Z1167 83),Z5491,(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2340,Z6806,Z2340,Z2340⟩,⟨(R u127 Z3257 127),Z7773,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z503,(R Z4946 u76 76),Z503,Z503⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z5810 u38 38) u102 102),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u113 Z2535 113),Z6989,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3572⟩,⟨⟨Z719,(R (R (R Z5148 u38 38) u100 100) u102 102),Z719,Z719⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6182 u82 82),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2779 u38 38),(R (R Z7206 u82 82) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1052,(R Z5378 u100 100),Z1052,Z1052⟩,⟨Z2125,Z6659,Z2125,Z2125⟩,⟨(R Z3096 u44 44),(R Z7555 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4866 u100 100) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5619 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2369 u38 38),Z6845,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1468 u31 31),(R Z5860 u124 124),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2594,(R Z7082 u88 88),Z2594,Z2594⟩,Z3633⟩,⟨⟨(R u79 Z744 79),(R Z5176 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6310,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),(R Z7244 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3880⟩⟩,⟨⟨⟨Z159,(R Z4750 u76 76),Z159,Z159⟩,⟨Z1081,Z5400,Z1081,Z1081⟩,⟨(R u108 Z2173 108),Z6729,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3197,Z7639,Z3197,Z3197⟩⟩,⟨⟨Z365,Z4891,Z365,Z365⟩,⟨(R u26 Z1293 26),(R (R Z5679 u38 38) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2400 u102 102),(R Z6905 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3394⟩,⟨⟨(R u79 Z646 79),(R Z5041 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5991,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2666,Z7105,Z2666,Z2666⟩,Z3699⟩,⟨⟨(R u15 Z765 15),Z5215,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1814 u100 100),Z6414,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2880 u40 40),(R Z7407 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4268,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 (R Z964 u81 81) 83),(R (R Z5284 u38 38) u102 102),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R Z2002 u40 40),Z6487,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),(R Z7499 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4784,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1122,(R (R Z5471 u100 100) u124 124),Z1122,Z1122⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6783,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3239 63),Z7701,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4921 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u83 Z1387 83),(R (R Z5792 u38 38) u102 102),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨(R u49 Z2514 49),(R Z6955 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3489⟩,⟨⟨Z703,Z5095,Z703,Z703⟩,⟨(R (R Z1547 u90 90) u96 96),Z6130,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2738 113),Z7167,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4592 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z996,(R (R Z5343 u38 38) u102 102),Z996,Z996⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6571,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z3025 63),(R Z7522 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z276,Z4812,Z276,Z276⟩,⟨Z1186,Z5499,Z1186,Z1186⟩,⟨Z2345,Z6818,Z2345,Z2345⟩,⟨(R u127 Z3263 127),Z7785,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4951 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1412 32),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2542 49),Z6999,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3589⟩,⟨⟨Z723,(R (R Z5155 u100 100) u124 124),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6195 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2790,(R (R Z7212 u82 82) u88 88),Z2790,Z2790⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4724 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1059,(R (R Z5382 u38 38) u102 102),Z1059,Z1059⟩,⟨Z2135,Z6690,Z2135,Z2135⟩,⟨(R u63 Z3140 63),Z7567,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4870 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1251,(R (R (R Z5623 u38 38) u102 102) u124 124),Z1251,Z1251⟩,⟨(R Z2374 u38 38),Z6860,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3318⟩,⟨⟨Z579,(R (R (R Z5021 u38 38) u76 76) u102 102),Z579,Z579⟩,⟨Z1479,Z5915,Z1479,Z1479⟩,⟨(R u113 Z2622 113),(R Z7086 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3641⟩,⟨⟨(R u79 Z749 79),Z5191,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z6350 u88 88),Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R Z7254 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3886⟩⟩,⟨⟨⟨Z165,(R (R Z4759 u38 38) u102 102),Z165,Z165⟩,⟨Z1085,(R Z5406 u124 124),Z1085,Z1085⟩,⟨(R u108 Z2177 108),Z6737,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u122 Z3208 122),Z7646,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z380,Z4897,Z380,Z380⟩,⟨(R u26 Z1300 26),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6913 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3420⟩,⟨⟨(R u79 Z657 79),(R (R Z5064 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1505 26),Z6015,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2680,Z7115,Z2680,Z2680⟩,Z3716⟩,⟨⟨(R u79 Z786 79),Z5243,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,Z6435,Z1828,Z1828⟩,⟨(R u104 Z2888 104),Z7431,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4336 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u83 (R Z969 u81 81) 83),Z5309,(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R u104 Z2009 104),Z6499,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z2997 122),(R Z7504 u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u65 Z237 65),Z4792,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1126 u88 88),(R (R Z5476 u38 38) u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z6793 u88 88),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7730,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z459,(R (R (R Z4928 u38 38) u76 76) u102 102),Z459,Z459⟩,⟨(R u26 Z1397 26),(R (R Z5799 u38 38) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2525 113),Z6971,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3510⟩,⟨⟨Z709,(R Z5100 u124 124),Z709,Z709⟩,⟨(R Z1551 u90 90),Z6139,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2745 113),(R Z7192 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4608 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,(R Z5350 u124 124),Z1016,Z1016⟩,⟨Z2105,Z6590,Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z7528 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z287,Z4843,Z287,Z287⟩,⟨Z1192,(R Z5506 u124 124),Z1192,Z1192⟩,⟨Z2352,Z6827,Z2352,Z2352⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7837,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4959 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5823,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2548 49),Z7034,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3614⟩,⟨⟨(R u15 Z732 15),(R (R Z5159 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6211 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2800 u102 102),(R Z7228 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4736 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u81 81),(R (R Z5386 u38 38) u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2145,(R Z6714 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3154 127),Z7586,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1277,Z5647,Z1277,Z1277⟩,⟨Z2380,Z6881,Z2380,Z2380⟩,Z3352⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5025 u38 38) u76 76) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1490,Z5970,Z1490,Z1490⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z7092 u88 88),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,Z3661⟩,⟨⟨(R u79 Z757 79),(R Z5198 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1788,(R Z6370 u88 88),Z1788,Z1788⟩,⟨(R u127 Z2849 127),(R Z7281 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3992⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4765,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1089,(R Z5415 u124 124),Z1089,Z1089⟩,⟨Z2189,Z6744,Z2189,Z2189⟩,⟨(R u122 Z3214 122),Z7656,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4901 u124 124),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R u26 Z1314 26) u58 58),(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6934,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3437⟩,⟨⟨Z669,Z5076,Z669,Z669⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6034 u82 82),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R (R Z2697 u100 100) u124 124),Z7120,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3742⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),Z6450,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u104 Z2899 104),Z7441,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4176,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u83 Z948 83),(R (R Z5277 u38 38) u102 102),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R Z1919 u102 102),Z6459,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),Z7458,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4771,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1094,Z5449,Z1094,Z1094⟩,⟨(R u108 Z2219 108),(R Z6753 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u122 Z3221 122),Z7682,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4908 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u83 Z1369 83),(R Z5771 u100 100),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6944,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3458⟩,⟨⟨Z689,Z5085,Z689,Z689⟩,⟨(R u32 Z1516 32),Z6062,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2707 49),Z7128,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R Z4464 u124 124),Z35,Z35⟩,⟨Z984,Z5319,Z984,Z984⟩,⟨(R u104 Z2065 104),Z6546,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R u122 (R Z3015 u90 90) 122) u124 124),(R Z7512 u88 88),(R (R u122 (R Z3015 u90 90) 122) u124 124),(R (R u122 (R Z3015 u90 90) 122) u124 124)⟩⟩,⟨⟨Z261,(R Z4803 u100 100),Z261,Z261⟩,⟨(R Z1153 u31 31),Z5484,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2329,(R Z6802 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3253 127),Z7763,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1402,(R (R Z5804 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2531 113),Z6980,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3542⟩,⟨⟨Z716,(R (R Z5129 u38 38) u102 102),Z716,Z716⟩,⟨(R u32 Z1617 32),Z6163,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2776 u38 38),(R (R Z7203 u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4640,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1048,(R (R (R Z5373 u38 38) u100 100) u102 102),Z1048,Z1048⟩,⟨Z2112,Z6615,Z2112,Z2112⟩,⟨(R Z3093 u58 58),(R Z7543 u88 88),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4863 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u32 Z1199 32),(R Z5613 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2361,Z6837,Z2361,Z2361⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z5853,Z1447,Z1447⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z7051 u82 82),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3619⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5164 u38 38) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1735 u38 38),(R Z6294 u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2805 u102 102),(R Z7239 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3874⟩⟩,⟨⟨⟨Z146,(R Z4747 u76 76),Z146,Z146⟩,⟨Z1078,Z5394,Z1078,Z1078⟩,⟨(R u108 Z2166 108),Z6721,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3166 127),Z7634,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z356,(R Z4887 u124 124),Z356,Z356⟩,⟨(R u26 Z1289 26),(R (R Z5676 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2390,Z6891,Z2390,Z2390⟩,Z3380⟩,⟨⟨(R u15 Z622 15),(R Z5038 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,Z5983,Z1497,Z1497⟩,⟨Z2661,Z7101,Z2661,Z2661⟩,Z3686⟩,⟨⟨(R u15 Z762 15),(R Z5206 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1810,Z6406,Z1810,Z1810⟩,⟨Z2860,(R Z7401 u88 88),Z2860,Z2860⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4208,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u83 Z952 83),(R (R Z5281 u38 38) u102 102),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z1977,Z6482,Z1977,Z1977⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7490 u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4781,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1110,(R Z5466 u100 100),Z1110,Z1110⟩,⟨Z2241,(R Z6762 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3233 63),Z7694,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4917 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u83 Z1376 83),(R (R Z5786 u100 100) u124 124),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R u49 Z2509 49),(R Z6949 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3465⟩,⟨⟨Z694,(R Z5092 u100 100),Z694,Z694⟩,⟨Z1535,(R Z6103 u82 82),Z1535,Z1535⟩,⟨(R u113 Z2731 113),Z7146,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,Z5326,Z988,Z988⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6559,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u63 Z3019 63),(R Z7518 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z272 u38 38),Z4809,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u83 Z1168 83),(R Z5492 u124 124),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2342,Z6808,Z2342,Z2342⟩,⟨(R u127 Z3259 127),Z7774,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4948 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R (R Z5811 u38 38) u102 102),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u113 Z2537 113),Z6990,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3574⟩,⟨⟨Z720,(R Z5150 u100 100),Z720,Z720⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6186 u82 82),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2781,(R (R Z7207 u82 82) u88 88),Z2781,Z2781⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4696,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1053,(R Z5379 u100 100),Z1053,Z1053⟩,⟨Z2130,Z6662,Z2130,Z2130⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z7561 u88 88),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4867 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),(R (R Z5620 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2370 u38 38),Z6846,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1470 u31 31),(R Z5869 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2595 49),(R Z7083 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3635⟩,⟨⟨(R u79 Z745 79),Z5180,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6311,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 Z2826 63),(R Z7245 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3881⟩⟩,⟨⟨⟨Z160,Z4753,Z160,Z160⟩,⟨Z1082,(R Z5401 u124 124),Z1082,Z1082⟩,⟨(R u122 (R u108 Z2174 108) 122),(R Z6731 u82 82),(R u122 (R u108 Z2174 108) 122),(R u122 (R u108 Z2174 108) 122)⟩,⟨(R Z3199 u58 58),Z7640,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4892 u124 124),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1294 26),Z5702,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6906 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3395⟩,⟨⟨(R u79 Z647 79),(R Z5051 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1502 32),Z5994,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2667,Z7107,Z2667,Z2667⟩,Z3701⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5218,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1815 u100 100),Z6415,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2883 u40 40),(R Z7408 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4276 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 (R Z965 u81 81) 83),Z5295,(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u104 Z2004 104),Z6494,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2955 113),(R Z7501 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4789 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5473 u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6784,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u63 Z3241 63),Z7702,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4922 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R (R Z5793 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u49 Z2515 49),(R Z6956 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3491⟩,⟨⟨Z705,Z5096,Z705,Z705⟩,⟨(R (R Z1548 u90 90) u96 96),Z6131,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2739 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4596 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u83 Z1004 83),Z5345,(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6578,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u63 Z3037 63),(R Z7523 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z281,(R (R Z4829 u38 38) u102 102),Z281,Z281⟩,⟨(R u32 Z1187 32),Z5503,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2347,Z6819,Z2347,Z2347⟩,⟨Z3264,Z7791,Z3264,Z3264⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4956 u76 76) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1413 32),(R (R Z5815 u38 38) u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2544 49),Z7003,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3591⟩,⟨⟨(R u15 Z727 15),(R Z5156 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6198 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2792,(R (R Z7213 u82 82) u88 88),Z2792,Z2792⟩,Z3854⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z4733 u76 76),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1064,(R (R Z5383 u38 38) u102 102),Z1064,Z1064⟩,⟨Z2136,Z6691,Z2136,Z2136⟩,⟨(R u127 Z3151 127),Z7575,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4871 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1254,(R (R Z5624 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2375,Z6861,Z2375,Z2375⟩,Z3320⟩,⟨⟨Z586,(R (R (R Z5022 u38 38) u76 76) u102 102),Z586,Z586⟩,⟨Z1480,Z5959,Z1480,Z1480⟩,⟨(R u113 Z2623 113),(R Z7087 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642⟩,⟨⟨(R u79 Z750 79),Z5193,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,(R Z6354 u88 88),Z1770,Z1770⟩,⟨(R u127 Z2841 127),(R Z7255 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z167,Z4760,Z167,Z167⟩,⟨Z1086,Z5412,Z1086,Z1086⟩,⟨(R u122 (R u108 Z2178 108) 122),Z6738,(R u122 (R u108 Z2178 108) 122),(R u122 (R u108 Z2178 108) 122)⟩,⟨(R u122 Z3209 122),Z7648,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u104 Z383 104),Z4898,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1302 26),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6914 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3432⟩,⟨⟨(R u79 Z658 79),Z5072,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1506 26),Z6018,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2686,Z7116,Z2686,Z2686⟩,Z3719⟩,⟨⟨(R u79 Z788 79),(R Z5245 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1834,Z6438,Z1834,Z1834⟩,⟨(R u104 Z2891 104),Z7432,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4356,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z5314,Z970,Z970⟩,⟨(R u104 Z2010 104),Z6519,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 Z3008 122),(R Z7506 u88 88),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u65 Z238 65),Z4795,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1127 u82 82),(R (R Z5477 u38 38) u102 102),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2295,(R Z6794 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3248 127),Z7735,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4935 u76 76) u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1398 26),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2526 113),Z6972,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3517⟩,⟨⟨Z711,Z5101,Z711,Z711⟩,⟨(R (R Z1552 u90 90) u96 96),Z6147,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2750,(R Z7193 u82 82),Z2750,Z2750⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4612 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5351,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2107,Z6591,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z7529 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z290,Z4845,Z290,Z290⟩,⟨(R u32 Z1193 32),(R Z5508 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2354,Z6829,Z2354,Z2354⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z517 15),(R Z4962 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z5824,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2551 49),(R Z7038 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3615⟩,⟨⟨(R u15 Z734 15),(R (R Z5160 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6219 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2801,(R Z7229 u82 82),Z2801,Z2801⟩,Z3863⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4739 u76 76),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R Z1074 u81 81),(R (R Z5387 u38 38) u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2154,Z6716,Z2154,Z2154⟩,⟨(R u127 Z3162 127),Z7588,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4875 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5651,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2381,(R Z6884 u82 82),Z2381,Z2381⟩,Z3357⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,(R Z5974 u88 88),Z1493,Z1493⟩,⟨(R u113 Z2634 113),(R Z7093 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩,⟨⟨Z758,(R (R Z5199 u38 38) u102 102),Z758,Z758⟩,⟨Z1789,(R Z6379 u88 88),Z1789,Z1789⟩,⟨(R u127 Z2850 127),(R Z7288 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4004⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4766 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1090,(R Z5417 u124 124),Z1090,Z1090⟩,⟨(R Z2212 u44 44),Z6745,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u122 Z3215 122),Z7657,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u104 Z394 104),Z4902,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1362 u19 19) u31 31),(R (R (R Z5760 u38 38) u100 100) u102 102),(R (R Z1362 u19 19) u31 31),(R (R Z1362 u19 19) u31 31)⟩,⟨Z2454,Z6935,Z2454,Z2454⟩,Z3451⟩,⟨⟨Z671,(R Z5078 u100 100),Z671,Z671⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z6046 u88 88),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R (R Z2698 u100 100) u124 124),Z7122,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3745⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5273 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z6451,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u104 Z2902 104),Z7442,(R u104 Z2902 104),(R u104 Z2902 104)⟩,(R Z4152 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4180,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 Z949 83),(R (R Z5278 u38 38) u102 102),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R Z1920 u102 102),Z6463,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),Z7459,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4774 u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1095,Z5451,Z1095,Z1095⟩,⟨(R u108 Z2223 108),(R Z6754 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u122 Z3222 122),Z7685,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4911 u76 76) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z5783 u100 100),Z1370,Z1370⟩,⟨(R u104 Z2494 104),(R Z6946 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3460⟩,⟨⟨Z690,(R Z5086 u124 124),Z690,Z690⟩,⟨(R u26 Z1519 26),Z6066,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2718 49),Z7134,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4476 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z5323,Z985,Z985⟩,⟨(R u104 Z2066 104),Z6547,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z7513 u88 88),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4804 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1154 u19 19) u31 31),(R Z5486 u124 124),(R (R Z1154 u19 19) u31 31),(R (R Z1154 u19 19) u31 31)⟩,⟨Z2338,(R Z6803 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3254 127),Z7766,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z481,(R Z4944 u76 76),Z481,Z481⟩,⟨Z1404,(R (R Z5807 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6982,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3564⟩,⟨⟨Z717,Z5135,Z717,Z717⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z6174 u82 82),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2777 u38 38),(R (R Z7204 u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3823⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4676,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1049,(R Z5375 u100 100),Z1049,Z1049⟩,⟨Z2115,Z6619,Z2115,Z2115⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z7553 u88 88),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4864 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u32 Z1200 32),(R Z5614 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2364,Z6842,Z2364,Z2364⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u79 Z551 79),(R Z4988 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z5854,Z1452,Z1452⟩,⟨(R u113 Z2573 113),(R Z7068 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3620⟩,⟨⟨(R u79 Z742 79),Z5165,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1736,Z6298,Z1736,Z1736⟩,⟨Z2806,(R Z7240 u82 82),Z2806,Z2806⟩,Z3875⟩⟩,⟨⟨⟨Z156,(R Z4748 u76 76),Z156,Z156⟩,⟨Z1079,(R Z5395 u124 124),Z1079,Z1079⟩,⟨Z2171,Z6722,Z2171,Z2171⟩,⟨Z3175,Z7635,Z3175,Z3175⟩⟩,⟨⟨Z359,Z4889,Z359,Z359⟩,⟨(R u26 Z1290 26),(R (R Z5677 u38 38) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2393,(R Z6902 u82 82),Z2393,Z2393⟩,Z3392⟩,⟨⟨(R u15 Z634 15),(R Z5039 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5987,Z1499,Z1499⟩,⟨Z2664,Z7103,Z2664,Z2664⟩,Z3688⟩,⟨⟨(R u15 Z763 15),(R Z5212 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),Z6410,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2872,(R Z7402 u88 88),Z2872,Z2872⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4244,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u83 Z960 83),(R (R Z5282 u38 38) u102 102),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z1990,Z6483,Z1990,Z1990⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7491 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4782 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R Z5469 u100 100),Z1111,Z1111⟩,⟨(R u108 Z2269 108),(R Z6779 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3235 63),Z7695,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4918 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u83 Z1381 83),(R (R Z5789 u38 38) u102 102),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u49 Z2510 49),(R Z6950 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3467⟩,⟨⟨Z697,(R (R Z5093 u38 38) u102 102),Z697,Z697⟩,⟨Z1536,(R Z6115 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2732 113),Z7149,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4576 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z5340,Z989,Z989⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6562,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u63 Z3023 63),(R Z7519 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4810,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1179 u88 88),Z5495,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,Z6809,Z2343,Z2343⟩,⟨(R u127 Z3260 127),Z7783,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4949 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1410 26),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6992,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3575⟩,⟨⟨Z721,(R Z5153 u100 100),Z721,Z721⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6190 u82 82),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2783,(R (R Z7209 u82 82) u88 88),Z2783,Z2783⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4712,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1057,(R (R Z5380 u100 100) u124 124),Z1057,Z1057⟩,⟨Z2133,Z6663,Z2133,Z2133⟩,⟨(R u63 Z3127 63),(R Z7562 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4868 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1239 26),(R (R Z5621 u38 38) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2372 u38 38),Z6850,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R Z562 u76 76),(R (R Z5014 u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1471 u31 31),Z5870,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2597 49),(R Z7084 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3637⟩,⟨⟨(R u79 Z747 79),Z5187,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6335,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2834 127),(R Z7246 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3883⟩⟩,⟨⟨⟨Z161,Z4756,Z161,Z161⟩,⟨Z1083,Z5404,Z1083,Z1083⟩,⟨(R u108 Z2175 108),(R Z6734 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3200 u58 58),Z7641,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z377 u40 40),Z4893,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1296 26),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6907 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3397⟩,⟨⟨(R u79 Z648 79),(R (R Z5054 u76 76) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1503 32),Z5998,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2670,Z7108,Z2670,Z2670⟩,Z3703⟩,⟨⟨(R u15 Z767 15),Z5219,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1821,Z6426,Z1821,Z1821⟩,⟨(R Z2884 u40 40),(R Z7409 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4280 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u83 (R Z966 u81 81) 83),Z5307,(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨(R u104 Z2006 104),Z6495,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),(R Z7502 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4790 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5474 u38 38) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6790,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨(R u63 Z3242 63),Z7703,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4924 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5797 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u49 Z2518 49),(R Z6957 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨Z706,Z5098,Z706,Z706⟩,⟨(R (R Z1549 u90 90) u96 96),Z6134,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2743 113),(R Z7190 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4600 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z1005 83),Z5348,(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2084,Z6579,Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z7525 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z284,Z4835,Z284,Z284⟩,⟨(R u32 Z1190 32),(R Z5504 u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2348,Z6820,Z2348,Z2348⟩,⟨(R u63 Z3265 63),Z7794,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1414,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1414,Z1414⟩,⟨(R u49 Z2545 49),Z7006,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3593⟩,⟨⟨(R u15 Z730 15),(R (R Z5157 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6199 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2794,(R Z7225 u82 82),Z2794,Z2794⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4734 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u81 81),(R (R Z5384 u38 38) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2141,Z6695,Z2141,Z2141⟩,⟨(R u127 Z3152 127),Z7576,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4872 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,Z5635,Z1273,Z1273⟩,⟨Z2377,Z6870,Z2377,Z2377⟩,Z3324⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1481,(R Z5962 u82 82),Z1481,Z1481⟩,⟨(R u113 (R u83 Z2624 83) 113),(R Z7089 u88 88),(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,Z3644⟩,⟨⟨(R u79 Z751 79),Z5195,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,(R Z6363 u88 88),Z1786,Z1786⟩,⟨(R u127 Z2846 127),(R Z7262 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3980⟩⟩,⟨⟨⟨Z173,Z4761,Z173,Z173⟩,⟨Z1087,(R Z5413 u124 124),Z1087,Z1087⟩,⟨(R u122 Z2181 122),Z6739,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3210 122),Z7649,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4899 u124 124),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1305 26),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6915 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3433⟩,⟨⟨(R u79 Z659 79),Z5073,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1507 26),Z6019,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2694 u100 100) u124 124),Z7118,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3722⟩,⟨⟨(R u79 Z793 79),(R Z5248 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z6439,Z1871,Z1871⟩,⟨Z2896,Z7434,Z2896,Z2896⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4360,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,Z5315,Z981,Z981⟩,⟨(R u104 Z2013 104),Z6534,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R u122 Z3012 122) u124 124),(R Z7508 u88 88),(R (R u122 Z3012 122) u124 124),(R (R u122 Z3012 122) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4796,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5478 u38 38) u102 102),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2300,(R Z6795 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3249 127),Z7739,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z472,(R Z4937 u76 76),Z472,Z472⟩,⟨(R u32 Z1399 32),(R (R Z5801 u38 38) u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2527 113),Z6973,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3524⟩,⟨⟨Z712,(R (R Z5118 u38 38) u102 102),Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6155,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,(R Z7199 u82 82),Z2753,Z2753⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5354 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2108,Z6594,Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z7535 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z294,(R (R (R Z4859 u38 38) u100 100) u102 102),Z294,Z294⟩,⟨(R u32 Z1196 32),(R (R Z5589 u38 38) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2355,Z6830,Z2355,Z2355⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z518 15),(R Z4963 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5828,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2568 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3616⟩,⟨⟨(R u15 Z735 15),(R (R Z5161 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6222 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2802 u102 102),(R Z7235 u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),(R (R (R Z5388 u38 38) u102 102) u124 124),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2163 108),(R Z6717 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3163 127),Z7594,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,Z4883,Z349,Z349⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5663 u38 38) u100 100) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2384,(R Z6887 u88 88),Z2384,Z2384⟩,Z3359⟩,⟨⟨(R Z591 u44 44),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1494,Z5978,Z1494,Z1494⟩,⟨(R u113 (R u83 Z2635 83) 113),Z7097,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3666⟩,⟨⟨(R u15 Z759 15),Z5201,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,(R Z6387 u88 88),Z1791,Z1791⟩,⟨(R u127 Z2852 127),(R Z7290 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4767,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1091,(R (R Z5434 u38 38) u102 102),Z1091,Z1091⟩,⟨(R Z2214 u44 44),(R Z6749 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u122 Z3216 122),Z7658,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4903 u124 124),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1363 u19 19) u31 31),(R Z5761 u100 100),(R (R Z1363 u19 19) u31 31),(R (R Z1363 u19 19) u31 31)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6936,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3452⟩,⟨⟨Z678,(R (R Z5079 u38 38) u102 102),Z678,Z678⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z6047 u88 88),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R (R Z2699 u100 100) u124 124),Z7124,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3746⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5274 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z6454,Z1897,Z1897⟩,⟨(R Z2907 u88 88),Z7444,(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4192,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u83 Z950 83),(R (R Z5279 u38 38) u102 102),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨(R Z1922 u102 102),Z6471,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7486,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4775 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1096,Z1096⟩,⟨(R u108 Z2224 108),(R Z6755 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3227,Z7688,Z3227,Z3227⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R (R Z5784 u100 100) u124 124),Z1371,Z1371⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6947 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3463⟩,⟨⟨Z691,Z5087,Z691,Z691⟩,⟨Z1520,Z6090,Z1520,Z1520⟩,⟨(R u49 Z2719 49),Z7139,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4480 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z5324,Z986,Z986⟩,⟨(R u104 Z2076 104),Z6555,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R u122 (R Z3017 u90 90) 122) u124 124),(R Z7514 u88 88),(R (R u122 (R Z3017 u90 90) 122) u124 124),(R (R u122 (R Z3017 u90 90) 122) u124 124)⟩⟩,⟨⟨(R Z270 u38 38),Z4805,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1155 u19 19) u31 31),Z5490,(R (R Z1155 u19 19) u31 31),(R (R Z1155 u19 19) u31 31)⟩,⟨Z2339,(R Z6804 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3256 127),Z7770,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z492,(R Z4945 u76 76),Z492,Z492⟩,⟨(R u32 (R u26 Z1405 26) 32),(R (R Z5808 u38 38) u102 102),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u113 Z2534 113),Z6983,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3566⟩,⟨⟨Z718,Z5137,Z718,Z718⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R Z6178 u82 82) u88 88),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R Z2778 u38 38),(R (R Z7205 u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3826⟩⟩,⟨⟨⟨Z88,Z4680,Z88,Z88⟩,⟨Z1051,(R Z5376 u100 100),Z1051,Z1051⟩,⟨Z2116,Z6623,Z2116,Z2116⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7554 u88 88),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4865 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u32 Z1202 32),(R (R Z5618 u38 38) u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2367,Z6844,Z2367,Z2367⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z4989 u76 76) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1456,Z5857,Z1456,Z1456⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7080,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3632⟩,⟨⟨(R u79 Z743 79),Z5175,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),Z6302,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2814 63),(R Z7242 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3879⟩⟩,⟨⟨⟨Z158,(R (R Z4749 u76 76) u124 124),Z158,Z158⟩,⟨Z1080,Z5399,Z1080,Z1080⟩,⟨(R u122 Z2172 122),Z6728,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3177,Z7637,Z3177,Z3177⟩⟩,⟨⟨Z364,Z4890,Z364,Z364⟩,⟨(R u26 Z1291 26),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2398 u102 102),(R (R Z6903 u82 82) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3393⟩,⟨⟨(R u79 Z645 79),(R (R Z5040 u76 76) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,Z5990,Z1500,Z1500⟩,⟨Z2665,Z7104,Z2665,Z2665⟩,Z3697⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5213 u38 38) u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1813 u100 100),Z6411,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2874,(R Z7405 u88 88),Z2874,Z2874⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4256,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 Z961 83),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R Z2001 u40 40),Z6486,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),(R Z7498 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4783,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1112,(R Z5470 u100 100),Z1112,Z1112⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6782,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R u63 Z3237 63),Z7699,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4919 u76 76) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u83 Z1382 83),(R (R Z5791 u38 38) u102 102),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨(R u49 Z2511 49),(R Z6953 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3488⟩,⟨⟨Z702,Z5094,Z702,Z702⟩,⟨Z1546,Z6119,Z1546,Z1546⟩,⟨(R u113 Z2733 113),Z7160,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4580 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R Z5342 u100 100),Z990,Z990⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6570,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3024 63),(R Z7520 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z275,(R Z4811 u124 124),Z275,Z275⟩,⟨(R u32 Z1184 32),(R Z5497 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2344,Z6815,Z2344,Z2344⟩,⟨(R u127 Z3261 127),Z7784,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4950 u76 76) u124 124),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1411 32),(R (R Z5813 u38 38) u102 102),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2541,Z6998,Z2541,Z2541⟩,Z3579⟩,⟨⟨Z722,(R Z5154 u100 100),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2788,(R (R Z7211 u82 82) u88 88),Z2788,Z2788⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4716 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1058,(R Z5381 u100 100),Z1058,Z1058⟩,⟨Z2134,Z6667,Z2134,Z2134⟩,⟨(R u63 Z3128 63),(R Z7564 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4869 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1242 26),(R (R Z5622 u38 38) u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2373 u38 38),Z6854,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3317⟩,⟨⟨Z567,(R (R Z5020 u76 76) u100 100),Z567,Z567⟩,⟨Z1478,(R Z5887 u82 82),Z1478,Z1478⟩,⟨(R u113 Z2621 113),(R Z7085 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3639⟩,⟨⟨(R u79 Z748 79),(R Z5190 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1762 u100 100),Z6338,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7248 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3885⟩⟩,⟨⟨⟨Z164,(R Z4758 u100 100),Z164,Z164⟩,⟨Z1084,Z5405,Z1084,Z1084⟩,⟨(R u122 (R u108 Z2176 108) 122),Z6736,(R u122 (R u108 Z2176 108) 122),(R u122 (R u108 Z2176 108) 122)⟩,⟨Z3201,Z7643,Z3201,Z3201⟩⟩,⟨⟨(R Z378 u40 40),Z4894,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1299 26),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6908 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3399⟩,⟨⟨(R u79 Z656 79),(R Z5055 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1504 32),Z6007,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2671,Z7114,Z2671,Z2671⟩,Z3706⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5220 u124 124),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1822,Z6434,Z1822,Z1822⟩,⟨Z2886,Z7423,Z2886,Z2886⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u83 (R Z967 u81 81) 83),(R Z5308 u124 124),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R u104 Z2007 104),Z6498,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),(R Z7503 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4791,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5475 u38 38) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z6791,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R u63 Z3244 63),Z7727,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4927 u76 76) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R Z5798 u38 38) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u49 Z2524 49),Z6960,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩,⟨⟨Z708,Z5099,Z708,Z708⟩,⟨(R Z1550 u96 96),Z6135,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2744 113),(R Z7191 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4604 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1006 83),Z5349,(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2104,Z6587,Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R Z7527 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z285,(R (R Z4840 u38 38) u102 102),Z285,Z285⟩,⟨(R u32 Z1191 32),Z5505,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2351,Z6826,Z2351,Z2351⟩,⟨(R u63 Z3267 63),Z7815,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z512,(R Z4958 u76 76),Z512,Z512⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5818,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2547 49),Z7007,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3613⟩,⟨⟨(R u15 Z731 15),(R (R Z5158 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6202 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2797,(R Z7227 u82 82),Z2797,Z2797⟩,Z3860⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z4735 u76 76),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R Z1071 u81 81),(R (R Z5385 u38 38) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2143,Z6702,Z2143,Z2143⟩,⟨(R u127 Z3153 127),Z7584,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4873 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,(R Z5636 u124 124),Z1274,Z1274⟩,⟨Z2378,Z6878,Z2378,Z2378⟩,Z3325⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1482,(R Z5963 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2632 113),(R Z7091 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3651⟩,⟨⟨(R u79 Z754 79),Z5196,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,(R Z6366 u88 88),Z1787,Z1787⟩,⟨(R u127 Z2847 127),(R Z7263 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3988⟩⟩,⟨⟨⟨Z179,Z4764,Z179,Z179⟩,⟨Z1088,Z5414,Z1088,Z1088⟩,⟨(R u122 Z2182 122),Z6742,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3212,Z7650,Z3212,Z3212⟩⟩,⟨⟨Z390,Z4900,Z390,Z390⟩,⟨(R (R u26 Z1311 26) u58 58),(R (R (R Z5758 u38 38) u100 100) u102 102),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6932 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3434⟩,⟨⟨(R u79 Z660 79),Z5075,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,Z6022,Z1510,Z1510⟩,⟨(R Z2695 u124 124),Z7119,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3724⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5254,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1892 u38 38),Z6442,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u104 Z2897 104),Z7435,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4436 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R Z5317 u100 100),Z982,Z982⟩,⟨Z2029,Z6535,Z2029,Z2029⟩,⟨(R (R u122 (R Z3013 u90 90) 122) u124 124),(R Z7509 u88 88),(R (R u122 (R Z3013 u90 90) 122) u124 124),(R (R u122 (R Z3013 u90 90) 122) u124 124)⟩⟩,⟨⟨Z244,(R Z4797 u124 124),Z244,Z244⟩,⟨Z1129,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1129,Z1129⟩,⟨Z2303,(R Z6796 u88 88),Z2303,Z2303⟩,⟨(R u127 Z3250 127),Z7745,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4939 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u32 Z1400 32),(R (R Z5802 u38 38) u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2528 113),Z6978,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3528⟩,⟨⟨Z714,Z5124,Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6158,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,(R Z7200 u82 82),Z2768,Z2768⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4620 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5356,Z1025,Z1025⟩,⟨Z2109,Z6595,Z2109,Z2109⟩,⟨(R Z3068 u124 124),(R Z7536 u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4861 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 Z1197 32),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2358,Z6835,Z2358,Z2358⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z4964 u76 76) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5847,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z7042 u82 82),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3617⟩,⟨⟨(R u15 Z737 15),(R (R Z5162 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,(R Z6223 u82 82),Z1712,Z1712⟩,⟨(R Z2803 u102 102),(R Z7236 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3866⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4744 u76 76),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1076,(R (R Z5389 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u108 Z2164 108),Z6719,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3164 127),Z7602,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,Z4885,Z353,Z353⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5671 u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2386,Z6889,Z2386,Z2386⟩,Z3375⟩,⟨⟨Z618,(R (R (R Z5028 u38 38) u76 76) u102 102),Z618,Z618⟩,⟨Z1495,Z5979,Z1495,Z1495⟩,⟨(R u113 (R u83 Z2636 83) 113),Z7098,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3680⟩,⟨⟨(R u15 Z760 15),Z5204,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z6390 u88 88),Z1808,Z1808⟩,⟨Z2855,(R Z7399 u88 88),Z2855,Z2855⟩,Z4024⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4768,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1092,Z5439,Z1092,Z1092⟩,⟨(R u108 Z2217 108),(R (R Z6750 u82 82) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3218,Z7664,Z3218,Z3218⟩⟩,⟨⟨(R Z400 u88 88),(R Z4905 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1364 u31 31),(R Z5768 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2477 u44 44),Z6937,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3454⟩,⟨⟨Z684,Z5081,Z684,Z684⟩,⟨(R u32 Z1514 32),Z6054,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2700,Z7125,Z2700,Z2700⟩,Z3749⟩,⟨⟨(R u26 Z875 26),(R (R Z5275 u100 100) u124 124),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1911,Z6455,Z1911,Z1911⟩,⟨Z2912,Z7450,Z2912,Z2912⟩,Z4164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27595 ok27595)
