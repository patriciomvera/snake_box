import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s34157 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277139) (lf 7231970443788607258660) (lf 90117)) (node (lf 57727112241189) (lf 9150404794865009737744) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509461643) (lf 954865381221548084) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 1004411581708681284) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652990688889487364) (lf 13086654499) (lf 7453313361573549899818) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 1134992876326256668) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 9150593980134220103758) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138555110080724) (lf 7248535640) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 1237139) (lf 1008913530458210348) (lf 7231970454783723536440) (lf 1237139)) (node (lf 7010591510958326464662) (lf 8855274917277769089064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 6980100108) (lf 8120967257) (lf 8120967257)) (node (lf 1007735) (lf 945859281344233484) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 1135030264486920288) (lf 990895279094595644) (lf 1269903)) (node (lf 1564859) (lf 8855401020266358947884) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 1004410480183771174) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3391773) (lf 8117414150532183326740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3277149) (lf 8117459195324550135844) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 8265096187314162008080) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 981902372551442484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 122608700719172) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 954852740864573456) (lf 891806191687614506) (lf 11745222795)) (node (lf 7583637521) (lf 8855392004271011168284) (lf 7583637521) (lf 7583637521)) (node (lf 8929206032956583854226) (lf 8265123247394833252438) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781943) (lf 891794094777597964) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 119859854393396) (lf 891813887195267128) (lf 3959660571)) (node (lf 136901614297257) (lf 9150566937645734903848) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956382669815962) (lf 891794096455729172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 114355115524108) (lf 2023647) (lf 2023647))) (node (node (lf 1319069) (lf 6420223621556246741008) (lf 107759119564868) (lf 1319069)) (node (lf 1613893) (lf 1008901980485484590) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 105014769811498) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 909808495837659156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 990882085223497764) (lf 11074183301)) (node (lf 1417261) (lf 9298239956233342550032) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 8043735279319965663286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 111063492919370) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570256915) (lf 954870333855924252) (lf 8117396152626348228658) (lf 5570256915)) (node (lf 1089973376418857106) (lf 774711498374479912) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785941) (lf 9150666047623862812768) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 945846087204503564) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 954876383787122766) (lf 990893079266000952) (lf 51129237020685)) (node (lf 138001394393259) (lf 8855220876281263800364) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218715) (lf 122605479460884) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056865) (lf 7453223277486374420500) (lf 1056865) (lf 1056865))) (node (node (lf 88255274414894044227608610) (lf 7822194185559232315408) (lf 114356457766992) (lf 88255274414894044227608610)) (node (lf 127008023044231) (lf 9297996778346138517550) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 122607492595762) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 7453232293481722200100) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 3539321) (lf 882796792335859750) (lf 1384583)) (node (lf 59927477723173) (lf 8855211860285916020764) (lf 59927477723173) (lf 59927477723173)) (node (lf 123709085573265) (lf 8265105217603160948794) (lf 123709085573265) (lf 123709085573265)) (node (lf 1990867) (lf 122609505992784) (lf 1990867) (lf 1990867))) (node (node (lf 10182981059645553156114) (lf 963877533915988008) (lf 891810589734125618) (lf 10182981059645553156114)) (node (lf 1499191) (lf 7895990182247599030312) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 122607894986764) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227422780) (lf 909824986230177804) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 990895282651873428) (lf 1008923975214694486) (lf 8117459208518689669180) (lf 990895282651873428)) (node (lf 4094074925) (lf 7822257251347178405932) (lf 4094074925) (lf 4094074925)) (node (lf 139103053717661) (lf 105014367027236) (lf 139103053717661) (lf 139103053717661)) (node (lf 3318163) (lf 801722104512135188) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 9297942718657935556624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477237858288402502) (lf 8265123225404600696878) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 15503777959) (lf 122607895380024) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 7305712384087305895972) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 90119) (lf 3359063) (lf 8117414159328276348964) (lf 90119)) (node (lf 3825541157) (lf 8855274904083629555728) (lf 3825541157) (lf 3825541157)) (node (lf 14832722117) (lf 1116994970222805044) (lf 14832722117) (lf 14832722117)) (node (lf 15772246187) (lf 936856481008582724) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 774708755769425936) (lf 828755797172748330) (lf 1171471)) (node (lf 385069) (lf 9297978754052024352796) (lf 385069) (lf 385069)) (node (lf 102158438020456222074355730) (lf 8855401042256591503444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 122610311299164) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 1080971124496269356) (lf 8117414170323392626744) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9150512894450206359592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 14966161420) (lf 51133398212635) (lf 51133398212635)) (node (lf 909407) (lf 103361341259788) (lf 909407) (lf 909407))) (node (node (lf 1564823) (lf 6420169578360718196752) (lf 7674737355146901635140) (lf 1564823)) (node (lf 466977) (lf 9298140892434703007788) (lf 466977) (lf 466977)) (node (lf 1013431976714698912) (lf 122606687289382) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408159) (lf 7674728321559367811092) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3408225) (lf 909817291662245924) (lf 1597587)) (node (lf 129204361732267) (lf 8043744265628499492880) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858300559) (lf 1135024762163740724) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 1004418178912763974) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 936842188229836842) (lf 13892968591)) (node (lf 32439150206995) (lf 9150548916650155622428) (lf 32439150206995) (lf 32439150206995)) (node (lf 48933972369477) (lf 8855446079352376918102) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 81369766199308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 136352529055796) (lf 8117477220718175928376) (lf 10537361547)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 1004413777510744084) (lf 53332555816989) (lf 53332555816989)) (node (lf 1827007) (lf 120952453791756) (lf 1827007) (lf 1827007))) (node (node (lf 1843361) (lf 7600815242275805528080) (lf 7748569368537659473990) (lf 1843361)) (node (lf 14295801989) (lf 6863008546213539004462) (lf 14295801989) (lf 14295801989)) (node (lf 1925351) (lf 846774592856358962) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 8117513229723985657876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 6936804525309719674918) (lf 4765048839)) (node (lf 7315234859) (lf 7822176177757792567324) (lf 7315234859) (lf 7315234859)) (node (lf 5436465169) (lf 8043744286519220420662) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 111063493050442) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013707411) (lf 1008892084880695324) (lf 846774592386596914) (lf 12013707411)) (node (lf 31339638579221) (lf 7822194198753371848744) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832804037) (lf 105015977697340) (lf 14832804037) (lf 14832804037)) (node (lf 16980599019) (lf 90167201529868) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 1080977171206242382) (lf 990893080339775544) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 837764092583641132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733455517) (lf 860288694903832612) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018097) (lf 8117306064141126238228) (lf 17249018097) (lf 17249018097))) (node (node (lf 95119098552453) (lf 9150359758868735950864) (lf 115455969394770) (lf 95119098552453)) (node (lf 1035945575395639430) (lf 9150512897748741242926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876165) (lf 105015306715186) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 747687705076613156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92368641507460) (lf 3391869) (lf 891803992664358950) (lf 92368641507460)) (node (lf 103365704237220) (lf 6715398554930970476572) (lf 103365704237220) (lf 103365704237220)) (node (lf 16174948497) (lf 8043735292514105196622) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 115455096979538) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 1008913530189774888) (lf 8117504239017405317170) (lf 10537312403)) (node (lf 65424767508503) (lf 9150368779262130241576) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 107758515421196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599005) (lf 846777889042399244) (lf 16980599005) (lf 16980599005))) (node (node (lf 270351) (lf 1080981571400237142) (lf 909830484728037436) (lf 270351)) (node (lf 8389107757) (lf 8043708252224643252268) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 90166933577764) (lf 794719) (lf 794719)) (node (lf 3490055) (lf 7453313349478921994260) (lf 3490055) (lf 3490055))) (node (node (lf 100616656707719) (lf 954842291477315600) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519692063694914) (lf 9150593962542034059310) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121098345) (lf 1004411581171810364) (lf 8121098345) (lf 8121098345)) (node (lf 3244363) (lf 801730900605157412) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 7674728330355460833316) (lf 1106053)) (node (lf 101716168335525) (lf 7896134284241535614992) (lf 101716168335525) (lf 101716168335525)) (node (lf 13960298692) (lf 1080977167783411764) (lf 13960298692) (lf 13960298692)) (node (lf 68727060930605) (lf 107758515585092) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723147) (lf 79168327147536) (lf 846770195682263082) (lf 5301723147)) (node (lf 925743) (lf 8855274910680699322396) (lf 925743) (lf 925743)) (node (lf 133605361361107) (lf 8855419056655101018196) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 7248609375) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 7453367412465659838520) (lf 14429905047)) (node (lf 3825655849) (lf 8855392010868080934952) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439179) (lf 1004396185324437524) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 107758045659148) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 7822122127965194256400) (lf 909834882774548548) (lf 8191210140627507527822)) (node (lf 565315) (lf 9150666019036560490540) (lf 565315) (lf 565315)) (node (lf 876645) (lf 882810541734133802) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 882786897804951572) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 936838889694953508) (lf 2483134469)) (node (lf 102816082649227) (lf 9298122862643030704144) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 1135026961187029044) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 990900776048754758) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 1080953530431176720) (lf 93465736970282) (lf 5435957261)) (node (lf 92487031319405306755432466) (lf 9150566931048665137180) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 46734814781461) (lf 9298239994716249522262) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543862660726840) (lf 747687700647411724) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 936849883469054008) (lf 14698111123)) (node (lf 11584825526706189451290) (lf 783720896652492844) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 68725987057749) (lf 1004418175557320724) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067569) (lf 120953527566348) (lf 8658067569) (lf 8658067569))) (node (node (lf 352291) (lf 8264898028930557345808) (lf 945864779305205830) (lf 352291)) (node (lf 6912860231) (lf 8855256906177794457646) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 891817741525762098) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 81371108933652) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3457393) (lf 828753597881057318) (lf 1368199)) (node (lf 59926403964941) (lf 9150341751067296202780) (lf 59926403964941) (lf 59926403964941)) (node (lf 7584096337) (lf 9150666024534118629430) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541456) (lf 111057922941002) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013756563) (lf 774711505823563816) (lf 7305793456577180106802) (lf 12013756563)) (node (lf 33538930286629) (lf 8855211866882985787432) (lf 33538930286629) (lf 33538930286629)) (node (lf 990909030104334484) (lf 105014366601228) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315707) (lf 91266713174028) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 1008922875703066708) (lf 7748515319844572790844) (lf 121506572230805)) (node (lf 1548349) (lf 1008900880973856812) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1004410480049553444) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 7305676346494193844244) (lf 3162371) (lf 3162371))) (node (node (lf 8412490009117514285188) (lf 6862972500923845558288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047012421) (lf 8265096203806836424750) (lf 7047012421) (lf 7047012421)) (node (lf 7449944167) (lf 891817741928415288) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 7305676355290286866468) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033517067) (lf 3506557) (lf 936839988938145830) (lf 5033517067)) (node (lf 103365704237220) (lf 9297942725255005323292) (lf 103365704237220) (lf 103365704237220)) (node (lf 50033618231379) (lf 8043744299713359953998) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712098005) (lf 115455969452114) (lf 16712098005) (lf 16712098005))) (node (node (lf 14295474325) (lf 1135014319756378152) (lf 945853785262669874) (lf 14295474325)) (node (lf 11437512781245968695334) (lf 1008898681950601256) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5973401685) (lf 114355585286156) (lf 5973401685) (lf 5973401685)) (node (lf 17249050813) (lf 945857082320945164) (lf 17249050813) (lf 17249050813))) (node (node (lf 188431) (lf 1008926174237950042) (lf 8117504244514963456060) (lf 188431)) (node (lf 139100906021037) (lf 7896161321232462676012) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843423) (lf 860280998456541222) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 8117396136133673811988) (lf 3293453) (lf 3293453))) (node (node (lf 6715398561535624495238) (lf 1080943082922737680) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 9298276001523035996206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820840) (lf 103360469073980) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359055) (lf 7305739405685070168100) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 882795693897973796) (lf 1597573)) (node (lf 101166412513444) (lf 9150512881256066826256) (lf 101166412513444) (lf 101166412513444)) (node (lf 1695823) (lf 1008922871206674484) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 107759119622212) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956875) (lf 819744752043212816) (lf 882798991359115306) (lf 9731956875)) (node (lf 368657) (lf 8265069172313467502620) (lf 368657) (lf 368657)) (node (lf 133605361344659) (lf 9150593983432754987092) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 801722100888010764) (lf 16712130743) (lf 16712130743))) (node (node (lf 1515669) (lf 1135014320159031342) (lf 882806689014251576) (lf 1515669)) (node (lf 66524279119913) (lf 8855401018067335692328) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 846758100181942292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 108857557303308) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 8855139796094808195088) (lf 945863679793578052) (lf 6509830173)) (node (lf 1614019) (lf 837765192095268910) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 1004411579963850794) (lf 876611) (lf 876611)) (node (lf 3309861) (lf 891794097059708948) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 990882084149723172) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 8855446040869469945872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125297862) (lf 1117024657037197364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 122608834936902) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114359947894926) (lf 1134996725959720976) (lf 7453313365971596410930) (lf 114359947894926)) (node (lf 133603213598867) (lf 9150666010240467468316) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 9298167939321234718810) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018041) (lf 882795691481792524) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 945857082723811384) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 7822203208151649861676) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839366271999406669852) (lf 990873288258060308) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658034785) (lf 6789140490831622602772) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400995) (lf 6420241635954756255760) (lf 108858899759174) (lf 1400995)) (node (lf 47834057990151) (lf 7896044228741662457902) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 936853737799548978) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522871) (lf 6789149506826970382372) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 846767996390572070) (lf 11208417415)) (node (lf 4094009357) (lf 6862963500321660567580) (lf 4094009357) (lf 4094009357)) (node (lf 15101206735) (lf 8265096210403906191418) (lf 15101206735) (lf 15101206735)) (node (lf 7986896947) (lf 114355585351760) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 954870334661230632) (lf 882803390479368242) (lf 1220629)) (node (lf 11363464596172608782372) (lf 6715398561528040243240) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48934106587159) (lf 105014769303564) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298289549712696230074) (lf 93464394285068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 846764701413228692) (lf 1080980471888609364) (lf 7453376421863937851452) (lf 846764701413228692)) (node (lf 8389107771) (lf 7822239236948668891180) (lf 8389107771) (lf 8389107771)) (node (lf 15101304989) (lf 909817291058266148) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 7453286327881157722132) (lf 3252619) (lf 3252619))) (node (node (lf 56628003266567) (lf 8043564121643404345360) (lf 56628003266567) (lf 56628003266567)) (node (lf 5973352517) (lf 8265105211006091182126) (lf 5973352517) (lf 5973352517)) (node (lf 16040911047) (lf 101161445818424) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 765702103586127908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624369291) (lf 3408255) (lf 91266445148198) (lf 13624369291)) (node (lf 96218744414351) (lf 963856087936040988) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033483997203) (lf 8265123242996786741326) (lf 50033483997203) (lf 50033483997203)) (node (lf 16711983317) (lf 12818645080) (lf 16711983317) (lf 16711983317))) (node (node (lf 1237015) (lf 927836092177694764) (lf 97863783350322) (lf 1237015)) (node (lf 135802102669491) (lf 7822239234749645635624) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901719) (lf 6376062988) (lf 8120901719) (lf 8120901719)) (node (lf 1056891) (lf 101162317971468) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 1080987066810892384) (lf 945859282820808764) (lf 1319055)) (node (lf 138551150198956) (lf 9150539918246993887276) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843297) (lf 1004403883113906214) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 7453331363877431509012) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707295297670) (lf 7896026197850478526480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772377291) (lf 981884780365135924) (lf 15772377291) (lf 15772377291)) (node (lf 7315742763) (lf 122608163815484) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 828752497295687716) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 7305757420083579682852) (lf 155653)) (node (lf 3825541159) (lf 7600896307069098344464) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 963872580610506804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 909834889686761540) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605194) (lf 123158389325859) (lf 7674674290458467172394) (lf 9887652997286160605194)) (node (lf 1071961176664260750) (lf 6863008536317934354460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102157552558725185994768402) (lf 9298167932724164952142) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136355684057300) (lf 14966161496) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 1237127) (lf 1080958476085461027) (lf 7453331383668640809016) (lf 1237127)) (node (lf 9076653869361651925158) (lf 9150422822457658785832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 14966128652) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 103359999082508) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 1135039060579942512) (lf 990895279363031100) (lf 1564827)) (node (lf 1564855) (lf 9150548925446248644652) (lf 1564855) (lf 1564855)) (node (lf 106390194929471083827036192) (lf 1004411579695415334) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490077) (lf 846758100785922068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3293533) (lf 891802893152731172) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 8855391997673941401616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929432590) (lf 1008923970718318644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927759) (lf 909835989198389318) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706443) (lf 954870333050617872) (lf 891806191956049962) (lf 13892706443)) (node (lf 925713) (lf 9150539909450900865052) (lf 925713) (lf 925713)) (node (lf 8929206034056095482002) (lf 8855419057754612645974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 909808493555515404) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 123158389325876) (lf 891813888269008952) (lf 6107144219)) (node (lf 16711622839) (lf 9298140890235679752232) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1004411578487455764) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 990906273405468684) (lf 2023615) (lf 2023615))) (node (node (lf 10805813393) (lf 756683905725431824) (lf 107759388000324) (lf 10805813393)) (node (lf 6778691653) (lf 1080959575597154350) (lf 6778691653) (lf 6778691653)) (node (lf 1990885) (lf 105014769844266) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 8117504222524730900500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 90167202086948) (lf 13221666949)) (node (lf 3020251173) (lf 9298275985030361579536) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 8265096208204882935862) (lf 1712209) (lf 1712209)) (node (lf 8657969261) (lf 111057050468426) (lf 8657969261) (lf 8657969261))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 828760194950823986) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 6715389554328785485864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14295916741) (lf 9298240000213807661152) (lf 14295916741) (lf 14295916741)) (node (lf 8255332443) (lf 90165859352588) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569877) (lf 963883583041880142) (lf 101162049798200) (lf 51131384569877)) (node (lf 138001394393243) (lf 9150368781461153497132) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 81371108990996) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050873) (lf 7674584206371291693076) (lf 17249050873) (lf 17249050873))) (node (node (lf 88255274378863047984037892) (lf 7895981161854204739600) (lf 990906274210873424) (lf 88255274378863047984037892)) (node (lf 1035945575865442498) (lf 7822347324439237607470) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693637) (lf 105015306682418) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 7674593222366639472676) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3187075) (lf 882796793409601574) (lf 1187973)) (node (lf 59926403915789) (lf 9150359765465805717532) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595473) (lf 8265123232001670463546) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990835) (lf 114362027966544) (lf 1990835) (lf 1990835))) (node (node (lf 10182981059645083369476) (lf 981877088682983464) (lf 8117477217419641045042) (lf 10182981059645083369476)) (node (lf 31339772796967) (lf 8043564134837543878696) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 105015977410572) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 936846584397053964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282853224596) (lf 1008923977362178134) (lf 891816087292264508) (lf 990895282853224596)) (node (lf 4094074909) (lf 8855274919476792344620) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 122606553071652) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 801722104780570644) (lf 3326211) (lf 3326211))) (node (node (lf 100617059377319) (lf 819734300642934800) (lf 100617059377319) (lf 100617059377319)) (node (lf 1477237858288402500) (lf 8855419035764380090414) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 1108016365720617126) (lf 122607895412792) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457353) (lf 7674647265562168016932) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 846766896878944292) (lf 155655)) (node (lf 7046766629) (lf 9150422809263519252496) (lf 7046766629) (lf 7046766629)) (node (lf 14832771269) (lf 1135009369000722484) (lf 14832771269) (lf 14832771269)) (node (lf 1126030764498567338) (lf 1004417079266902084) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1140973575) (lf 878296495001272336) (lf 7453331375972059414570) (lf 1140973575)) (node (lf 385065) (lf 7822257242551085383708) (lf 385065) (lf 385065)) (node (lf 120410953392339) (lf 9150548947436481200212) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 120953527591004) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 107214061076526) (lf 846777891995222072) (lf 14429642899)) (node (lf 1515577) (lf 7896161319033439420456) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 738671709124853780) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093889000144529899614) (lf 891820483057057804) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1826967) (lf 702640710196887568) (lf 891820484265033796) (lf 1826967)) (node (lf 1056825) (lf 8855446056262632734764) (lf 1056825) (lf 1056825)) (node (lf 1153045214564941984) (lf 990896932522786854) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473695) (lf 7748515297854340235284) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 936838888352776228) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 8265105194513416765456) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967751) (lf 1008926169741606964) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 108864469663814) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 990885382684606506) (lf 7600842263877932630150)) (node (lf 63225878454323) (lf 9298122869240100470812) (lf 63225878454323) (lf 63225878454323)) (node (lf 48933972369429) (lf 9150593984532266614870) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710259417176) (lf 990873288056143884) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12550643867) (lf 138549404860468) (lf 909828286778523704) (lf 12550643867)) (node (lf 33539064487979) (lf 9150666016837537234984) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 936830092729516052) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 6980042764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813457) (lf 7822176171160722800656) (lf 936857580050448454) (lf 15100813457)) (node (lf 1026937276495052932) (lf 7822239238048180518958) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 882810542271004722) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 945837292856688660) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9666409167489918418951) (lf 3342701) (lf 7305739406784581795878) (lf 9666409167489918418951)) (node (lf 24741897609229) (lf 8043537106642709839900) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 8265105215404137693238) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541456) (lf 111057654505546) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 8117414167024857743410) (lf 14161191059)) (node (lf 33538661834789) (lf 7895981175048344272936) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330671253) (lf 105013292728332) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599003) (lf 801731996492808204) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663780156267462668) (lf 963886874261880899) (lf 101162318364728) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 954857684640104492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 860290893927120932) (lf 16980353243) (lf 16980353243)) (node (lf 17249018081) (lf 738671709728833556) (lf 17249018081) (lf 17249018081))) (node (node (lf 125905692598437) (lf 9297933711458680799248) (lf 120953259130968) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 9298086850338686091310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876133) (lf 97863783407666) (lf 1876133) (lf 1876133)) (node (lf 3375425) (lf 747687705345048612) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3416479) (lf 909818391173873702) (lf 1138699)) (node (lf 103365704237220) (lf 6862972507520915324956) (lf 103365704237220) (lf 103365704237220)) (node (lf 132506252353681) (lf 8265096221399022469198) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846315699) (lf 122609640079442) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 1080956280485314600) (lf 936846586007912498) (lf 14295408787)) (node (lf 30239992635415) (lf 9297942731852075089960) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 122608834625548) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598973) (lf 891813885987192844) (lf 16980598973) (lf 16980598973))) (node (node (lf 778273) (lf 1117010366271782998) (lf 8117477222917199183932) (lf 778273)) (node (lf 8389107741) (lf 8265069181109560524844) (lf 8389107741) (lf 8389107741)) (node (lf 778331) (lf 122606553202724) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 7674674278363839266836) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 963849490866274320) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175256455500754599946) (lf 9298167915131978907694) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642281) (lf 909830485197799484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260747) (lf 801730900873592868) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7748515306650433257508) (lf 1138821)) (node (lf 11342766245) (lf 8043708236831480463376) (lf 11342766245) (lf 11342766245)) (node (lf 14765654218) (lf 1117005965339246644) (lf 14765654218) (lf 14765654218)) (node (lf 110016824881924623630630956) (lf 122608700555332) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3154239495) (lf 89619861766160) (lf 7305793452179133595690) (lf 3154239495)) (node (lf 7583686673) (lf 9297996768450533867548) (lf 7583686673) (lf 7583686673)) (node (lf 133604958691475) (lf 9150566961834990714964) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130803) (lf 14966161512) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237141) (lf 1008913530592428078) (lf 7674728341350577111096) (lf 1237141)) (node (lf 8120639543) (lf 9150539916047970631720) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 860285395295158292) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 107759119400972) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 7895909104260166680592) (lf 936856480538820676) (lf 1318945)) (node (lf 581699) (lf 9298239971626505338924) (lf 581699) (lf 581699)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 882786898073387028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 945846087607533604) (lf 4630618117)) (node (lf 129205167055019) (lf 8265123208911926280208) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 1080987063388209204) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1004423676470984774) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728588) (lf 1080971122617221136) (lf 6936804531906789441586) (lf 10035389081661512728588)) (node (lf 102816619585683) (lf 8855446047466539712540) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076869) (lf 9298276023513268551766) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445145505848) (lf 765702099425329164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 8117504242315940200504) (lf 12550627467)) (node (lf 11585104750433446281258) (lf 6715398563727063498796) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332555767837) (lf 105013293285396) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 7248609292) (lf 8658067553) (lf 8658067553))) (node (node (lf 417827) (lf 8855193839290336739344) (lf 990900775847395398) (lf 417827)) (node (lf 5302181895) (lf 9150404811357684154414) (lf 5302181895) (lf 5302181895)) (node (lf 1925315) (lf 1004411580500721714) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 990873288862040084) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3482023) (lf 7453331373773036159014) (lf 1630343)) (node (lf 4094009381) (lf 9297915703657241051164) (lf 4094009381) (lf 4094009381)) (node (lf 6510223377) (lf 7896134307331279798330) (lf 6510223377) (lf 6510223377)) (node (lf 140753663541456) (lf 122609103372362) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161240211) (lf 878296496611885096) (lf 7674728338052042227762) (lf 14161240211)) (node (lf 33538930286613) (lf 9150359772062875484200) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 122606552645644) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 828755793682972684) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730843) (lf 1008922877850550356) (lf 882808886963765308) (lf 121508719730843)) (node (lf 4094124085) (lf 1080958476085526572) (lf 4094124085) (lf 4094124085)) (node (lf 139103322218709) (lf 891817740586237988) (lf 139103322218709) (lf 139103322218709)) (node (lf 3187075) (lf 7748398204264028389396) (lf 3187075) (lf 3187075))) (node (node (lf 1026913085091496068) (lf 7600842263873569800208) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352519) (lf 8855392014166615818286) (lf 5973352519) (lf 5973352519)) (node (lf 7047274567) (lf 1004411580903374904) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 7674611236765148987428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11476787339) (lf 3539325) (lf 945847187119161382) (lf 11476787339)) (node (lf 12617883812) (lf 819740897712701468) (lf 12617883812) (lf 12617883812)) (node (lf 63227757764691) (lf 8265105228598277226574) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980533461) (lf 120959097602136) (lf 16980533461) (lf 16980533461))) (node (node (lf 14295408773) (lf 783720904101576748) (lf 945853785531105330) (lf 14295408773)) (node (lf 11437512781245968695318) (lf 1080956277062271016) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526426882133) (lf 115455096930316) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224522429) (lf 101160975794188) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10551960966120767406094) (lf 1008926176385433690) (lf 936852083566051388) (lf 10551960966120767406094)) (node (lf 139100906021021) (lf 8043735273822407524396) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 860285396503117862) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 828743702276407316) (lf 3326221) (lf 3326221))) (node (node (lf 8486322024707362447522) (lf 1116971880478572560) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698537163) (lf 837769590141796404) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 990896933999181884) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 7453313358275015016484) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3178845) (lf 882795694166409252) (lf 1138823)) (node (lf 1400875) (lf 9298086833846011674640) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 1080980466318344244) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314358828) (lf 122608700686404) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731956871) (lf 878301992559493136) (lf 882798992432857130) (lf 9731956871)) (node (lf 925741) (lf 8855364982673246896156) (lf 925741) (lf 925741)) (node (lf 8929206034056162730178) (lf 9298167936022699835476) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880279) (lf 828743699054886924) (lf 16577880279) (lf 16577880279))) (node (node (lf 1515681) (lf 113262784528436) (lf 882806689282687032) (lf 1515681)) (node (lf 8120639529) (lf 9150548923247225389096) (lf 8120639529) (lf 8120639529)) (node (lf 8191345281055680184474) (lf 882810540257738772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 108858631045132) (lf 2056415) (lf 2056415))) (node (node (lf 270353) (lf 9150287701274697891856) (lf 8117513256112264724548) (lf 270353)) (node (lf 1630403) (lf 927837185984856110) (lf 1630403) (lf 1630403)) (node (lf 876579) (lf 936853737262678058) (lf 876579) (lf 876579)) (node (lf 3326245) (lf 7748542319452104507412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1220741) (lf 3309923) (lf 90166933520420) (lf 1220741)) (node (lf 8633859947400709554314) (lf 9150593946049359642640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8191291231262545068174) (lf 1135039055815114804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 936859785985917002) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1135014318145765392) (lf 7674674294856513683506) (lf 1204243)) (node (lf 837769598262853778) (lf 9298239962830412316700) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544200349672429731860) (lf 9150666044325327929434) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140754200477880) (lf 891802890870751244) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1286173) (lf 963877535123947578) (lf 8117513249515194957880) (lf 1286173)) (node (lf 103916399648923) (lf 7895990184446622285868) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441861148) (lf 1004423673115541524) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056889) (lf 6936714443421567451156) (lf 1056889) (lf 1056889))) (node (node (lf 1466531) (lf 774698304234946576) (lf 945866978328461386) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 8264979110216524578862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 1004418177570586674) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 6936723459416915230756) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 846767996659007526) (lf 13355901063)) (node (lf 7315365933) (lf 7822194192156302082076) (lf 7315365933) (lf 7315365933)) (node (lf 16174948559) (lf 8855392020763685584954) (lf 16174948559) (lf 16174948559)) (node (lf 7718199347) (lf 122609505861712) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 963862685005709347) (lf 882803390747803698) (lf 46732801187861)) (node (lf 11363464596172608782356) (lf 6862972514117985091624) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 48934106488855) (lf 122606955347980) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 93465468026892) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084564) (lf 1117009268907638868) (lf 7674737350748855124028) (lf 990879889489084564)) (node (lf 33539064504349) (lf 8043600165833586163756) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218653) (lf 1004413778584485924) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260675) (lf 7674647256766074994708) (lf 3260675) (lf 3260675))) (node (node (lf 56628540137479) (lf 8264925050528321617936) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047094341) (lf 8855401021365870575662) (lf 7047094341) (lf 7047094341)) (node (lf 16040911015) (lf 122607895248952) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 765702103854563364) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624500363) (lf 3473791) (lf 990883184466690086) (lf 13624500363)) (node (lf 131403384971431) (lf 1008892084880834588) (lf 131403384971431) (lf 131403384971431)) (node (lf 63227623530515) (lf 8855419053356566134862) (lf 63227623530515) (lf 63227623530515)) (node (lf 16980418773) (lf 6980100184) (lf 16980418773) (lf 16980418773))) (node (node (lf 3691175955) (lf 954857689941966892) (lf 990889781536456754) (lf 3691175955)) (node (lf 135802102669479) (lf 7896026211044618059816) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 14965997580) (lf 6510288981) (lf 6510288981)) (node (lf 1056887) (lf 882808885621522444) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 1080987068958376032) (lf 990895278289256508) (lf 1564833)) (node (lf 138551150198940) (lf 9298113870836938735660) (lf 138551150198940) (lf 138551150198940)) (node (lf 53332555800657) (lf 860290894061338662) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293461) (lf 7674692292762348781588) (lf 3293461) (lf 3293461))) (node (node (lf 1384489) (lf 8043600150440423374864) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 1080963973643681844) (lf 14698504331) (lf 14698504331)) (node (lf 7449960523) (lf 103361341546556) (lf 7449960523) (lf 7449960523)) (node (lf 3539279) (lf 8117396144929766834212) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 286725) (lf 3342675) (lf 7674692301558441803812) (lf 286725)) (node (lf 7046766631) (lf 7896044212248988041232) (lf 7046766631) (lf 7046766631)) (node (lf 14027415749) (lf 1008908577555300404) (lf 14027415749) (lf 14027415749)) (node (lf 16846250187) (lf 909834883244310596) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652997285959254020) (lf 734172510832263184) (lf 828755795830571050) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 7822239228152575868956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 8043744303011894837332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554707312852) (lf 120959097700444) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 1499287) (lf 1080958479508570156) (lf 7674692312553558081592) (lf 1499287)) (node (lf 9076653869361651925142) (lf 7896134297435675148328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 12818677772) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 990895278289027084) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 6198808649475800924176) (lf 103361341620284) (lf 1826971)) (node (lf 1564847) (lf 8265123224305089069100) (lf 1564847) (lf 1564847)) (node (lf 123709890896033) (lf 1004418176765280294) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 846758101054357524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3318163) (lf 891802893421166628) (lf 1597579)) (node (lf 102816082665643) (lf 9150539902853831098384) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300615) (lf 1080981565829988404) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 1004413780866187334) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 963859940119330832) (lf 936842186887659562) (lf 11745222791)) (node (lf 1466419) (lf 8043744272225569259548) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9150566962934502342742) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 936830091722391564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 131952334995508) (lf 7748542339243313807416) (lf 6107389979)) (node (lf 16711622825) (lf 8855446054063609479208) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817045) (lf 909832138022010900) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 114356189265932) (lf 1958111) (lf 1958111))) (node (node (lf 15100813469) (lf 6715371526736136437776) (lf 107759388131396) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 1116988373152989230) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 122606955888682) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 936830093333495828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 765703203097755686) (lf 13221798021)) (node (lf 4094009387) (lf 6346436651858344083484) (lf 4094009387) (lf 4094009387)) (node (lf 6510223439) (lf 8855392018564662329398) (lf 6510223439) (lf 6510223439)) (node (lf 7584194641) (lf 122609103208522) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 981874339434151964) (lf 828760195219259442) (lf 10134659219)) (node (lf 33538930286643) (lf 6862963506918730334248) (lf 33538930286643) (lf 33538930286643)) (node (lf 117112149942421) (lf 9298276029010826690656) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255135803) (lf 990882084149297164) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 1008919577168183374) (lf 101162318233656) (lf 51131384569869)) (node (lf 102816351084699) (lf 9297942734051098345516) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 122605479493652) (lf 14832853205) (lf 14832853205)) (node (lf 17249050865) (lf 7748371182666264117268) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274414891845003001860) (lf 8264916043329066860560) (lf 114356457898064) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 8265069182209072152622) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693605) (lf 97863514972210) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 747687704002871332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3219847) (lf 7674737338654227218470) (lf 1384581)) (node (lf 59927477723149) (lf 9297933718055750565916) (lf 59927477723149) (lf 59927477723149)) (node (lf 16175079633) (lf 9298167921729048674362) (lf 16175079633) (lf 16175079633)) (node (lf 16577880275) (lf 122609506025552) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371454885892) (lf 981891932425502760) (lf 909824988243640370) (lf 83418980840616371454885892)) (node (lf 31339772796951) (lf 8264925063722461151272) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 122608163454988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020088513050138345532) (lf 97863514603532) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 270363) (lf 1080981565829988387) (lf 891816087560699964) (lf 270363)) (node (lf 8389107765) (lf 9150422824656682041388) (lf 8389107765) (lf 8389107765)) (node (lf 9298167940976811344028) (lf 1004423674189283364) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3350935) (lf 6936804515414115024916) (lf 3350935) (lf 3350935))) (node (node (lf 96218610196615) (lf 837748699420852240) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 9298140893534214635566) (lf 1663051) (lf 1663051)) (node (lf 7584161895) (lf 882810542942093372) (lf 7584161895) (lf 7584161895)) (node (lf 3162443) (lf 7748434241857140441124) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3473751) (lf 846766897147379748) (lf 155659)) (node (lf 57728185999397) (lf 9297996761853464100880) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960239354052) (lf 981897974504865844) (lf 120960239354052) (lf 120960239354052)) (node (lf 68727060930667) (lf 945863680263340100) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154255887) (lf 783715955024183312) (lf 7674692304856976687146) (lf 3154255887)) (node (lf 7583686697) (lf 7896044218846057807900) (lf 7583686697) (lf 7583686697)) (node (lf 133605092925651) (lf 9298122900026426048596) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 122610311331932) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 878301994572759086) (lf 846777892263657528) (lf 12282159239)) (node (lf 3825655861) (lf 8043735271623384268840) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357961242) (lf 1004392886789505044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 936856480001851404) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 6715317483540607893520) (lf 891820485338775620) (lf 1564815)) (node (lf 1441222253529727008) (lf 9150593961442522431532) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 9445746397716005126304) (lf 105014501376038) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490079) (lf 882786896731209748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3473761) (lf 8117504231320823922724) (lf 1089541)) (node (lf 129205167038635) (lf 8855401004873196158992) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858267791) (lf 1080983764853276724) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 108858027212870) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 93465468403754) (lf 1187857)) (node (lf 63225878470707) (lf 8265123215508996046876) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995625029) (lf 9298167937122211463254) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259417144) (lf 81370839941132) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698127515) (lf 138551552344116) (lf 909828287046959160) (lf 14698127515)) (node (lf 32439015923739) (lf 9298239969427482083368) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294557) (lf 1004417076045676564) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 7248478220) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 7895963147455695224848) (lf 936857581124190278) (lf 303139)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 882803389875388466) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 990873288056700948) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171591) (lf 3285391) (lf 828753596807315494) (lf 1171591)) (node (lf 59926403964965) (lf 8264898035527627112476) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 8265123229802647207990) (lf 53331750412305) (lf 53331750412305)) (node (lf 17181843694) (lf 122609103339594) (lf 17181843694) (lf 17181843694))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 846774593460338738) (lf 12013723795)) (node (lf 33538661834773) (lf 8043555127638289121320) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832803989) (lf 81370235961356) (lf 14832803989) (lf 14832803989)) (node (lf 16980598971) (lf 846767993437601804) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 963886881576763476) (lf 7305793462074738245692) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 963864884029063212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 882810541331480612) (lf 14832853149) (lf 14832853149)) (node (lf 17248952545) (lf 738671709997269012) (lf 17248952545) (lf 17248952545))) (node (node (lf 774711505958748292) (lf 783705503489703952) (lf 7248609368) (lf 774711505958748292)) (node (lf 5436399685) (lf 7896161322331974303790) (lf 5436399685) (lf 5436399685)) (node (lf 15369543845) (lf 882810542673657912) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 6936741473815424745508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885787659) (lf 3441021) (lf 936839987864404006) (lf 2885787659)) (node (lf 11611226276) (lf 8855220867485170778140) (lf 11611226276) (lf 11611226276)) (node (lf 1080987069898670224) (lf 8855392031758801862734) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16309182643) (lf 990907373118521426) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 1116985077504344104) (lf 936846586276347954) (lf 117108525670547)) (node (lf 65424633258023) (lf 819747494782468136) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 111063492804620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 909828284765110284) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221207) (lf 1117010368419266646) (lf 909830485801779260) (lf 221207)) (node (lf 68723570810909) (lf 8855364991469339918380) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 90167202013220) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 7748461254658811691028) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360903) (lf 981863889644191760) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 9150666020136072118318) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584161833) (lf 1004413780195098684) (lf 7584161833) (lf 7584161833)) (node (lf 3293515) (lf 6936804524210208047140) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 882795692824231972) (lf 1204357)) (node (lf 12416524455) (lf 8265069165716397735952) (lf 12416524455) (lf 12416524455)) (node (lf 14765605060) (lf 1135020364117164084) (lf 14765605060) (lf 14765605060)) (node (lf 13429734148749317144620) (lf 990899676537126980) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301723143) (lf 79169333919760) (lf 7674728333653995716650) (lf 5301723143)) (node (lf 368681) (lf 7896134290838605381660) (lf 368681) (lf 368681)) (node (lf 133605361377491) (lf 9298140914424935563348) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 738671705165299724) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515671) (lf 1080971124630487086) (lf 7748515317645549535288) (lf 1515671)) (node (lf 3825639465) (lf 9298113868637915480104) (lf 3825639465) (lf 3825639465)) (node (lf 121510733439131) (lf 801722103908155412) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 107759387836428) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 8043483056850111528976) (lf 936856481612562500) (lf 2214830097)) (node (lf 614467) (lf 9298276000423524368428) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1004410480452206634) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 7453376399873705295892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 945846088681275428) (lf 2483200005)) (node (lf 129204361715851) (lf 8855419019271705673744) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717199) (lf 1117015860944044084) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 122608834904134) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 1116982327450206224) (lf 7231952437086679138354) (lf 14026940559)) (node (lf 133603213631667) (lf 9150593952646429409308) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076821) (lf 8855446081551400173658) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872528070709319761976) (lf 828752495148040204) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 936849884542795832) (lf 14698111115)) (node (lf 11585104750433446281242) (lf 6862972516317008347180) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725987057693) (lf 81370236518420) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056893) (lf 6125057704176870785044) (lf 1056893) (lf 1056893))) (node (node (lf 1351843) (lf 9150341744470226436112) (lf 108858631192646) (lf 1351843)) (node (lf 6912925767) (lf 9297978763947629002798) (lf 6912925767) (lf 6912925767)) (node (lf 1990851) (lf 909832140035276850) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 990873289130475540) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 7674692302657953431590) (lf 11208351879)) (node (lf 3020201997) (lf 6420241642551826022428) (lf 3020201997) (lf 3020201997)) (node (lf 7583965201) (lf 8265069188806141919290) (lf 7583965201) (lf 7583965201)) (node (lf 17181843664) (lf 945870277333106768) (lf 17181843664) (lf 17181843664))) (node (node (lf 14161436819) (lf 783718705078321192) (lf 7748515314347014651954) (lf 14161436819)) (node (lf 31339638464533) (lf 9297933724652820332584) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 105014500835340) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 882798990016725004) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 1080980466318344227) (lf 882808888037507132) (lf 121506840682645)) (node (lf 4094124077) (lf 1116987273641361452) (lf 4094124077) (lf 4094124077)) (node (lf 123709890928797) (lf 1004411579561197604) (lf 123709890928797) (lf 123709890928797)) (node (lf 3219847) (lf 7231925398996240449556) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 7822203192758487072784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047094343) (lf 9150539919346505515054) (lf 7047094343) (lf 7047094343)) (node (lf 7047274535) (lf 1004413779926663224) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 7748398213060121411620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 945847188192903206) (lf 13624270987)) (node (lf 1433647) (lf 837755296490618908) (lf 1433647) (lf 1433647)) (node (lf 47834460741651) (lf 8855401038958056620110) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980582629) (lf 120952655151192) (lf 16980582629) (lf 16980582629))) (node (node (lf 117108525670533) (lf 878297596391964716) (lf 990889780731117618) (lf 117108525670533)) (node (lf 11437512781245968597014) (lf 1116985074618105896) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6510288983) (lf 122609640030220) (lf 6510288983) (lf 6510288983)) (node (lf 16980353213) (lf 990893079265738764) (lf 16980353213) (lf 16980353213))) (node (node (lf 1319067) (lf 1080983768276009050) (lf 936852083834486844) (lf 1319067)) (node (lf 139100905906333) (lf 8265096202707324796972) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827031) (lf 1004400584578973734) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 828743702544842772) (lf 3490065) (lf 3490065))) (node (node (lf 8486285992611741450374) (lf 1134986279256490000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772278987) (lf 954863182198259764) (lf 15772278987) (lf 15772278987)) (node (lf 8255283307) (lf 990895278490615868) (lf 8255283307) (lf 8255283307)) (node (lf 3440975) (lf 7674674287159932289060) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3195229) (lf 7453376408669798318116) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 7896161305839299887120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43435743043599) (lf 1117009263874179124) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 107764958199876) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 837759150552727568) (lf 882798992701292586) (lf 11745239183)) (node (lf 335889) (lf 7896161312436369653788) (lf 335889) (lf 335889)) (node (lf 8043744303020015894674) (lf 9150666041026793046100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880247) (lf 846758097832804364) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165808402580) (lf 116561319460916) (lf 7453376419664914595896) (lf 101165808402580)) (node (lf 11511308765289750364200) (lf 8265123222106065813544) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956933029675162) (lf 882786897200971796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 108858899480588) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 9297861653864642740240) (lf 945863681135755332) (lf 6509830161)) (node (lf 1663171) (lf 954858784151732270) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 105014769680426) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 909808494495481876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3342691) (lf 90167201955876) (lf 1351813)) (node (lf 8633913990596238000266) (lf 9298167898639304491024) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297806) (lf 1135043453861691444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211053) (lf 945866978798223434) (lf 7584211053) (lf 7584211053))) (node (node (lf 3422724115) (lf 107212853116956) (lf 7748461271151486107698) (lf 3422724115)) (node (lf 1089973376620322978) (lf 9298275991627431346204) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785989) (lf 9298239996915272777818) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615723) (lf 909817289648668684) (lf 8389615723) (lf 8389615723))) (node (node (lf 18143888187405) (lf 1008913531397734458) (lf 945857083797553208) (lf 18143888187405)) (node (lf 138001394393267) (lf 8043564137036567134252) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890978005) (lf 105013293416468) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657969249) (lf 7231862348601457147924) (lf 8657969249) (lf 8657969249))) (node (node (lf 1351717) (lf 6715389541134645952528) (lf 111057654448202) (lf 1351717)) (node (lf 127008023109831) (lf 8855274920576303972398) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 105015306551346) (lf 7315726437) (lf 7315726437)) (node (lf 3326265) (lf 7231871364596804927524) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13356032135) (lf 3473785) (lf 7305793449980110340134) (lf 13356032135)) (node (lf 7315234829) (lf 8043555121041219354652) (lf 7315234829) (lf 7315234829)) (node (lf 14027448465) (lf 9298113878533520130106) (lf 14027448465) (lf 14027448465)) (node (lf 2023667) (lf 990906273606893648) (lf 2023667) (lf 2023667))) (node (node (lf 10182836931262867980292) (lf 963862690173468712) (lf 7674737345251296985138) (lf 10182836931262867980292)) (node (lf 11363464594523139899412) (lf 7600842277067709333544) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511432038939215151126) (lf 105015306240012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68726792364093) (lf 93465736462348) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 1135023667417153620) (lf 7748524327043827548220) (lf 8117414157133615939732)) (node (lf 68723570860085) (lf 8855256905078282829868) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353237) (lf 1004417077119418404) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 7748434233061047418900) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120685952419553314) (lf 8855220860888101011472) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047159877) (lf 9150548926545760272430) (lf 7047159877) (lf 7047159877)) (node (lf 16577781959) (lf 105015709335608) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 6789203550022498926628) (lf 3293509) (lf 3293509)))) (node (node (node (lf 909820593553129611) (lf 3506559) (lf 91266713714726) (lf 909820593553129611)) (node (lf 131403384971407) (lf 1080949679992504348) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 9298140911126400680014) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461781422292) (lf 14966128728) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 3691175943) (lf 963864889196724268) (lf 990889781804892210) (lf 3691175943)) (node (lf 135801968418983) (lf 8855256902879259574312) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769429) (lf 122610311200780) (lf 66526963769429) (lf 66526963769429)) (node (lf 1056879) (lf 909830483788398604) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 1117015863829921888) (lf 103361073053756) (lf 1826977)) (node (lf 1135011022429847708) (lf 8043744281021662281772) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106390194929471084095537232) (lf 882810541465698342) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326229) (lf 7748479269057321205780) (lf 3326229) (lf 3326229))) (node (node (lf 2751782949) (lf 8264961079325340647440) (lf 2751782949) (lf 2751782949)) (node (lf 15772246155) (lf 1116992771199516724) (lf 15772246155) (lf 15772246155)) (node (lf 8255266891) (lf 122608163848252) (lf 8255266891) (lf 8255266891)) (node (lf 3162451) (lf 828752498369429540) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 846766895805202468) (lf 548869)) (node (lf 57728185999399) (lf 8264979093723850162192) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832771275) (lf 1080966172666970164) (lf 14832771275) (lf 14832771275)) (node (lf 16846250155) (lf 1004413780731969604) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997286160605188) (lf 878287698908119056) (lf 8117396148228301717546) (lf 9887652997286160605188)) (node (lf 8781505959233624260750) (lf 8855256896282189807644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 8265105231896812109908) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555109966036) (lf 120953259155548) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 1761431) (lf 1080958476085649452) (lf 846777890921480248) (lf 1761431)) (node (lf 9076653869361651826838) (lf 8855364989270316662824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 7248535564) (lf 67626206978123) (lf 67626206978123)) (node (lf 974943) (lf 103361072824332) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 6346382602065745772560) (lf 7453376426261984362564) (lf 1237135)) (node (lf 499769) (lf 8855419034664868462636) (lf 499769) (lf 499769)) (node (lf 1153045214564942032) (lf 105014501244966) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359007) (lf 7305793440084505690132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3375457) (lf 909817290588504100) (lf 1335443)) (node (lf 96218878664843) (lf 9298113855443775946768) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405666967755) (lf 1117010363385823284) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 1004417079401119814) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 963877532305375248) (lf 936842187961401386) (lf 13892706439)) (node (lf 32439284441139) (lf 8265105201110486532124) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 9298140915524447191126) (lf 51133264076883) (lf 51133264076883)) (node (lf 2039929) (lf 945837291111350284) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 136350381572148) (lf 909828285704781880) (lf 10537361555)) (node (lf 136351858475176) (lf 9150593959243499175976) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 909808494965243924) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 114356457701388) (lf 1958079) (lf 1958079))) (node (node (lf 1319057) (lf 6862945479326081286160) (lf 909835982286176326) (lf 1319057)) (node (lf 15369674949) (lf 1135002771930906670) (lf 15369674949) (lf 15369674949)) (node (lf 1876131) (lf 860288695843356722) (lf 1876131) (lf 1876131)) (node (lf 3260715) (lf 936830093601931284) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3260781) (lf 801732000116785190) (lf 1105927)) (node (lf 3020251149) (lf 6420223628153316507676) (lf 3020251149) (lf 3020251149)) (node (lf 7583965263) (lf 9298113876334496874550) (lf 7583965263) (lf 7583965263)) (node (lf 7584161873) (lf 990902975072010314) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403094675) (lf 981891931620196380) (lf 7674692309255023198258) (lf 10403094675)) (node (lf 31339638579237) (lf 7600833269868454576168) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916693) (lf 105013293342740) (lf 14295916693) (lf 14295916693)) (node (lf 16980599027) (lf 90166933094412) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 990893080071340088) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 819749693805723692) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766869) (lf 860278799299035172) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050849) (lf 738671708655091732) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274414894044026257412) (lf 8855211853688846254096) (lf 115455700959314) (lf 88255274414894044026257412)) (node (lf 1035941177349128326) (lf 8855364992568851546158) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 122607492726834) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 8117315080136474017828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 3375485) (lf 891803991590617126) (lf 1384593)) (node (lf 103915460059301) (lf 783712100559470620) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206673) (lf 7896161339924160348238) (lf 15101206673) (lf 15101206673)) (node (lf 16577880243) (lf 115461539430482) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645553156100) (lf 1008898686447255592) (lf 909824988512075826) (lf 10182981059645553156100)) (node (lf 65424767508531) (lf 8855220874082240544808) (lf 65424767508531) (lf 65424767508531)) (node (lf 999917328870719638) (lf 107764957872140) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025498287898684) (lf 97863783038988) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 270359) (lf 1080981569252753494) (lf 7748542341442337062972) (lf 270359)) (node (lf 4094009373) (lf 9297996777246626889772) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 105014367158308) (lf 1826911) (lf 1826911)) (node (lf 3457287) (lf 7231952420594004721684) (lf 3457287) (lf 3457287))) (node (node (lf 127005338443943) (lf 927820693310439440) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979607051) (lf 8855446057362144362542) (lf 58829979607051) (lf 58829979607051)) (node (lf 7047258153) (lf 882808887433527356) (lf 7047258153) (lf 7047258153)) (node (lf 3195211) (lf 801730899531415588) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 7822347307946563190800) (lf 7046897705) (lf 7046897705)) (node (lf 120960239354052) (lf 1008919572671742004) (lf 120960239354052) (lf 120960239354052)) (node (lf 68727060930661) (lf 1004418178778546244) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301739535) (lf 878297594512916496) (lf 846770195413827626) (lf 5301739535)) (node (lf 385041) (lf 8264979100320919928860) (lf 385041) (lf 385041)) (node (lf 118211795902611) (lf 8265123246295321624660) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986798647) (lf 12818677864) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 878304193596047406) (lf 7305793459875714990136) (lf 14429642887)) (node (lf 66524279136309) (lf 8265096200508301541416) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 860278798225293332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 945863679390810124) (lf 2105591) (lf 2105591))) (node (node (lf 1826959) (lf 6862891436130552741904) (lf 7748542345840383574084) (lf 1826959)) (node (lf 1597507) (lf 9298167914032467279916) (lf 1597507) (lf 1597507)) (node (lf 1153045214564843680) (lf 105014501408806) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522847) (lf 8117450179329202356244) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 936838889426518052) (lf 1409392645)) (node (lf 129204227498123) (lf 9150548910053085855760) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967695) (lf 1117012562409111604) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 122608834773062) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973581) (lf 1008913528579162128) (lf 93465736839210) (lf 1140973581)) (node (lf 92487031301390908245950482) (lf 8855419025868775440412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995624981) (lf 9150666042126304673878) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259286072) (lf 81371108376588) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12550627475) (lf 954870335600754742) (lf 7748569360841078079544) (lf 12550627475)) (node (lf 67623924949035) (lf 9298275998224501112872) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 945837291984273428) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 120953259130892) (lf 8658067577) (lf 8658067577))) (node (node (lf 319523) (lf 8043537100045640073232) (lf 936857581392625734) (lf 319523)) (node (lf 5839118407) (lf 8264961095818015064110) (lf 5839118407) (lf 5839118407)) (node (lf 1892515) (lf 1004410480989077554) (lf 1892515) (lf 1892515)) (node (lf 3522869) (lf 81370840498196) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3408241) (lf 8117396146029278461990) (lf 1237127)) (node (lf 59927477723179) (lf 8855193845887406506012) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434513) (lf 9298140897932261146678) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175186128) (lf 111063493083210) (lf 16175186128) (lf 16175186128))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 846774593728774194) (lf 14161207443)) (node (lf 29140480991253) (lf 8264916056523206393896) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295802005) (lf 122605478772748) (lf 14295802005) (lf 14295802005)) (node (lf 16846315739) (lf 91266444738572) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186389) (lf 981901280086278228) (lf 7674728343549600366652) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 981879282806980652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 882795693293994020) (lf 139103053766813) (lf 139103053766813)) (node (lf 1157563659344281824) (lf 747678908983590932) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1026915284316102818) (lf 6715398548333900709904) (lf 120953527664732) (lf 1026915284316102818)) (node (lf 5973270597) (lf 8043735274921919152174) (lf 5973270597) (lf 5973270597)) (node (lf 1892455) (lf 882806688410271800) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 7231889378995314442276) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033271307) (lf 3473789) (lf 8117504232420335550502) (lf 5033271307)) (node (lf 12617883818) (lf 9150368772665060474908) (lf 12617883818) (lf 12617883818)) (node (lf 1728595) (lf 9298113889528636407886) (lf 1728595) (lf 1728595)) (node (lf 16980582643) (lf 122609640210514) (lf 16980582643) (lf 16980582643))) (node (node (lf 10537312389) (lf 1134999476013858856) (lf 945853784188928050) (lf 10537312389)) (node (lf 11437233557518980268054) (lf 954855485616848936) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 53332287348821) (lf 111057050353676) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249050845) (lf 936849882931986444) (lf 17249050845) (lf 17249050845))) (node (node (lf 778267) (lf 1135024766928781398) (lf 936852082492309564) (lf 778267)) (node (lf 103916399599773) (lf 9298086849239174463532) (lf 103916399599773) (lf 103916399599773)) (node (lf 778319) (lf 122606553235492) (lf 778319) (lf 778319)) (node (lf 3260685) (lf 828743701202665492) (lf 3260685) (lf 3260685))) (node (node (lf 127005875364007) (lf 1008885487811067920) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 9298239972726016966702) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121032745) (lf 105015977639996) (lf 8121032745) (lf 8121032745)) (node (lf 3342667) (lf 7231952429390097743908) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 8117450188125295378468) (lf 1335429)) (node (lf 12416524453) (lf 8855364976076177129488) (lf 12416524453) (lf 12416524453)) (node (lf 14765654212) (lf 981901273039798324) (lf 14765654212) (lf 14765654212)) (node (lf 13429788193594314407980) (lf 107764958167108) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5301985295) (lf 107212047810576) (lf 7748515309948968140842) (lf 5301985295)) (node (lf 3020234769) (lf 8043708243428550230044) (lf 3020234769) (lf 3020234769)) (node (lf 120410953375891) (lf 8855446078252865290324) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 747678904554258444) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319061) (lf 1116999921649516590) (lf 882806687940509752) (lf 1319061)) (node (lf 8120639541) (lf 8265105207707556298792) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 860288693830090772) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 936857579513495564) (lf 2056439) (lf 2056439))) (node (node (lf 270365) (lf 8264843985735028801552) (lf 936856481880997956) (lf 270365)) (node (lf 680003) (lf 819750793317351470) (lf 680003) (lf 680003)) (node (lf 942187) (lf 891817740988891178) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 891794095985967124) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 945846088949710884) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 9298140877041540218896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405532684431) (lf 1135030259721961524) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 108864469827654) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027071633) (lf 1116999919636250640) (lf 7305739413381651562546) (lf 14027071633)) (node (lf 133602945163411) (lf 9298167905236374257692) (lf 133602945163411) (lf 133602945163411)) (node (lf 48933972254741) (lf 9150593986731289870426) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130745) (lf 846766893925957644) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698373275) (lf 1080963977066709046) (lf 936849884811231288) (lf 14698373275)) (node (lf 11585104750433446215706) (lf 7600842279266732589100) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725718556701) (lf 122605479329812) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 6567779561946705330196) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368227) (lf 9297915697060171284496) (lf 108858899628102) (lf 1368227)) (node (lf 5839052807) (lf 7822257252446690033710) (lf 5839052807) (lf 5839052807)) (node (lf 1990819) (lf 909824987639660594) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 81371109064724) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 8117414160427787976742) (lf 13355835527)) (node (lf 7315234853) (lf 774704901304713244) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192721) (lf 8043735281518988918842) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 1004418179583852624) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 92369915904040) (lf 882803389405626418) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 783718697629237288) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254355) (lf 122606686879756) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846119099) (lf 891806189405683724) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 1080980469741125716) (lf 882808888305942588) (lf 121508719730837)) (node (lf 4094124061) (lf 1135001672419278892) (lf 4094124061) (lf 4094124061)) (node (lf 16980386013) (lf 909832139095752740) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 7305712375291212873748) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 7895990169053459496976) (lf 1368103) (lf 1368103)) (node (lf 7047159879) (lf 9298113871936450363438) (lf 7047159879) (lf 7047159879)) (node (lf 6912794663) (lf 105015709204536) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 765702102512386084) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11476885643) (lf 3383707) (lf 990883183661350950) (lf 11476885643)) (node (lf 3154468903) (lf 954848888547082268) (lf 3154468903) (lf 3154468903)) (node (lf 63228026200147) (lf 9298122896727891165262) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980582613) (lf 122610311200856) (lf 16980582613) (lf 16980582613))) (node (node (lf 954848892909928580) (lf 819749701120606252) (lf 97863514914866) (lf 954848892909928580)) (node (lf 101717107957927) (lf 1134999473396023336) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 12818513932) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606779068) (lf 101162049536012) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319063) (lf 1135026965952036954) (lf 945859281747066940) (lf 1319063)) (node (lf 103916332482716) (lf 8855392013067104190508) (lf 103916332482716) (lf 103916332482716)) (node (lf 1827023) (lf 860288695038050342) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 7231970434992514236436) (lf 3178773) (lf 3178773))) (node (node (lf 8486322021408760414342) (lf 7822239221555506102288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 963870381587218484) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 105015977771068) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 7748461263454904713252) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 891802892078989348) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8043735258429244735504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100948774286038799349235726) (lf 1135023662652096564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 107759388057668) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 7674737340853250474026) (lf 13892722831)) (node (lf 925737) (lf 8265096193911231774748) (lf 925737) (lf 925737)) (node (lf 8929188018558074372242) (lf 9298239993616737894484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 882786895388639244) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 117660831105076) (lf 7674737348549831868472) (lf 1269787)) (node (lf 12416639145) (lf 8855419032465845207080) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 1004410478975811604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 945870276460675084) (lf 2023663) (lf 2023663))) (node (node (lf 794657) (lf 6346436645261274316816) (lf 990899676335767620) (lf 794657)) (node (lf 1728707) (lf 963865983540690990) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1004423674591936554) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 909808495569223700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3211625) (lf 990882084955062308) (lf 1613957)) (node (lf 8633913991695749628042) (lf 9150666003643397701648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125265038) (lf 8265069186607118663734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 1004418179181199434) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 828760193877082162) (lf 5570207763)) (node (lf 1089971177395601554) (lf 6420241649148895789096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832804051) (lf 9298276025712291807322) (lf 14832804051) (lf 14832804051)) (node (lf 8389615707) (lf 936838887815544844) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 945857084065988664) (lf 33537050976269)) (node (lf 103916399583387) (lf 8264925065921484406828) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 81370840555540) (lf 15101305051) (lf 15101305051)) (node (lf 1056881) (lf 7305649324896429572116) (lf 1056881) (lf 1056881))) (node (node (lf 88253503491431971867082756) (lf 7600833256674315042832) (lf 114356189331536) (lf 88253503491431971867082756)) (node (lf 127007486173319) (lf 9150422825756193669166) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258181) (lf 97862910935090) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 7305658340891777351716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187975) (lf 3506553) (lf 7674728331454972461094) (lf 1187975)) (node (lf 33538124849165) (lf 8264916049926136627228) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353743) (lf 8043744288718243676218) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056435) (lf 114356189388880) (lf 2056435) (lf 2056435))) (node (node (lf 10182981046450943836164) (lf 963862685005930536) (lf 891810588660383794) (lf 10182981046450943836164)) (node (lf 11363464596172608667668) (lf 7822203205952626606120) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 103367511432038939215052822) (lf 122607492284428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227553884) (lf 882803388063301644) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 990895282853224602) (lf 981902379597906006) (lf 891816086218522684) (lf 990895282853224602)) (node (lf 68723570860061) (lf 9150404810258172526636) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832803997) (lf 1004418176631062564) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 801722103438393364) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 9150368766067990708240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159889) (lf 9298122879135705120814) (lf 7047159889) (lf 7047159889)) (node (lf 16577781927) (lf 101162049855544) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 6936777502612443775012) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957921293) (lf 3539327) (lf 7305739408983605051434) (lf 24740957921293)) (node (lf 855780147877691534) (lf 1116978477548339228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618214931) (lf 8855446074954330406990) (lf 50033618214931) (lf 50033618214931)) (node (lf 138555110080740) (lf 12818677848) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 5838921751) (lf 1008900885470511148) (lf 97863783481394) (lf 5838921751)) (node (lf 135801968418967) (lf 9150404808059149271080) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901717) (lf 12818645004) (lf 8120901717) (lf 8120901717)) (node (lf 1056863) (lf 936852081955274764) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 103361341489212) (lf 1269911)) (node (lf 138551150084252) (lf 8265105209906579554348) (lf 138551150084252) (lf 138551150084252)) (node (lf 106390194929471084095537184) (lf 882796792805621798) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3375389) (lf 846758099712180244) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174565) (lf 8855256889685120040976) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 1135007169977434164) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 891820484734795844) (lf 7181262891) (lf 7181262891)) (node (lf 3227987) (lf 828752498637864996) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p34157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139e2ba84e68b1715c42c545218ae6148228ec5730a39146e2b9851a8a3f15cc28f45898ae216222c3c5710b0d16362b8858ca5af0e6c96b52d186464b42951c39f25454a460dc9290a5c7172c92e5273836a49ca90fc575243d49160dd9244a44f0e0c91352e190d621a4370428383e207dc2ed82828f131e240b952df8b5619fa96ec1072565203e418880e8f6b216c3da52db8c5a193296cc12b02b14b5e02e85e107954b5605280a100554b4e2d6802103e94b461c18699020a0c12967c5690e8215fa24fc39f093d4b361c2809d0ca94b2e0da803d254a167c0e852c9832e0d5c0908146a58f04d404c8190a56f1ce427e8533256e4b160cc8833028e1e163ea8784a5874b0c4cf829b13654b0e14c82a315a14b0636683488b0715a42c143ab807e0eaa95fd1a11f5e12e48e552bd8c52189c2dc52bb8706041418052b99056216642d8858a56f15a40cc85330afd127e336849ea56b04a40ac52b38aea47b4952869f09d5127e06a849ea5630e7430485b886970e041a552af834205fc0ae52ad81961282955d2a125494aa695484ad094e4052954d0330966404a6afcd651abe129c6b152a78e221bda952c05103ed4a8e2b9857509354a862ef85db0e550abe0d982aea53f0e7c065849ea53b1b341a5524b8e8a492a94dc39f093d4a660828306a52f068c1b9856325250d361c0834ca52b0e04366834ca52704ac0af52918c1201ec11e528f8e5e1b82946c1a301710a161c2828483ab06d42e581d4843b06c4036821ca5170a04944c6350c6216e2943c1b100da08820e1c25103854a1651d807f15694a0e2018427082d4a0638b870d0d7549fe39886e0a4fb041c274527b8702197c331834ea3fb0e542ff91fd24ed49e60199274a4ef06c40388220a4eb170c1d241c38b8617e41c881b100da00cc11081c307491f7641287dca4e7173402281d2a4e3172c33f526fa436038a3bdc8250ef51df63e4877ca4db16a42d586d8a3db17848f6526b81b6051a934c4fd0afd499e39a838ca4cb1eac3bb52638d8e1d0c3955261873615dc2ba83caa4bf01c410f47ab90c61eaa92ec1b50082074a92dc0d509450ade0158109056e0c1292cc57523e200ac0938190a4af20a43c0c86b0f011b1e36486c70b714956300863883a306d40e841f5836e07d28f6c1b723d910f62bb80a90879494e36784910a3949463e8882f906220ba927c6c5024a0cd2926c3810daa492e313872aa49315c42aa858aa48f15cc1c086d70e55491633680d5057d058e32e85b90d2a1a0a0b0c16102ea058a91dc59d24761862921c5c10389490603b85af0b5a16a411f812f005548fe316865080d701ac8a148458ec21e523acc759108a185291ec5a50b3e0f1a91dc84110c620d2914d2290f2948e61058ff8a46f06b40188263038d48ce2fb8614a45717e412886148ef3068408e475d8fb61d743bc80de8fcb0f4488b47a38fb21d8642a88448ea709dc84241c3a4561e8a035c06b0b963fe42e4911700720e440d691450b76169c2d285a10b3e0f6c1e89233226244847b78053078e106421291270bee1d843a990850416070c0e2824104c20b3c11e9107067242fa3a9c5f700e209341f691d90fca17b43a988410c2901ae2e4806b222d48d610591d88ec31d847b792338b92445c8a185a70b4a167c6eb8ddb07b60f44898912100a60f1c01d842d0056045c06247618f321d843ee87910ea61f942e491170722450c2d2859f2466449c1e8912100a60f1c20c83ed00de3bca919c5c9222e450c91984b92282101c1ed9130a467172c7fc85c9222e00e41c885bb0749489e3518111060901ae0359233224d01ae03580331de501ae1c885bb0b3e01ac012801b0b9645148a18ff90bee0f449139121078e10641f687e50ea61e4442091d90bda1852919d23322420f448a152338b3e009400d83c7084a48c6898922f87b6450a916c7e52457218c3eb52298eb22114912522784c63bca912c6410c29488e3f288630f21488608b81130321487e351811109d14876072921b8f2e48664268778a42f1f94431876aa42b0504043521388b6484631586508cab18b4142461b8d9614722c7c5710b1d185e30d85910c2d193e32787110ca9483e2fb8618818b031c0628190887b18dc21e520d870a0a0a905c5770c6e11028f1c1bb23c54806003800124011e862bb843c8ecb1d943d0486590ca1e8a904c8630fc9481e43187a2a40b001400085f9043d20fe08381908f7b1d943de48018eba20023aac755107d1f863aa87e0a40717348fa52018bee0fb28ffc7e910aa1ffa8fec3ed0fda1ea28fdc61923f31f94432c86310811e7e432879e84ff0e1413f47ed8ec21fb23cec8630f3947de1cc83aaa3eb06d40ea51f38346056a8f8c10b021e00aa084c10d021200aa081c103020200aa8f7c6cb025a14728f6c05d03ed47ae3df887710cd1a1e38a8711044e0a0a340c6870b461a0257fc317061a0c5457f4edd84ae09541218edca3d340f412e8ec2a3cf479c25384b32229479e88b84ad2271479632386452295478e0648663057d47860bc818102bd477e1ef9154a3b306b40e149158e2a1c34095834a9167476448a828f1165477614882a313a1476e32286472309476614882a3111d475e02a80590321475614882a313bd474e389870d026e14727d4c4a909663ea28e8c19f0719) (ReplayFast.packedGroup 6 0x2ff69a6933117fa1d340d29298a5fb21343e65299a53211949a64bfda66206845fe8c1c984f1f8c4164c1d8c9e4d325fed36513e630d414c8b55051e2e940ce8bfc982703bc074802a97fb4d343a0835108b6304c60e8583105620cc40587d323a20c2c9a692db070a4d3499892fd1252249c38787130d0e4d845fe9347184e041c9b3814f01de03a496a8190a6cf056c0c0806500c249629b2d33113e630d414c8b5506ea30f41b78c090d821d040ce83510a464d8e99f8580a6c3078c18381870ca94d7e40584dea6bb04b498a4c1da6624bf4494892709f630749878127025201949adc06100554d66245927ca6af1d54421535588d2193a9a9c27f050a18c411e533b8f361f7a998d331267548fe232923ea63b1d1498e5331a6624d3497fc745051e4bfa9a8c2290c154d3e0848306a69b4cf461c534b812e108a999d33318714cc6998837ea6931b5c2905331a6724cf461c8a7f187a4cc41bd864f13e630d429a87330332110c2c0882b051e202c5d2862d265a02a460992fd044a0a040f18bfd030e06040f38055078e4d1c61392db0e1e1c3499584eca68f13d49a2c3af26871a4407f84dea6831b0429a8733267f4b84414533d85464cee4f9933980ce4bf299bc10506091a3e34782aea6634cc461c933588ca193a998d33126670a8c4f953318356119c05c809d05222e92997c6d1025e0ae41a7532d844a4832995d245069d42be1d5840308211e163c288729db33b6413190aea5fb2bd414e92fd13e54ca611f826ca64f069c05c4c2f8a4630ba992c05103e930be36087330a9a30bc092833726471efc990c8670dc14c7e22989f2a5674acc2c0531d88ca155c2c3531b8aae163298cc1a52531143e091852f0d7e143a98bc7c910e14c561f9851ea627098c91b9311908a1862987c1a101e2056a986c3f700f94c2e1f9843ca613027c05c5307813a4832982c03d03a54bf657a829f187211a497e5303813a4bc2980d2510b014bfe96d8ba4a5fb2bd414f92fb8c9e30e297cc1ab08ce163297bc3af07c14bd69348068a5e7048c35f84710a194bc6316920ca5df18dc90652ed8352162a975c09d00d14b76233858ea58f1afc28652b38dc64aae4268828a53315642c6528b8fba1e2a941c0eb023949d641b8826a4d3013402781908ebf1d7c3c5525f82e620e2925c03d0399490e39985350afd48563168280a3fb1f1c419487f81aa19b4160487d8022007407b487b873a4a0a15bc383056d0a0e0db828290f306dc96e487787064a6243ac385251521ae0db92aa90d306dc95948638e7249a242dc02f242921562b992c690a71b24925483180e247f2412c39124e9205e2ff925e8fab06b492141bf835a06fa110c1b10441088e0d88222843f06c410f43f1872a0fc22c0c5690b0107860d781e083bb06bc0ee41df835e077a1f6c39507d907160d681c4838306b40e041c7835a071a158c1b305610e961c883a4890b0e5c24243bb87260eea240c397090112261cb848889070e5c241450f8ad6143a210c56f08411da63ea87688fa71f543e947c78faa1f1a3dcc7d50f711ebe3ea87ae82e720c40b9404b9062012a3c1c8310f051fe641887f88f9320c440b477590621dd2007c7c9001d1e6e3e4879a8ee71f243b9475f904a1d7a411c82510451dc6412877090072094401476390a61d8a428c85310a11fde42987f68fc7214c3f147ad90b61eb2405c85b101521364358868902b21ac40a480790d6201a3e0c86b0f8120de43b88368ecf21dc3b3481390ee204a404c87710111fc643b87f08f7f21dc3df47b190ee1ec2410c84d10411eee42687ba903f215440f47e990aa1fa23b6c8550ed91e3e431878e8ea3218c3a847fd90c61ff2385c87b0e1520f643f870a907721e4385483990fa1c2a41bc8750e15167641c859c906b20dc2ce478f906a16723c6c83d0b391e2e41d859c82e71e340b947878f1605ca3b4c78f02e51d9e3c3817280971da402547638ece012a007c763001d1d7e3af800e8eb71d6c00747578eae003a3a8c751001d4ba60cc85690b0220a443588690d821b82973c40325cb109420b450d8ad6143226ec56d09b9137e2b684de883f15bc20f44238ade108a1f5c39507d50fbe1ca83ee87d30e541f44487872e121a2bfc5690afd15f62b4857c9f5312dc7d452cf833e4b3a965c21325954b061c092c087570e641d5461b8ae6186a953c719254d4a960db92a4a4fb15d493e52b183724ac294ec38125394ab61cf92aca4ef17fc93b525b8cda496a91bc5c5246d49260d29248a47b014c91e52538ae6494a32ac3850ca947be2a791ee85030e141404287870a0a1a0e9c1b503a507360da81cc839f06d40e744418aee110211bc1b9046d08ee0dc823a847306e411c45198ae61462201c39d080510ee2bb843a887315dc21c443f8aee10fa181c38306050c1e1c1830686130e0c184449b873e126a1a7c381069d0d261c08348868f0e041a341f7836e07da0f9c1b703e507e60db81f8847b06e411e42bb83760aea15fc1bb057d128e1cf84a2893b0e7c24e41f1836e07c21e4c39b079113b62ba84ec89d715d427544e98aea13a2180c38306010c161c183048d0f028434342c383760b0a15ec1bb05790b060dd82c0847f06e411f43cb87360f2a1e3c39b078d0f0e1cd83c2878b0e6c1e244a1873e1282272c57509c9)) (q (ReplayFast.packedGroup 6 0x35c426694590ac650ec3408325070e35daa2cd4391a8e01042e591f507020e1407b8023047e51642d886db0d09517619585f9250d516612094590c2d2a2638e83810e2a05ec0c183830a46051436e815f0dee2a2454982a71501516ea1c8d470082172c8fa82671ae209046c785f90ee6212ca2c86150b8647846be54598c823632a23c76d0f2950e6a1a8d732872511aa1fc043287d511e6c694471b0f35f41ee8d86a8ab29d41ac8a80855b0ab43c75447a8921294a238d8ca8a71e4c3aa87950ec2170412b864128a9511ea29943b03f604646879447006a1f56071921b0fa9515e32081c10f2a1e4c3b0875528ab18542ca85f0a87b00d4a1e5453a87606f410c545189f2196c0618484a87f17248f0543da4de0712a1dd4371a8e50ec1c1943d15da0e14a1f544f87021864042944d8db604ec1bd544b808647daa1fc28b172d50f6a1b8d47287e361c08c8d0f289650f42e08d8ca897129425b8d7d289317241d5543da87e04646879447286e351c01a943d01c648643cb81c5286e351c1058d8ca88f0e041c180bb017a0aec6b9544586222bbaa1fd43f28871c5439186baa8831984956543fa87a0e0c4938327062635daa1ed43b286e351aa1dd4351ae650e616382cf1aee04646875437807a172c0e9543587020e0ca19c663057950c61c18385285f01440f8541188be5042a16c36524cd50ae3608836a85305e40c08158a84f0d6407f8691054e0c3417992670f621f2aa12d33b23b1508e0dc81b7050150863a4864c8ccf19ac333541f8d1a0a9c18782f0a83b1b04371538b80564b549c541bf806a06faa0dc6730cf64a22a0cd20d050a08a40f385b8a82f06a4083858b0e1e13aaa0ac68b09f21aaaa09c1ab08d650463a6858e8b3b20042ce540f8e1e1c7c32653bb8a4e1afc399819926d20db499f480d833a023c9dd85828dfb023c40688090fee209c21186fd27ed503609b86d70a394eb639993aca817026404d802aa8131554a03c74b27f55016094812716ab018c5aa531b83521d1c98d540382421b0419a540186e24a529ffc6a106114ff639985270b014fee0d2858aa7f31d2c9c653f7833a114c2c153f58d2203fc17a53f38f6a1f0a9f8c7c110751e363cd878c962b14d458a4a9b88a2111454d53ef84ba095c76353ed84ba095c75a53eb9df209547ff53e9a086095479953e784b6094c82153e58bd22c929ecc12106be1b049ec4b89828605147544a5d94ba2e242948a6494bb149c29a8a5c9967140427a8ca50a4e32ca8f4d1e904ae095479653e3822213b29f0c68b0d5d034e06980cf03214f7e1c0812b03214f76095834ca7b718dc054843ea61b028c986539d81fe4e729ecc7bf066d4f5e9ea8a3b089232029eac453088a28629e9c5630ded4f46095929ca79f0c3450053cd8cc61a0a9e5c1230a5a49aa9e4c40308291ede07f869102e61edc17953c781d603cc0154c1d8e1a30729e2c48b09d14ef69de813105754e8631b93a0a78709fc0c38308a77b49149de82bca783181c11e53bf8d7e1b8a3e2c7c5028d4ef6335851ca7771084416c7f710594ee61b79292a76f049c076815aa76b0a9c92753b381920aea9d8c11109d54ebe08384eaa75b4cfc2bf53ab8f7220f29d4c08f011a2f22959c73325654e9e96a8284a7374e6c24587170a394e961cf839d0a354e8e0788160a74302a4142539f8abe05fc987539d8d220bca9cdc48b0a3613a41fd91f0a72f10f494892eea6bf0fec09a851ea50701840328103250600aa3fdc3f3272d1fd69af87f48ed31da43fd5399826206429cbc70d0e224e5628f939383021e829c8c70f0e224e0a3e2c7830f894e3e29f858aa71b15442c552e98a6a4ba29c5c22724194e261528304a70f060428f53858f7e1fc419a8421023e0f9428f51d383c60a0413f871f23a54e0e0f1828523a7061c1834c1d826e30748e953818ef61ea29bfc48b243d4df62f0805d07914dee0f18302a6f30894977c0a925dd4cf60408c398ee61f7a493d33d1872249c9b2c4430c9d1b461c086d0a67300ec934802aa6674aac2bf53158d964c52998c7c902461afc0b984d90a194bee082811ca3c3133c8fb4c3d8b4216c43414c098456302261aceff04ba45d2493d339124d30be405882a93e72054414492793e6249c15192fa98130acc0154ba582422e925fec127025200aa493d339124d2e961af933096ab017c0154af58e1e1c5c37b4a7f8ee6212a493c9f326ca27cc53f8c3526660a7414c828f15ea2d545d2862d17fa09bc139821b044a089c0e48927187a24a63a2864c924f30245fe8929124e1b6c1ac8c2f02c2478432a81e5005603b434053778d361caa368c6d10696199e333872aa6eb01040ea53738fa220bc2c1536182564d823f6c7ed0f154dc601980848dab1b541a6536f8916147438b84e8a6db0894996818125294dae0ca936926830d7c9a053698a6a4bfe399858094ff4bfc53f5367844a1c34388834d03024cb297fc9f325fe4d962329366a5ff30d44f9933326ca4bfc61e5367854630e29b2c741032a2ff41b585350546160461c8299051e2d549a08ba5181218b4112932d03020d3438692daa6c30894996934d8e320d32998c6c1066d3076922834a97fb2ff460e52998b9247da5fed34d08d22ff241fc575107d2ff69a6933117fa110c94c8c35263f1d3498c5299a63e) (ReplayFast.packedGroup 6 0x237c46d4cb188d2194a582c2631ad5237e39287130c99237625892a31cdd236e18585710aea15cca5d88db1952328c73e84fb0a0232246578c250cee52cc65848db84821c940c785750ae615dc9d582a3053e0a4458289ad11ba238446d88df15c2483414282270452340c08c92d716aa100c6a08e350176393401783b300de02043b68756a75752f439e8325063e019c15182910e4a063c2ba85670ae615dc50889eb1452275c4fc8a2f0c3e0a14996868d03ae2814a0f86c5275552f62b88575053e0a8c58b806714554fc636293f1276952ee2ba94bb1702340c12e8e92a9770a6c2ba82a313860a7c0338acaa97315c42ba857718e6111c65454b788a215d42bb844518e952d6056846ca967067c3a086bf0a4e0d94a1692fd0dc152c606584a2a95f15d42b994aea547198495154af8196127292dc39f24b552b667592d719ad52ae02983c4a9531ccc373455b8e8e156c9fd54a78dae04dc1a654a58bee35de2e18d76a63f119498f54a3836e06d410c52b98ad214c443192b90d5d528626183aaa93f1d2435d549d863e0c1aa4dc04903bd52660458172a92f1f0419a44878b2e121a6c7c06f0bee363aa4ad2190edd1d8e3b18786a92702c442d54919092523e3bd80dea91b1c7c325548b8d961462a44c37504e5521e0378080a9030ce4160547d80de17dc1f6546f8bf20944943546d85ee07daa33c2f7057d49be9379236a7c71a8c9f1544f8072071a8fdc06f0bee47ec1f65439845604cc1a34d1381860b2c1588d13038d48a62c981c69cc707f48ec4e4f8702055c7114e3b8e760e345f986ae9c6f12940714ccb9996339a689c7ab0f2133b61c0837699a3364413b8758999733446658e37286a337416785c700721d646768d128ecf1d9c3e54e37896e33da6e8c0c31ba1388e37a837a9ba3196c2434dc9817a03726dcc3811b632d241ab8a569b3733b40e34d978bf218625f9c7d310c129ce1c0838317e60d5c5394d77874a1e8c30a4d5399da4762689c1fd0389341625883a499db35dc3cc4a8984c647623acca8928da1d6266cc06f0a0a0fba3acccd928fa2a24a278db10eb20f446d547599a0a33646cd8ced1aa651f42e08d13080a47646e48db50f2a19042fb87589a0b33646a9803119b933b666c8a89289e33b4a368db0908b211430a4ceda8fa0f545448cd928da36e266ccd1319da354ca3e85c11512513c6828d9b23b233643ca8761290e17e42fb8d9728ca388a6cdd47d0416354a66cd47d1a0a344c6768d530b8247643ca876107aa521c2fc85f707ae33646cd94651c75336666c84051c81345e042852f241d34166828a89289e38dc6898cd919da354ca3e85c10e4e063438a817b0c9a082c8ec87990ee20f54731840508161104727806f010202b42c5846c99b3354c5448d17048250e46e8824319b1374612a8d529a2f33b46a9947d0b822a2468b91d903f650c268bcd5328fa1704544944f0f2a1d8468b83d128de37441638e37290e48a4a334d178f2a1d84a404ced99da344e6a982571a2d33b66898a8928fa354c2e0943103f633b40e04d139aa600e41638d5315121c541c18723070a0144a3781f91b9a344c2cf85ab099e1aec3414ced9aa600c4a3e87950ec233b468254819aa651f42e08e1d244a17e42fb9480a8fb5224747947b1aa61714a3e8a89286207ec0e087950ec2186436d8383070a01440fc85ab0b3e51bc38a87230d7619faa3eca8928de37746a982c728f952265448d530482090ca1c8da0a8f717e42fb8da128ca3922676d4870bf217dc6764d53951251ec6a94ced99b2519467654878b7a2a2432086150482092412e943919b1369e32085f09aa7359c544944f1aa60f5c6b04da38ed648241f64d1795120904a1c82431b45344ea368d131a2e0b3c6d34d1385aa344aa42c6612535344e163946d1a25520e036806f29033644a328e028443481c110547f93760a3c598547da8da370aa1cc38107060e1411c9439046d51ee1099430a8f351e42e085bf1a9951e670b85c71acd51de1478abea8eb1d542f854738b6219faa38c6610196131c94d546f842a50c2a33d4670bf251946cb546d87020e0c1c282bd057616aca35c01d03f151a60368080a8cf513c1e88e22a45317dc01c9229038d51961c0838528c7182403d823ea8c317fc1f6421184224972a2fc4bd0b15516e2b7809702e51f5605e82cf0fa9516638e81830986132428e544f87060e14a1dc5e100ba07e2a1cc5a9003607e26c7c7910f321e5490487710ec20fb4040844f0c2935ce0378d729b1b014c1e44d7d80de02126bbc7dd074935ce3cc87710109351e0228d0f8b9a47da66ac04523ed2a26a1d94391a8e2a240168d7303963354019802f1afa47846874d73951200b4a1c8d4723ea17346be803319a92a265448d731b1e1c9c38a83851aee363432686411b170a3c5d14d779b1e50ec39387151b1a1934320806713e135ce68794391a8e50ec6b982171aed361e2de92249ae70e041c182c9286635ca605c357181535ee53f808495132a246c34d7180da0212544cd8f1af650e46a380410b9647d412084a5099e35f42e188250fae1f6490387611512099c66a8d7100da17e4a274d87a872351c2e58d8d0756361a6bdcd8f28b61dcc425876b240e2a2666a8d7b2872351c02085cb23ea09041c18381276635cc5448d8b28ba))) (q (q (ReplayFast.packedGroup 6 0x10246a8883587ba358a3b6c955000a1db46a08c388edb33546a0876d1b2a350446d83d1129636623b6ccd511b61db441a86571a760f74735865b1b8252dc73b84ad0652070a3b6ccd511b61db441ac94b10691db63b685d50ba634461ee8d888edb16f43b68d28906b384c1eb8e008edb00cc1c885f904a206c441a878f24761db43eb8d710a6e49e266ac5cd0082478261cd4bf1b8d255646d89550009259601180f692ab252c71c83d71d051d6e65e83b98a52330a003c8db005a1e543b082550b8200146a080071a220ee46a240079a8206f413687250e26193446d802d0f2a1d843cc87dd0ee2095401885c1000e25547468da528d202c473284050eb63a0c25983a492ab15c42b98641244a185c5c58b870bf2149c6cf475b9c4236541dcc5f92449001e39287130c9a236c69184cd0812101c69680071c1d001646d8cd51a3e00140188255005a1e643b883b91ca601bc04080b11cca102c71083dd1d050ee646d85c1006209540168e3f0bee01bc26694c6805b00c42e082552469001666a8d1f000a0ee2003c18f02fa382c05c864712c9001646d87250e261934019802d1a4625540028e0f012a102c71483d51cad00160c7817d000a132c6ad840b017230e472d40058b7a00cc0038001000a15d4703875b0bee190412e9225108248243c783ef08fa11dc2668c889ab7132c6ad809507ae35526adc02d1a1d30e631f8965816215d42b994c292ab35bc71084cb1a1d1d5e1d28c3901090ee666a8d1f077235bca5f92e31bfa0e1c10b8de28773347c66a88db0e4a1c4c32684cd1a46356c3ab864107711d5e2fb85bd0ae215dc12e922510921dc4a4380ad016211b472b43b98aea15cc1dc825d297e09cc5bb8b8108e22e1a1dcc5f700de0e542de85710aea15cc12e9225298a2104424876124121dc4a3e83ef290e0214058813b0aca1b6c4b283a512aa322423e847f077248ec3ab85cf0eb6011c930840b1c4d25962de857508e211e423b89650eae48ec02385cf0baa174c9308d831bab084c9714d5b9ab652fc9718ded070e085c6ea54c58bee01bc2b885730fbe1f643b994c4a98f15c42b987990f2a1dc4a62c761010a186409d86db0ac938fe2668d231c7e1e643ee803b298a4a6470354c5872e49e42548e44a987288c51a8471145953062e091d8a97f055c2b88573099a3082696c3d107b602547134d23898252ba68fccd51a4634b468f83d111b534b620588db07aa34b2551caa3192552f646d94bb1a6d2a8e64c8529154552ee1eb8d23812a348aa5cc0951c5152c627a8ca49b03025471247698ed210821dcc47f07721d423adc5750aee17542e98d8125ae3802284c3951c9a030c3ad45078a12141c92f4d898aea15dc6c492d71c5d34ee2ba8573296134a61ee8e769a2f236c73b83d7012a38ca66ac8db1a2e335420a8d0d8b92512a66ad2a31a7634a469894b91a8a105413185c919aa3432a5ccd450b7a17dc66c92091082489268bd4b91a7634a468b8d449c9b14146e84d1780de129446d85750ae616f42fb8e4d1a62130c3308d1f094600cc1d280150fae1f7c3ec92090ee61d841f78d170482098c0ea8d0c9c9b17dc1ca84a511b6336490487d7108249e468f85c9297609041318e4d1a1952ee2fb8d86a973133c20a54b78cc652d606482c09a2f01bc68b5481842e4c12a27c5c7289d4eae2e58e889d27198ca404e89807a47d273ec505152e0ebc552475b90021d6a730d22d10491f6e2fb87ff10021fa43ed83ef0002209270dc05324c1236e46d8e1b1cc239f2737c5f70a0a0fa246dc8db1cde38d626192a291b739f446d84d5012a38d2730c095079e38d2262c4c5295d393602291f49bf30d3c1bd4de1864a1aea6e3c26f26e935ae38987210d7535062b985771a0701ec304840298431bd42b24b058cc60b023aec02f017e0e5c258875d24f102562ba85772955024604880950ea12aae2ba857324b5252e2ba85730aee0f0c1e285a90036100a46ec0391aa5236e46d8b051c36340c46e84a51d2639842038e4d11be0e4493c87df0ee600cc2b88577296a52fa46dc8dd11b615c42ba8e89129635045558c21154e05046814c2191ba06149874aab91ba061498788dd11b6252c6a08e89155637840c5872118420b4c16a82c91bf235ac6e3867b0ce64c1401e81d504260dc418382bc92973a242ba857301e2252c55586771cfa4eac294850119494eae2808aa8984315d42b98c210a5229e2555d3ab0aea15cc5554a9d8a52329a4a5cde10ae215d461187130ae215d439086bb062e32aa46ec7250e2615c42ba85731296237474494b7194252e4a578e6f0a0a12b47268e1b080a2a72a5ccd410972512470d54b78aea3a2429285730a662a940be818502b652bc0778e6f095a4a6470d48dd960a386c4a588dd1a8252bc73784a91cf93986392871315392c16392871308162a76730864b296e52e24a5ca9d1296386c54e85750ae2321c392871308163984228864b19112a7674485750ae632142b88c870a522a74a5e94bb02fa0614681815b02be3a4c077837503aa2c145b8494b8aea15c464387250e26252c72684071cc2192ca5b494b8aea252c46f8c891d26340c93c80330fbe1dcc15194bf84ba521aa5ec5750ae6149c2988c84a97715d42b98c8d0a4a329a555cca70a522aaa9d5c5750ae6149c29a8aa491b7) (ReplayFast.packedGroup 6 0x167c28482451fa709ec0fa801b047514262d085092832500c2e485cb082240c47f192910c8242a47e954198e321c9438882f710d5500e38c8349069609ec03b823aa8032e4c1ac8b628a13401401e8508a7df049c06b50a986562d8a284c1cd20090916284825b048a42a2284d175049242320d9c1b30a11344e32d8d12a4df00c4937538ba8464e2a9f4d28928311ede2b687b690f7180443d42b78b6a0ada682c0371a09395e3978e56a763082ca2946fd88921bf23eac0350fa92036226880ca7334fbc9f452e986ba4ba2435d43110d535962e38d64951300c45444d1f806a347a9b0c0330749483e2e1920e849f093ca2e52f386de4d828ebc52d25e5218e2b4886283d309448eb410d821a07a29b4c10529394d762e494a0a62b0d7ca0152d783324da295cc54b262949e62a6935c902f0e4493c41b18362205a8e8c74123a1163622c858ca4c30364108523b898e51028f7c57323dd48d60ba8181017141962e985d520c948961ef83d5203d4876144828b11a1486e1bf812b069d47862e384b91ac9475e03685f9043d3a360208e7d82ae03da73bc0c501ed399635193b09caf13f495c4e338a9238ca729c68d05e538fe1b78225294d38de2c0882d084538ce2458e209c531d0c35d4e25a37a472c28291c69c4304b428e4e1ba36646c428291a69c1706942c44e0780b60f126f6c17f02ee056a63fcded1c0e112422a8c7e9c0f37b450a8447147137f630084029bdb114c2288445142d37a62af854d0941378e2ec83c69bbb015c0c841e983d20c1a20fc08f089a107a6eacdd51ebe0b2c7a34dd585ae0b347f34db38baa077a6d2c759040207fc6ee4d9fa542475c0fb4d9b8cce0b026ccc577013e0642325c4f70c95207e40f87fe9b2b15a42b68caa9b130d4c1ab8a7a9b0b0d4c1ab8a789b070a9c16d4d798c5e16e22c6c53f07e61fec2c6817502f2147c6bac7190f4135be047844f0c3e108a6b2c0391b352fe60d3885516aa15cc9cc485b85360a8c4e2464b8e724f8220dc56102b5001e003817d030a359471a8bf919f639ac00280d910b6106c0ad80051cee05042ba85730aee192c2028e7d1c89192e1ea8e5a88371c943898577099210242058e451d06192c72d841b0c7e31b26b2c3b9000d357e05f80bd1b7535762ba85731ab719842514d418cc619fa69bc035243a071266dcd41049a336a696d44b297934a640488569a3f0b540e24d11842601a25fad44517e9121e282848719b1335e2978aa6997b0894a004bf987ae001a42dc00707a21294951876310b6383a46fc3d1000d216e2558e128ec7172425283aa8e5312d42578e6a85cb032407b408ba43633f2003c095011635540038e2705ca02b45fc8255005a1e643b88005005e216ca438e33080e3892172c095000e389c2b8857711be11b2045c09505c9001e04a808b1bd2360c69d8d55000e2fe2045cce5012a360c69d8d550e26110c392865300a2022c2d58729031e1d8c16782d519ae30e417b8215057a0ce414147638c8e15c42bb8c11088a30ca003c08b0b561704003876305ae00d412f813f12ab071c3cc877b01b91d8e2ba8573017602fc2518cbc85cb360c045859f0563084c982408b9c36360c69b808b19ae34b470d8d83056234a4a5e87631a223802158c08b19ae34b470d82e51c020ac4a5e87638e261c842e484cf0d764f32172c08b19ae34b461c820d0b8200e40e287990fba00e42e0808b19ae2aac65e83a509523622158c08b19ae2aac65e8d2d187200d410685c1038a1e643bd8d89027b02fc25580e28117386c6c180510e4a063c0c585670e4206cc152895518720c140fb81f903f6084c6aa920d0b820b1c6a08e25072a339405e8035038a1e443cc87ab0ef61dc46ad8cbd0cb60abc15882e517f209540378751010a0204090813d01161d8a4aace1b1b06255468f8d379a76355268fcd1f017a360c2e082cf006a082c0e287910f321eac3bd8d370cb632f46adce37254535165928445160d34a616782d519ae34a461c4d3b842650da66bc5750aee335a69bc2e105ee36cc05e82ae9a5b02546c18d29842a0144a364d238cee0dfa68fc119297933f601a80e299cb00145fc4cd79b664b5c6ba4ccf81b2047265ec5750aee361496b8e28987315d42bb8dd325ae35e25fcc5750aee52b24aac21525491c6e634853118f9184e46d83b987ae0f4470942118422001466783b9042e4b8a1dcc18b0e4233846ea830719ae348c67a85750ae61334a5f91e319ca337c16282e317f22fdc2388bf48423001446d871b0e260614a5e82110db61bdc971937504ce07ec120940119b63424a5b85f90b7a190466f861310821e7410b8ce10772084c66b43b98baa09dc17181dc842352f400283b912aa236c392818f0e2615c42b98cfd1a121b7467285cb26ea099c108920d19b6193466b82770c822f8c2938be692ab236c392818f03161c4c3908dd5060e33f46848ce119ae1b74672937523c6099c66f920d19b6193417182770c822ec23b6c2bf069d0ee6a5e800511b61c94389864d0eda0ee467e476d8ae61db465e43b98eda15c466183b90a4a03c464f476d8c8234221dcc3b915751d6e3ad8aba898b14a44cc4005800a34dc00294bb11b500164aa8007000a236c39287130ae21db461c8d65106a35442628d631abe133c202864b1aba18fc2bd8c969873)) (q (ReplayFast.packedGroup 6 0x416e8488fcd20b5053691183ee8297052c0b2814caa3f00d48ec551d8a461bda8b2c6410c8e45948ba551b84ae3b7412a8fcd1da152b6211945d875a13aa993c3d11e394ade06d92b684a7094c12b82551e1114269a994ad0a122b42810c3c7014a09fa122d50900ba4082059d32700ce02cc12293270b96091ca2e94f8aa2f32741898c44a64f02cca8593532496545c04e9326aa2b083c1018fc8a9f30a6ca7c51e5a3ca44dc3209134a06301640fb500195fa0c345794eb3852a4002123ceb3048d09161228067206148968159225207540c605990311fa65334a8a5031a06202caa8cc87f061140c62cf9030aa23546480d5031a99a53bca7c8637273240c41ea88652a21546612e8eb8848b02cca6682452a2f3f4ca8ad5112a274e641eb91e8aa233aec12e9024a987155c2a88680a6a70a6c9a94245aa220914059950b0c6e533418583512a160274a779399017240c41ef819303560a54a615511a99a53bc9a980b2aa1f12fc274550b8536542aa86c137069d542e14a828915cd542602e81f4a9873514a614fd7a07a09247eb4fdba076190481e42479fb6091c7644eb384ba09247595031a062097475f5507871a2fcc35955058d1a395aa75c18129d609fa3d7c7af1079540e19d82c0aa030a644f854f985320a244ee54c3a9a62c929a9c299052a26ca481c641232d1dd64818774920f46fc32091c09207191c3228fb68eeb3e9c3208fa4816709142e594c326a60d44a7c94c917221cec48189070b76187410c8067138e0a3c0cd8b410c6e078c5b68b5d0ade1124189868d1ffe3ff41c687d10f961dd43fc80b3106d53e656894c917220c6c5c88ad10bde3ff29a9d4c3048a53e49a954ff8e5e1abaa7cc351064a2e4439d830b0c3a1c7c033811500c2271c147819b16820e3431b87d116da378c3fc808f089213aca7c8422a6a7530c12285cb26a553f681d82051f893cd67a582051e694d4e568829d0516271c9a98b40a9f71c4442e53538c6e2db4568871f26a62e4408a805f1bc617bc275902329f30ebc5c054f780a2013c1845353813a1c64392871102360c8c4359352a9eb0c5c1868b5ea6a71c9c3929453022a064403b935328a553ce15189c2a9df53cc32294eea9e7410c3239030a987172ca6154f1833e534a9a9c33f26a5530ea7886450c82530aa78d0430c8e40c47e9902507ae40f2a77c641205d53b60338b66a9d30a7c97bd4e9158d4b7697b8c27984e160a42ec1ab25b90bd642b88610f621f4c17a816707191f8e3f1885ca9d70cfc03b9352a9d30ebc56554e78fa60e32a72c29f1585538e1d784dea9c30c94a6754df85220a7c55f54dd853e2b02a6dc5ef15a11b0e0cf850129a502ce2fa808f01661084211806f0ba6185442092090f1e1b0c1f754d9862e2d4aa6bc2a31375535615189c0a4a34b3c92891d0a9a71d049b991d0839b00f403381cca9a30a7c56954cf85462722a66c21724952d9e14882a313712d9615189ca848b09145b28b66a997158c07b54c98e221c7c35d54c583c64da25b2c5cb2016096ca6285cb16ca402aa63c771290d53162e58645298740bc2e490191fa6408c1e7903a810f1a343594083810e000404154bf853e2b52a5dc44d16d952b6151829f133d5276095834a96cf09148c28b67070e452a5b3c24516ce085c8215453813a09fa806cb3106ca2d125b3c2452496410a122c24516ce4034a29545d84f60862a29c6410b96514c5b28feca8a7172c1078ad104322d4ca00c30d16ba019c0f190a9938e405e1478b40a01b172c961500185362caa5b3c2450b9640341c38ffe8bd717ac1b2835316cd30d6a298ad09693033415f45eb96ae0d645a44245848a17ac10b92c30b92191c5b28c3490cb014c1e345eb848a17ac925886504b6191c5b2d0a90e321c445b286f690cb4b0c323859f15a208144328fba986b0f6c80045eb8c8e492c961900d15a208147e594010cea17aa122c245202e30d410b92c2a04318dc6f15017986a5174a4e86410b963f4ca5687190e221bdc5c986dd204217241e89016a95b42a45b2c56316c9527610b94ad08165272a56c2170b92406c20a8427247a0f4481254a18856378aa4ed01b07a23f4c812546d894a1a02a2ec21728ba1724800545da8da10aca2e546da47a51761e89002986b30d492592c3a586096c12c8ec8a5873adc12e900ca2cb36cc02491651fa710ac91e4fcd8b42167c7e94c359f9a30d492592c3040a17247de83dd1f894b0e568864125862b5433a94538bd22b4a961c1191d923d34961813f14894b0e9618359016e4b6456254458082073261acfcd249630d27e6c7190e223f3492594530dee19d42b194450bd619045b2cb5306c629822f5c5a10b3e0144992946d04f6500c7f58fdb06562d8c2f58b64a8a7514ca00c5a10b3e0144a369403053e5002a29d24b288b2b4432085a10b3e0144992946d04f6500c7f58fdb06562b12a20c0e5283300340424fcd8b3e492c432d00d1d6e4c9413a827b1f9a17e40f488651b0d30d68068fbb0c8208145684509853a271a122c2450a12506412d8c34a8331c643888c350c82506437b867b0cea172c2ab8b7717222e2c27e902aa83330d4320850921532e4c1b28b52986b085c8184509842e4012122c245186a096c12c8f26848b091428482050b963f0a284cad10c82172c81842458b42) (q (ReplayFast.packedGroup 6 0x29560599355264e0a2414c8a55016618b44e65513825a056a993c0b326aa29540599327051e26ea993c62d1661295652a80b30c5a07ec993953528012956a9a8a54a01b041ca2e4b3786ca019c56a4a5594aa0a240598a5526ca0c5c59b4fd38a96147a59bcb370e321c4414786c306a20d8ca894b37862e0a3c4e58abf86ca1b0a52aca5501664d9418b85011fa52956059862d157e019c059862d0c562cdc38f89b9089a4034315862d166e26e422683170e321c44361835106c61bdc2b18a54a01b0c5c0cf8b45201a52cca698b3d09fa13dc59c9359167512ee06d84baaa6b4d540595533888a26faa98c82b1052216442686af0e024a3a84dc4eb213613928d5c0730475464e8df919307a246aa7ebc52102fe13b2121c2431fad1fd607f87f4aa5f1afc091952d8dc21e140a34ed98abe105a3fac3af0d221fd2121c2431db141c61b292509f872b4c1458b429a6f02fc69b4edd9dba40bc0fe90709dbb082c1028fc2848f3b74123551b8512276aa89d3d3130d53861478b36968b0a3c5a24b3f851e2cfaa6fc6f9066d530e346942aa9532ebc1538bba85df1ec417754778046007405542ef8f7e0bbc13b8332a8af4c9c9999401852a0a2c4dc5333a64e267c14489a0a64f0a7414c9476a603044418452c5a66652a2902d2c50b0146be22b91aea38b078c10c51b9a976271a8d7c44b137d42c639c8b2aa15b1ccc298857ea15314fc2c350a782ea14723fac7f50845428629a836b24a1427e2a894d4a137042c25050899f1a3e5c1e88faea107114459f8637088e2daa832c51f0a3204c494d4fd386c253c2799c74126024742793c73d0b053b6e2a9858a9da70d8ca784ed182e2108a5b3d4f916ce42a25a0ced12a16537c1458b40948b14043f1c44529e117d601c83a4816702cc0338a4487c71f8c1f141df86c6494207ec277036103ee09b812f094102ce0598a4501f618dca7c863701fa42a207dc0b3037a03ec12b825503bd1666088830681f702cc52280fd138e2db4224808f0b42167c31c81bd0b761c4407d859908da17d47e9470b8b9210522fac1fb04ea48142b787110c3a1c7c13d81e3042a2d747698a890f2a1d8430b86150e6a17dc2fa84210fee1c2c34686bb17213b4e10a81fb1da63b6ca00831328ad16660598a4501f603f44e38b6d0892167c0fd81bd0b761c4438f88651e4e08647998a890f221e4c903879d0eaa166483285f1023604542c784eb17162e0428083af23553cce78b8f2507ae3c82793c59f10ca168431c827503f616ec13d81e3042a2d747938a890f221e4c903879d0eaa07a42cc90831e66427a793cf171e4a0f442e48f0c81f703f44e38b6d089216842cf8639037a1c44793846d10ca03ec7e9c219064a046c10ed4c30b1503ee13a81fb0b76187413d81e3042a2d7410e803123b21e443c980fb0eaa422485890a31e670c4c2e985f0843b172410e4f278b3e471443291af07ae47023b4c451138916662d0859f0c72219413a91ad03d2429c13d949b20e103f607e94f90c6e095412b81bd03bf167c43295131e39071601c81c481fb172407e86410b3e2d9c31b88652a3654a413a81fb037a16ec3b487910f321e743ee85991e4e00c410c864116ce09d40fd8f3303be418c1e790789e670c2c3208643231a209419294cf09fe0f843f186b49e4f3b3c0ef8f1a8b3316ec0fd86410ed21e442cf8b670c6e21942cc4769a3b22a2401c8f128b3319043b48b6704ea481c0f485988ed32d9c13d90a121360f3c85645998c823c4c78d83cf1e5503f62e4859f16ce18dc432951b2a5209d40fd81bd0b76087401891d90f2203f43ce82190b3246e483e81df87660ec40ef45998bd2538210ecf271fa63cca07ecb670c6e546ca94827503f6187402881e304f6378ca818f330062476407e80fb0f2103f6858909d07a2428a07dd207006247643cc87710ade06b40d8806d043a35c4a92821f0242065404785990ed203ec07e87509e673ccc9938f14aa5713fc35a5529854626faa93c9f108923042902c5f90c2a210442592070f3648148ec55238352163aa4dc5d72935546e22a8447137d540e15189bca9d33ebc16790f6a9bb0344a8154bf832e0dac933529782e2137a522c0b3148a07f4a8d80b3148a082c284829f05162d0431b809d20b64a5c5c552dd902a1f3294bc741033e2db4222805f1bc6459494b8b80948b14240598ed10c6e0274522825715a22b1c320905b159e112c0cf873d034e02e47e9916515964a5e27a92dca2cb1c7c9d74fcd8abe4c3a768d50b29be2b42522c509016618dc04e8a451dba09541298fcd29d60a6c768905b8356119c05c4ed1960e1c9c6a28f271fa602dc78e83af107e2c62522d5290a1202cc5688a450c6e027439381a70172119c7e98acf1da23f34a75883f15964bdc27a91b69da318dc38c87250e22514c85194e910d5291656882750b763b445229527006247643c8879d29ba416c8b291849da318dc5638ad1013a09d405685bb0276068ca9080b91e12548c7e98fcd1e3a3b441d985d703be1e743c881c106ca0d4ca5f9297158954a628480ad016616ec10d824328a62b44a9287190e221c9443586370b3e091478e94e99cca53a2a93ca451e1253761b194dcaa4b00c4a239468aa471c649ee8ac51e120d4ca6e55218062020ca23d44723b1424687f82cf1f6d) (ReplayFast.packedGroup 6 0x47ae8f5941ca02f0a2414c89de9f874f8434689f89e4f0eb42764e21875a4d2a3c2c6bf0a5e048c3c249fb8d8249d42c1489b9132226c4fb89fb1c4216e259cc1371671243e2a2940c921b1ce42b4890f298624325a2c29914712ce62a29252940706640908f2723fa0cc24dfd3ed27d5222e1538a02852f06e40db81bb2785021e0439327052d20b622283af105a160a043c087168a26fc388888b166f06a49c6488ba02e4d5480b862b016626fc59d871f052e021c52a8b6f166e0c7c445482d905a4d2a59bc08716722cda5b7c4532a652cee314862b0e3e1ad4083890109d64af400fc01f078d2ce60928b6e966f270c1478b3a937f53b40438b37137e2e44a098b3e937f2cdc0439017137e504c27f8b38937f26fc0338fc2937f021c80b862b28fe5384a728317137d539680b8fc3010e18aca7094e50e3e222e4459336a9cb0c2c18f89bea9c318a4315871f29c926fe39d8b6f0d1a1abc42f880f137e538414794d1167526fe4df94d1138554760cb836307193f0e59b9017010e504ca2b4b37966e021c5a2cb3f00ce3f0a59bd0172a7a13fc80b8087166e4d5452a4b37a02e021c59b935528fd2cde18b8297202e54f48389543166e4d5439c80870e321c445a2835116de1a34357885f105e54749674b6f96660a3c4de4b45a6ca53c259bc1fb0c56021c5b78b45166e1f8aaa1d0170e3e041418f830526aa222e331888a852f405c0438296aa83198c2dc553f8a66077aa9ec08726aa2ce280bd4ed010e2d0480b8067138d41c6298907083bf0c5c0ef54ff832e0dac9338db197e653fa47ac5ab0b6218e2445c6290c4e021c059888b11ea0a3c47948f58c52189c04380b311164af414788f496732ce414789c0968b2d144e54785828e1e149474a599b620d8c1a98a58aa774744345942b0f9554d60c380b8891b1234274552d8a6e54b28dcc72f237153b6043863b29da2d02a98c17f0c3546e60cc91b8aa5304841ad926aaa07027ca79c45d017153562af8160860706dc0dd8302a3730db429a95310afd420e2b691d70d7e205441d46b38bd21aca3e2d31506be04843e24d798f02051a484c6331af11d9e2218422824b067ca794087a10618dc316808716da15bc059890512124a2409287110e3e271c04794d5298a2d740cd86b5170203fc3388b91062646e45c581a90b163b6c924853d172629845c3836b24ce048c3b351b9938e066c8dc94f38e820c4ca6bc4f70b0635bc41554d58c6e18b40438b6d138e023c09286350c3a1c7c5bb94c516ba53942248b8109e21fd284fc53f170d2176530836b1725216e22487f4810f1c4442d885d213e021aa01c9010b71021e043885d0c6218d405986712805217642d871110ba535c31a86370e3e535427894e529e53e4e7d584a91f25535e42d871110ba049404386350c6e1c7ca9494c5064a540ca7283c329e6535c1d7830d224153ee7d886411f5d38862488e20a13f154497c4087824a019c42d8711010e06a4a67858b09fe427a043c1250c6218d431b80b30e3e500ca6794c5010e535aa72c865275d021ea81868d0e6e17a4a948317010e217c40782a329a24a5c4e154d181fe538a6b7c85927c1234e3fc8d6e90b70494469806710b53b4e1868ed291a7234c841c0670249234e31886350166500c46984fb0a02535433894ce91a702cc31a8631280618dc13a9083024a1c7c151819f1e4e20ac40594d129ca4a5c46954e583c60c843318302a9a309d4841819f1e4e20ac42c873d024a1c7ca6785e92a7a5314a8154038546222a97bc4e909ca043c1e34901873e0e6c27248ff83760e7c33685b891a726fc4de9347138505c647f89010b71049631681250a1202cc0b894fb171505c6a7e862d12124a2431b8b6d0c3a11143a0819f11a62e0427a83af0b0620ac413880b0fe24d1c2118b5d02e2538c34594031721234e31694fd12124bdc94441258c5a1424a7d829f04ea420c4698637159e2b1c0cf812525ee2b2c27a8f271056202c9a394e52807198c96852f78e3e4a5e083866109d10496567819f0e7e18dc56382752106234c31680b30a1253f430e94d129b61404793882b104e202c42c87f1102654f4a72810528060494a9a92f71596108c3459296824b2b3c0cf862d0c6e2b24092953aaa7b0c4c04348d381660a7c46941258c620444a0193e3024a19b41a892270616534aa01c6310c6a18dc38f8245078e514c184801b056a08f291cd2392285049638f811127c611bc336849506122b34a018525158a1b14092850caa772b4c56592f729b613e48da4b83aa762e3427a8b82aa77140427c8b7eaa7354e427c84f116f154e65b884ff170554d69f1839f091a4a22a6dc5e929b553f60dc81b728a55006a7e820b03fa41e2999c6610d051bee27b858310561ed442c93f5040a021a35ac48d24f91ac635a86fb0d61378637a86809117222c44485b891a72344469928896870eb471b4297a6aa515a059c0b326aa2d0c14c8297016618b499a951a968702cc9aa8297016618b499a8a54967f27241478b4294ab2cfc4e24297816618b4a9a8a55052e500252ac0b326aa54d4144829914aa02cc31687110e3e4ccc6f089deaa6b02cc3169535053a50069aa9400aa6f0c54a16553581664d5452a80b30c5a1c4438f93332a6a0a3c6f089c8aa6b1c4438f8de116854c9e388871f1bc1))))) (q (q (q (ReplayFast.packedGroup 6 0x55a413b93c513b14ede03395792aca475438f955d0342571c360957906ba1ce42b4861d0e3e0c5c0cf942d2b921f3c3e587cd2b462164a15884d0c961a34947956913fe148c35a831f266e4edc160550f80ce55e4ab288b302d2550439387190e4a1c7ca8795752aba0684095836f27ba05641a5822b01de03a40818c13032256ce02a80a726d223d415f555da3aa5594ae58535062e52cc0ef84f709fa55a4ad18107278a56cc51a550f80ce1c448ea8739116605a4aa087190e3e0dc437b827304de148c0e4822b0206543c0cf857f10562164ae6955d266e0434604555da3aa4f3caae55cd86160c7caaec6af0d1a27fa9e8c37127a2198caae550f89ee13f4ab4950f2b45572eac88998a6c71b0439a9362ab9313f429893acab8f477450455c5888a279a955d2ab251d2e661478b9929e1570e1478b9692170a3c48555c18ade5702a61c1cb04e52fce5f986b0931b1a344c64bf1837206d41344bc98e5e2744a6189ce943328641478bc894872fc452155c18d821cbc34682a710761f0498a55bf8e3e13a2adec99b14864f5496b55bb851e2faaadcc28f176956dea31826cab6b0a3cad58be31c6655ba9e9c3750e321c449e955b385222762a4bd4970f6555f6152811f069527feabe89fe8f5f1ebc16c556793b62854ab3934aab630a3c0cd892717e22ecc5df942717b9263e1b18353131d56be457828f12252e861478ba0811b023c0468bc4aadb0a3c5d74a3baada28eaad6c36d18c918e638881a91db64c6c22c88f50c721a0aad5c72f03360c5ca168bf327c156a61498bd0ab4b0a8cad255a7851e2fbaad2c28f17a5568e511829113a956865ef86b517ad567e7b290b3059e3fb2acdc19f0b054dce0cf9373033e534cacd89f506b227927e1c739033e160c41588591f861abaabbc739033e160c41987d3104e566cabb5597833e565aacec36529a5566ea69942d2b330d4c5065597ab02534aacac21900a232baabec2a32af9245e10c806103f122de48b88b697e30a3c5f8559389ee13f4ab7935917a556461488988ab1f03542504ed1924e27bc4e689e713d61ce4768558d851e562e18b8313172d56261479587861a2eca9e7d3cf062e0c4c4f153cfa79e249aac2c36b2af71a34189950693ff55ec4ff55838e6638da537c28f124e55b49ea8a6f1da62ecaac0d58106ca0dac4c55581933a0d8c4fa4917851e245aabfc8ad115e4af2abec28f176155ee14889ceaaf355e44e64d8b8546362aabcc29113e155de4f189eb13ea2794346856d285555d64f08291148155ce9d7842b0b1d55c61b59506aad755bcab4d56913ad5596ab59564aadf0a3cab7556b854655aaab7c2a317b55596ab28a38aad30a445164b3b8a0213fc27c8a21167628aa45ad569116a54d4ab6c28f17d154d627d84f5051e54d245ac71f116a28ec45b84f5257a13ec51786b5144955a68ea956905461404ab5c28f17cd55a6ab48501147155a62809564a3ab55a48ea828f17d955a68ea8a3eaacf28541d78a2aaacb0a444ed554f90fe52dc26842b78e3e0adc182954f2579558e2ae8682aac31344aafc66124e13f5e38c871f1fad43ee7a380311d511f9689087e522853ece7d9903f059e43eaaaec7190e220dd437b85610d05556e115807caab306ac04f84610171555e39f838caaab085c1098306aa970c1410a8308984f01dcaa543e1984e0f828e7c645239d554e01c80351f19554639d838caa9f00a41605175a2ea19048b955479812551caa5554d8cc60afaa83c73b2a0d53ee8a2864122853f6e7ed94fb059e5532a74c48f09d1241e48386470c8a4732855d4e9207541de855827720ed553687b864121f1552e301823eaa93004c0e49328aa8f008c1604cbb8a5232eaaa2c5d9078518e62cf8638aa8701746f142b7821a0ada549c35306c60d945495541837206d4136553daa7a55044bf553d8a0254f2554c4f51551550627a896caa7b13e44b146398b4218e25ccc357173129ae1b1835314d553e6a738a7d06ae301aa73c36306a62a42a68d4d1052229c61b1836514e153461b18365157532be39387190e4a1c44657535390f6105298cc66324e13b460cf882c9d6714d40ef41699d6605a40438ed10c5a4d4a8b2c057078d3b460b494571d6705a404381a7263218b404e8eb30172021c316873b05360a5431b8b070c3a110c8b28b1909f2119c592819f0b0620ac413880b0fe23b428b2c05f1bc64592768c68b075e3b4426f531982d2285e9aa8b40911f02745a04811964e13d458d4169911e021c14d8067053228fc38f94f9298a27fc31b88110d1a0c4c39d8a170e2218744f894e506c228b427c81691ade110c3e7951d26322662408c087111e019ca7c871f298a18dc14c829b147e27fc4f88a17168a0c4c1b08a4482d31fd4a68816929ce2042a72c71f275e504e2ec8864995f4a840fc49d38a0213d4657488f810e02cc38f862d0c52189ca09901713a60c7c0828303060a0a24447954093a75384316862b05320a24a72873b139e274c4eb868d09f25344404c80910ae4f82a76c4430b1d504ea09862d0c56021c0339017051253b42808299139a274c1b083170fc554d65ee8b3b17a9223e14c888ea9db0a644ed54e585320c4c4e753ed85820c229f5c50123711e160cb80db0f094f0e93d867ea64f06041a752758a8a1462929c1772a69) (ReplayFast.packedGroup 6 0x38da092c19308a6064c177958d0c72049455f862b173d0496229812485df064c9e186390c56019c51d93d5148628649d4892705de13b630e871f2b120d948e887d10ff252b2177c927032618e43158067148628ec9ea828f2b120d945ee82d989ea53c20c9d3c30c7218ac03381690c3a1c7c0c982d9063e4da499b82a510fe0cec177883d037a13b450a873b147a27bc5038a2b0ade0c5c1b286c10d161eba276c6390e3e0b649b493c30326193c22182ef0c560c7c99b887f06760a94033878509d920f6139826d06f61ee60d087c68f0b18ac38c861d033e1e1418b83652966535c8e88a2913ae284450287cb012e1b049b1852327091e160cf87390ad227ac4f284f70d1627ea276c9f5141a286c18b835314890bbe31c862b27860b640c980671476290c9ea82ee86771c7caa184ec85df1ccc0338a0b124e1c7c0b492e91336068441e42d980ce064c17786390c56187439d82d9142a28f44fe89ef140e15bc1b287b885b3019c0c982ef279e05a431c93c306764d940cf89930ad21cec31586290c4e1c6430e871f26e613f427583ad0f0a0d441bd91d103421f3c3e887cb0f8e1eb441787f904da160451881bd0396148c2938bc911360b649a5888a8f0b530c59d433b80ce064c17793cf0c7218ac30e953b143a55dc1b2959885df4f3c51d8a4313be249c1b28a0b1402474436082a70f961efc19a82ee832718e4314862702d2550403387190e3e064c18f9337056a1e141b78339067609b40e5957f0b7223fc327839d1176225c443852108864eec4554785a98635020c9c19300ce4f3cab793c30c7205a44fc8a3d13b64d944f7862b142a1cec30e871f2b7e49143c2836f132e54743e887f928ba4d2a3c2c3650e321c7ca61834b2afe04ac09b86b5132e28cc3c28a2093f3019c9e7956f0c7227e41a893650d8528c64f0934b143527e60b480672a8218e49e1956f279e064c0cf89930c52189ca61850126ca067cace87190e3e22ec2dc86b5144e56fc27e9245293a565a4c9c62b0c3a1c7c4fa89e713c6273404b950513d24f1427589ed0c9e0eb429384432b05064e03393cf2ade18e431581690c3a1cec768899303260dbc4cb951d0fa228743fc95668327019c4c98a2b13fa03fc30e86390c5655bc7688a3d13b628549e781690e32530c13981bd13f2064c0cb8997025605641a580f1279927e61b2942d0f9e1f443d6945b2afa0b624c9c61d00ce18e4315956f1da24f3c314862702d255040cf8a1d13f20d441b7955129e21f4427b882f14624b5c4c949f9a98627e250ed3650c7127e60cf95a7114e28c44fc85b92a0a52cc50e8b391451569e0cf94d69da327bc4f584f71da155be31c862b02d25504033871f116e55bc18593cf266e0ad40869563ab4e558c95e556f924e290c1b28a3b0e66067c8e887d127aa20bcade858103420dbc2919292a78718e43158107020a4f0cab795b12b660c5c0b486390c56041c08293c32ade03e4ad895b302fe56d41a8837b0c9e110cadc54d78e72535aadcc28f03361cecaa887cf0fa21ed441795b92ada52a472955b98b06160427b84fd0a464c3c5e65595820a072c08a9594ab6b0414083862b04e606f4ad98bdf8c9e110c5d6c28f03362eb4add956d17b2509c5dd4bad83360a3c092942d06ca1f3ca7887ad09ee0b645dc82a71759049614795b9024a2f7aad9cba1173f0a3c5cf8b9b172e1134092556fa786041408386390c56019c30e93cf2ade54ecad983510c9e110cabbc73b2aee285451e89fd140e15bc3dc55778e7615a4abb84f7146228144fc87b98d821ee2ad9c17702fe56cc0ac80f10d0156ce0338107020a4f0cab793cf0c724d9430e953b0c56564c50a8997147a27f4ae08a06ab2714047e1553b93ea27941ac89ef13ea27ac4f285690e7254eaab7ca3b1486249c5058a2f1402067ca1353c382d218e438c955d0c520454ab7826702fe072c9e1556f820a245aaaec27303925572ab4d1b9124d5576082810102fe5504137834b0456543e15f85b5020546e64f789eb024a278a31cd1b90c721a043888b372371539e0bf818700fa040aa4bd4971ca54ede3888b36a373019c8ea8169276e543c8dc93d302d2019c8ea93b72a1e46e4ab28d8b1166550438f828f05460c5ca738bbd14da474409087cf0f964adc3da87bf17a655744ff831f26d24cdc0f582a510fe493c1988be3043655a4ab1c1cb04d95576153939d1ca64ed4ab780f9278a2f8a8dcd5651b161c7ca0f9563237120f6aae87c78e4e1c94301823f184e01cc0c847b98d1a0c3c153883d0f721f1c729833582da0cd2ab1c19d0e321c7c14782a306ca0c5ca598bbd17c61b04ac995c92b6a2f4aa87c067116605a4aa095b32a1e0dc4139826f0392072c115956326b71c64331834b025e4d6aab1c7110e32558c37b55b38e321c9438f81a102560dbc9ee8159069608ac07780e91826040cad993deab4f0ad4aa083392a8e072413951b9a3725592a87c71f00ce4754ab293b72373362ca0f828f05460c5ca598a6d2372564c5f1541f8546569a9dbc0672aca05a4a8793b72aea4f4c03395c72af247540b4941f2b9555a638c85470ce6146430085b8a83f0d6c09092b72b461ce438f83172a3a1f3c3e587b50f7e507c4ff831f020a4cdc152833104365576aaa826ca83f1a3415393b5283e0bcc9ce833101f2)) (q (ReplayFast.packedGroup 6 0x6ec08081052a1d0cd6029806882cf2c4c2f48b1082cb059c0b2949685e71f3c3e587b50f7e0cd41794b998222399490f8a0d2a312e5e38c870d0c992d0e08283089677001c46d4b3983522afe3a5858e95231d243294a898b8e12c4073c0bf28790386073800301c129c660d82a313d129be2fb82571b0d29ae5238291149d28161cd8a0494d309ec4084a45996a330c2978ab2916b14cc2928aae8f5f22d43d74a43a2260f7489a4a3185222ba242bc5c710ad123634d848c943b06a476d4a1b8c4a4d2a50cc5c515111ad634d86b48b331a8c2cc4a0d8bc25422283c56b0a0d282e2b593308bb74e949cd42458bb60912503ca07041a081c7e24a07a07607fc83c4a058bb216e2500c203041e41e24fec207041a3f1a4fdd04f228e08047fd49f993f2098c1288fce93f33b541268eb89337264c8c483d72329264e1ee83cf2359263e8be83db22a526361e783dd07b246b248cd02b20da3c8485291bf0b8208040c9481180a22042486c17f0a39242e145829f17a523fe27f84f9191122de2ed81f2916b0a2c14f8be6915717dc2fc908091372b4c1898ac2911717bc2f68c9c80e301c4a30475f80921d7a443cadf05222c4242bc5c30b7e410a41ec5c10b8a171c8d248118bb607d2271c4e30a411f6e3ed8dd08f731ee44ad84f112d91ee627c84ff12991ebe592829115c91e1606981388c73204427c8501162d18a62e285bd207513b621892548677098c98843318cda563a17ad15f22de0f548be42ef9e0e098c80542b7856e29841aa8a90856f0d9c1ab8b628327092ca924125824a0d641b58a8e824b31941ab8ab6821b4b5c8fe8ba481f306a4388871f2ae5023631c93350c72189c0b495410e3e03e418f8105266e04340469549024a0adc0118b04824b1694092408d81f21c7c082808d02d20dc4aaa8272824b55042d181cb2a8e09b207cc6390c5605a4aa08067024a03e40c982ef05ea56bc5d0956d257a0c3c346861d0e3e0a3c0cd873b17762f14a5483530ade0e349f887cf17c21ed49ce8bd9092a49f217ac1690c72049407c8193011a0674177828f2b1a0bd422986290c4e550438f8331020e1d9c19d91d129e21f2c27e87bf120213a45d58bb7276a4af424a8bce86770d443c28a6a86630cc427b84fd12222f3433992bc86631ce4a69858306a620ac6b78bb885eb5634147819d0c56550438f890b17364af42268b9f0d6a041c5ce84fd1732534c53383510f090bbeaca84ec832703e409286390c56019c51d93d514324ea4493861d0e3e0a3cac48bbf17660a9c1a991d10f9e1f443da87f9273a108c8068bdc81f30494046863902d2550403393cf03260bbcad789db13fa27bc503873b0d1a0a9c1a980f909da0bd459d86ae85eb1a3439d885705ea1ec43df82771ca605b419840f98d1a1cec07c81072b2a394c51592bd0f6219cc42b8a2109e61aba177c19300ce4f3c092863902d20bbc9b2819f0e7218ac31486272a82187438f833b09da564c3b387af071a53c43e884fd0ff213ac4ea8e21141d1ebe1a8898f0f0b1ee4137433b820e564a177c62b2b8a27940cf86290c4e550438f82ef067613b43b389e909fa534c1a8835704de1ee44c544ed8c52072c136891702361f1a19dc9eb09ee3f0a177c1072371064e03393cf024a18e4315861d0e3e28ec50c89df124e282c50093d5012e1d040cf82a706a60e343e787d10f6a1fe49ce8423201a28ba092c08d0c7205a4aa0806706e2530c139826f039208ac09295af0675049631c812502d202341b894c327a20bbc0c9433ba6b64af2177c739033a1c4438c83710dee148c147958d26ca1604415883310b21f4c19d951d05de29a219dc739172e0bbe34685010d5d064e092808d02d20dc431c94c327a218ac0338a3b2a6a29ba092c08d0c7205a438c837129864f44aae8067279e04940c989ef2afe265c39d86612a3a56fc3e78b3b1ade28aa0c9c19300ce1c440b4808d06e2530c9e8819f024a1ce49e787190dee148c50e85811056140442c81df131a1aba0c9c067011a18e40b4871906e2530caae862b2a82225c95e86612b8a56fcab4412580ce05a4046863906e2530c9e8862b1476249c50093d5133622d4769408d82d21c7c9e18125107a55540b493c3024a20f40de81930c72019c1778a3b2b762e84ab6830f0c9e110c046956d061e2eb2177c1692786049441e81930c72550417784ed06751d9e35a940289db134c0ce81cb0c3a1c7c147958d26ca13b43b38365285a52cca7887cb09fa243493e92bd092a1ad45e747678e3e2f0448c8353257a53c427e95a089db5634147819d0e3e242c5cb8ba7257a541435a8b9c867718e4315806727aa290c50c93a909da249a177c19302d24f0c092883d0c7256c431595b3037a56345ef412583264f0c31c862b00ce05a438f8125063e4da499b810d05de0e7c45b890b067656bc1478919122213dcad542ef856a5504ab1412583264f0c31c82ef024a56ec5d0956d061e1e14046c62b011a187438f828f033650b45e287d10ff213ac32783ad0ecd1e160c9812517420bbcadd828f17b213e4ad5412585de064c9e1863902d20494147958d08a618ac3d78abf033a1ce430e871f1736023c3c28a6709d614d45a147af833a1ce43158ba71796023c3c28a710d851e1638c861d0e3e06841b7929302560d2c29192451e4e) (q (ReplayFast.packedGroup 6 0x15a40678aa71846036c6ca856b1942159c1b18cc91a3251c462581170869312e2b585690ada328462591e31b520a9c6308a91826e153e36b834a886b1a6496881050cc652d409b9349248e10d40c840cf886e103c2b68569094a15ac6508d950342153c656812d1846033c6e28dcb0d0a0d945484dcb8ada15a4331865f25a20d2c6258c6106ba0a9c6d44dc5894a103c21b85690ada15ac65081a10a9e033c1a88a910d0a197c2b4856d086e103c2b5927919412a462b68569088617246e58a911952191473884b11c3d033e0d0856b0ad215b4650812d1b2a159c2218661093e4a6c34292d1019e16845488ca91b8a1b5c1a5834f27be0dbc05491aa8a9f04b48f7854f28e2056a6e5c56d0ad2110c2e48a911952191470f8d431bf651c40ab8e71095a3a2a6e2c56d0ad231846118c4b057a0a9c6e2863f1b9510de2c6840f0ad615b42219518881f10dc20792b90ad615a4909c09f146611549098cb4a573103c0bc94eca1371c5c2709526886f103c0c68567086e4dcc0c38181094a110c1f992b908720e6c1de946d0d2e1cac27486d30a2635d600b840c886f103c0c3871f086e13aa502c5c91ae9005e2e491f7002e16e2218c633077a10fa207c40f08621c7c94b871f0c5e129484d94ad0b9247dc00b8a04886312942b384430f4210fc21883bd295a0e742e491f7002e5412207c443081e54d2218d3730cc219740c484e8881f138c22184310cc21c7c480862f0c66103c2dc44e38b9252b2218c71f2a4a13a42188520881f1c64221840f02fe0fcc271843a881f005c31587270e3e12942b4844309d613a421891f70b1a25e422a88ad2aba366428a840eaabb16dc252817525721a12aa4c1770b11551e2d585af077a550a24ac13100550fe6a7b84950b720fe428c4495892a1a6c97b527587f249d2aa1c909087210fc1ff81872a774f042dc4d759aea38441e68e2c9aeb0f4c1ec8dfe8a4305fc0c38d750a4154d61f987a0aa4f06042198520aa4b139c27281870e3e10faa8ccb391949543e2a88c68a6b71d1c9ad55098aa24f22a82c3f50b714e1e21c843b0e324e1a9c9c5190a361c649c95349826e4d22a80c54b0a3125462a289509faf3f5c21c54f78d9e1b4c2dc54e3813e10faa6bc7450ca1534e1208c2ea9871d2c2c354a984ea50ea548c56f0ada15a46398d950c562a42956c56f0ad652a2260c4c1255952b6a5683db07b239eaa56ce1907be38421f4c56f0ad617dc1f454a980de0faa40fc141292e207c29c549d828214e2a4bc56b0ada02fc241546187d6482440d545da4122104537545b819600aa908c74d24210abe32d82aea40717dc1f74e638b8e398a617c0452405137e61784dea8071cf42c053f1a60a167c9924f33833e3cca688c03d00a234429eac66f0cea24229e8c3830d321caa9e1c05d27854f260d485889e573c4478c83d11e554f0e2f083c6a7831a7c27553a986824f029cdc6670579199633486650e552e96360932317494e162328652a6e7197c32e872aa67f172c34246df8d9a0d3a07ac6bf0a561b7a076c0ed01ea4b526edc7330a621b0499f857c9baf376c6eb81908d271a5434985b897331a8c5cc5363864621da9adc5530b0d4d2ea43921728f94cc61928218a5d31a64a6252558e7a067422b8582a493185c53f8082a35b1d646b082011cf13f0e34b84ea9db712642904bcb8b5216c4250801d078d049e76d8ae7051e26ca02bc559034a3f0c093941700ae16240c1812908b2007c8d68bcaa3fb475427f91b9ab4a568a8d6c39b00a6019492c4bcb834a1564093858b0e1e15c47e1810727be505c82d8bcb1daa2e64193811d01de0cd27e7c3c32a8a2f162ee872a824f156c98f8559024e2f147e1905b235a04ac1bc816101de0464284806129462ff25e6c14f04e5049e5e68559034a4ee47e18bcb235a04a40938fcf2b6e10527e7c03f23ee168499441278ab23f0c8d68127025204b40bf81a527722f2c76a924901e21c3c08e8bc907523f3c1368061047e0c9c2d882c129ed3f3e1cc954117f92f360d285591daa2f3407895611bda0474687c21724e52f367e78fc30ab200f468791ad025a04a48dc8bcd260946e62ac8fc3235a00f40da905b17964c7c03088b317f946b60d2857102b6488438a858aa01b0c3c4ff4fcf834a156422c858880af156498781a502b62f2c02b4fc38ab206040d28ed50ab64c3c3404f27809a02aa6c5cd8b2af13b6e151829113413b563a5858a9da303bc074838525aa06440948c129adf35bc4934bcb870a06942b88bcb02263b4409480a103213b460d285591796162c38880ef01d22f14729d42300564b540288284979715640d28bcb0b1538de4da8e2185462caa6b7c5ef0bd22bca6adc1fd041241425e5c1a50ab2056c0c0905b025204b40958ded0e220a1490680510b12047422c821500d200fc5e592910829330e0db828697bf549c22a844713cd2f362d093c8979708a49e44bc99ab6134202bc1a50ab2162423384590b161c54386870f107e4ebc93e916500ae16ac055935f25592f161ce839908292f0622c843c977f16ac341449b8cc2126a5ddc31718352ede5db82a305322dda5dcca3f05322e425dbca230536270200fc5af003d2ece278895a975b1a2c27c94e297572eac14d9500975726ec1518b52974316ac8b24b9f80d20134029843e9737) (ReplayFast.packedGroup 6 0x51f404284a51cce140c20c8241179608e25d4c52307020e0c1c28ba9176a15643608baf033e4eb2664c38106f51f6e720871d0306393c28f8e732476399c28284ad0fb5331e15390b2998715d49bb490f8916243a652c74d270911ae3a6846b0ca1328e1c88d050cb64a2a3c2c185030606040bf81750b1e1624387853f0f0a13a2630c5c726c1317e01d945a900f201c41441378dae4d2409b932a98970274a29920d032218d48184c498b3e16ac342416586ba0592599c6990d750abe06182ae9663240427481910196502a55fc15704e52a9e88b913909623dba199c35923d60cca552c1b91985299e13187fa945315647054a059cca28342cc42db862e0d9416d49f98e920c8435d49518d3221da48acbfd02b1211695e864c855b27e484e901b04963c5211bd4351b5608dc6688e1d07021c9c38a8383070a385c3268641177a2ec41538ba2846f08dc15688451a9a099c6f294351b56254448a484599ce21141c2838128c6380c70e85f7046e090451482c2922b0d44673817b03060e1468d8159059a2452422c759040a385a156c28b070a0e04a318e031c3a339ca4185f7046e09041568293058635341338de5108a21243b88a0512a2346a502c02f027e0212422ce1d046e09041c2838128c6380c2fb8d871c2d0b0e2e2884514310ab667383850702518c7018237048238741568d4d143200c4a638798855b0ab411b82671bca0b0c4a8d2e3042e0e1c6e642c3870a0e04a318e031c3a339c2fb82370482346c01794870ee6212c1488614855b38742de8e16846f25441488381070a281411c85b1070608dc01182c31b563874673825d2522380c1ca85f30eb206bc39387151c2e19342ea8d870b7a2d745b182ad108128a63208e1692a30e1470e8a0519ce09741c18b33070208e42d8823700460b0c6d589511669281670e8d9119a209241c1838516660e0459a94351b5625461538b30922b04fc5334861807639dc0a892208ff71fec7d891a3096247223fdcf93096e12ac8ce475f831e15c40be8577017231fa383c1af0ebd176e39992c48acf04c406b454fa91e1e620b2c6c1054e0c3c34682f302ca499a271c1a90239059618782a702c9130650680a92785125629a8199275910c633c86710b710fe61c286350e55005e1fc8443295a005c29f84950b9216242c381750e9610c433084c30cf9005ea5685c907f2005c2b7856b0ada110c63884c10992155c0d4858f157e1c3c94b867c8983110c9e483f8892b1d1c2a0858688631474386858687ff04d424a43f9a95a138c1d58569002e15bc2718947128a15b4639856b18f2132424583a907f2176c34f817f2789033e6fa8de70972346200bc4e30886005c1ff80cf0ff61bbc2a28684881f2acc22a899687ff103c2b4856b07fe10c418b8c2a8863103c00b856b0ad210c42608cb90e8a191465a44c187fe159c43087d3081e15ac0b58569098110c61ff8567081e005c2b5816b0ad2153c2188cb48a9f1d142a78cb88acf1c1c37f86af07be1ab22a7c8610fa61306a168c2a88630ffc2f48e90881f005c2b5856d0e9a103c65184552ab228a2207c0170e8e0ffc35380cf0e1e110c271867d295a130c264954909d10ffe06780170886103c26083fe881f005c20780cf0e2215ac2b4844312e625c465b8749196a138c22a8a33013e10c4a8287a089830c2c207870f020e06a49e4811d098249f21ffc017081e033c387844307fe2ce49e4874724fa12fc271867c881f15ac2b6856919421d2c65243ff802e15ac2b48cb70d72377c1ef8dd8835715440d58588819f005c1ff87470e96033c331870f0e0a15ac0b586ff0ada110c2078ca7194a4f24291854f0a420c2c18993371891153e2b5856d06a20dac1ac8aa5122a317a290c6e125fa5542207c0170cc21036387927c87ff033c33080170e1e15ac2b6856924fa3282067c661002e1c44386844307e610e4a9387a0802f110c067840f0a9e005c330865d081a0ffc29084e887ff15ac2b483fe881b005c2a7840f019e15ac2b483f307ff1ad4647401789c6110c2a7840d140a005c20780cf0ace15a44a883fe940b0e7c1ce839b1fad0ffe48495472a8653dc2dc83ff0f42063484d872a881b005c20780cf0ad615a464784c92959005e2a7840f019e15ac2b4801712e6323c4b8840d140a0ef435a84e32a0928162b580cf0ad2103c00b8c8f0a9e1ad4207854f002e15ac2b48a05081a25c44b98443121210fc0c383f52a75103620780170ad6033c2b48c8f0a9e1ad42078017081a15a42b5897112e62424553440d888617242064aa78ad2005c207856b0886484c3d040178a9e110c1f99393270e0e7c330848b077a005c9ca86d31ae9005e31780172959153e2a780cf081e15a42b68c870ad6328422183f32726130c206454f881e15b42b480cf190e15ac2a28ca0881f110ca9140cf8886103c2c380cf0aae103a21bc31329fd033e25280cf0d4e1a0221ac1372692127c2a7440f819e1a9c25286810ad615a42b6840f1942110c2a5856b0ad215b465086cb094a0fcc83286612725033e20784a50e0a15ac2b3816f02d61bfc2b68569086e32844b189611b2a033c5538c2301b610d41a8952d195a1b2c9ea866f0cea1bd4630906528e20ffc6638c4a98c31b2c9ea866f0cea1bd430d906503060ffc625c1630e5510d621b856d081e)))) (q (q (ReplayFast.packedGroup 6 0x2b404a80810ee61dc43ef879901fa0aac2f381fd289e171c6ca83a520b21d6435c93730d6e500439584a90966181c1a086eb20ea41ec28986d88bcf0aac2f388251b51179e6d5940081fb01bc05680810ee21e643b987df0ed6481c2f380fd05570f74a0040fda412481c037839501fa06b40fe944f0b8e41142ff92870f1e0fbc19482ab08ee411c43f90748bcf4d842f385c701fb3f6407e8fc89aeb11a42884d459a8a07f46ba4d459d9e082c75848578c56504a288c1a700a60e6c92980b9013e026400f94ab078e167c2d48511007e0eac42b802a8a23494c66880b90132027c2088511082d2f1e3d7844508a22f1c1458d44a0374c141364fd791d60a4446a4a2d935a0a8c5164fcb95e60a4456b4f939f262d027e0c28f15b93ef61478aea9f73268c1478ad686671b041994f938a1205a46734a2d96320a745164e7f93760a745604ddf9cfe377a7a3c6610d09377e6ef89f09cff0a7c15189a29cf32c0c1ac8b2e94830a7452049c9936a0a544e44e73a2fa082c8034e71938e52ec5c545118a22100a376d2e70dda1bcc3954e678b4251ca720c999051e29b271bcbcb01aa487a715d015206612c47a34e2384ae4b0a70ec7430d09385e0858cd09c07198425048578d2e53a2200c0a3080120f641e8857203616f480c4df58cde19d42dc49039bea191c4814df5a32a19148d24def87ea1e826f2c3f50c15377e14e8af2947f28fc71b4dd983423b4408e4a3f853e0a7451f4bb997720a6ca674dd794460a745884dcda3b645d26e5cb1905222b82219c4330821371e13381d49b8b1bd499f4db384ce5332124c5dd0d2e0f2a10fc24904ee17e46d98009043d36f610b94369b7300cc99e4dab896e04647a54da99b5208141058fca9b53410c0fe907c9b3b0a2c14e89d49b2b0b5c08c8f4e9b2336447de82052031364610581fd20c52ed65da820b03fa41aa5dad029040a3f022d8c5b1176935d61028ec69ac30a7c145829d13b91d4e3a9904c9ab7084c0e84d4d9a663ee41028ffc9a67082c6ad4d1b8c5a023268cc70f2919100620087a09a27083c104903a99ef21fc9134ce7813a0a12231c09f0c56118c3d04cd5820e334634b84e899931d1496d4785870a06a441f8079265a015c3c24ca3820a40c25fbc0870c992f2e3519300976b08a443a47a586ba0a9c9da93f32739154e2a987470b151e7e2128e0683bb081432085d50b7a08e413b87a50f3e1d540ee83130be12ebe0c8811b06092ea621293c294e71a649b1476f8d761c5491d83ff03211ace34584f90d651c76090835f0291140e2d085b10d090aa6009803d265109c614f82a3136d01b60368cf683b313246f0406d9cfe01b46b0826300620aa43ac8381070a07f450c87910f32481c3b882391b3a518c6be8e4080db01b411b81d91bde33dc73f8c2f04ce36743ac827703d2481c420824104e2361c73c42a99cfe33dc2818d610b8a0aa41c081d91bde04ec1bd82711ce61b6c0c4818d02f6060c1c18141262634cc9d98dbd058e04646eb4503870207646f7813b06ee099c67b8d9d0a0616f473c42a983b237bc1c0813b1c4509c61c083850bf217dc6ce94631c8107660bd818306a20764699815904e204fc67b427185520d4438e87150dee1dbc0ec8d3306a20e041c28cf71cfe00bc1328db914e63584138923728c61e6472087711af929ce03682370fb713246a3476f83b234cc16694351b790aa60ec8d3306a20e040bd818319ee056409f824f952651520ecc06d046e076466a8d6083b30e041c193b31b7a01b411b81d91ce6102473f8cf71c821714018876e83b301b411b84cf0b920e041c193b31b7a0b2c38e871502f6060c291858b049e076436e8e7e849f0d440edc71d0e2a1bda0ecc5230d0a307c61b86610a4a1474618406d9cfe0e041c1806d286636f2036c1db1b3a17e42e183910eb233dc019825100da1f6c6b0824f027635c43b58771240e1e64a3781e903b2071a127c1db1b3a33dc3ed8d61049e37bc0368251006617e42e183910eb20e045d4920728de07a40ec8a73262507660d782ab05521e3c0ec875097530e044208d9714e71b6c1bd424f849e0b2c9038791246d1f6e67b803303b636742e187db0276140c6f7813f1b8e34ca281c2510eb20e041bd86db1b2e140c42047db84a21d646b8876b0a07481c11cc27703d1076e2e1875903120e040c6817b03060e0c391838528c639042fb81db1bde1f6c11c813b19ee0564132806f0ede02146b0876b0ee64b8c90487df07de0e9428182172476375c2748e6705c60b142388bf68fb700cc67b423983b637bc1c2838128c639042e18759031206340bd8183047233dc3b78d6125c6085c6eb82e3058a29ca3b7c06f04ca17dc165923726261e443cc92090ee20fbc042850306be48ec6898e668473076c6f783850702518c7208d33017a0b3467b826500de04fc3b741db870a0e04a3183a103b6332437a841483b70e141c094631c821d640d78cf70fb634cc2fb85c303b6328c7338661006605ec0c1815b097e08e23b7c0850ede486406e42398dea0e0473c83790d024cfc12086a71ac246b49d891d883b70e141c094630fb634cc05e8cf706a20e843ac85d71c56105437a8cc9027608e40ed81d9175108e61c2838128c6390403780330bee170c1c88759035e003c3a887df0fde1dac1d28d0507de) (ReplayFast.packedGroup 6 0x27e2835c4cd0829410e2d2801903a53f662e391d89b73116c4f944d789ae14324f9c39b073a36e22bfc53503321ccc27791d713e615fa467cfd92086233a17dc2fb03ed41962218410a0b70e641cf91cb238e12b48d05043a0862602822c70d0a31410e2948976a0530e741cf948aa0374d0496b4fd99fb214bc29a89729fb3233429388c69f933f2429b853512a53f26460853111993f06112826e9f7b1d3491f4f9383524fe279ac0db2a593b3e0d48ed49d671a5c4804eb1873a0e7c36595009c6f18dc71b46fd875e4d1c27a86fc9c6f0e6c1ce80a9088137a62da85a50d09378e1cd839f1b97041c273497f873e13ec27f84f112fe33544b14db98c5610e26dac12d274936ae054920a9b533de47c085051ef93496582887f01a2186a605c59f0b562112409c6bf23ae1cbc4099320975f0c8c97d4ad9a3da4e822a1cad3062e2b0209cc1a127bd007e09c854300a6007c9d083c70b5604e496d87450e92167c33f424f86d6093a549c20b041244f23c2c24f1526302a3b7d2e508291d3e0d095128ddb1bb459384ff161d1bb628084fb162519961ac95c88a874f0c22d864e898337a40ad4245a6fa4e84a5541538e924b6a09cc01f070a0254029813927422f1ca5583c71bc606040bc8187013a167c2d485ab0bba0a0497a80150076054c11282c1179613041fc824519aa150c3b793c50d09150e36586770941130612286b902390916193811c82a7014c00f8bc7013a142209cc01f15b2014c260824523da150c0348013002a00fc09c8153265a14220a9d3c307e64bbc3048425092e4df41c28095272e1e140a986ed04e5054e088815325a213a43a786650e55054e43f8d9b19aa1d3a09cc01f15b2150c029806926fa47b424b82450982025401f83850a124cb45d7841504e6054c09c854b06f52ebe0888baf10fe13a209cc0150026054c09c4785884a1e122a1d37d23da007c9e192ef048a130404a839b0222150c90f4bc7a742378c1424ad9807a0cd404e81a7260a167ca798864907b0d647994615905e4fda2a1c385034e018c0c880d300ee394a154c22506f609ca00fc01f0a860aa46b042ab8a023062154c8572842283400f805300d200f42a1945704e618ec56c8241007a00fc6a28da9107a09b415494630be616a45da861510ca01bc155884095b3007ca2b8a0d0a86014c034803d1a660454193849706122b5e19c826c8ccb199436c4543803e150c093874910ae19323b7d26d0db236343348cd48a87007c2a1865395d20a3c4da4543803e515c029801f00d200f42a1876f0ca63494139826d06e20ce45e38dab0e72007c0938a0d075a114c28093f7104e1fc4327845b29563f045e58a1b15b2291c7698ad69b5726144d18d758a023aca6abd4630829349600f805300d200f4093803f04da0aa4a3185a90822116c43246538ca626c23b7c01f0ede049a2a1c01f024e014c034803d00760684598827306a20dd45e3854302b604b4692874d27f5349669289b1135e149c6ab4d259a4a194a2a1c01f024e014c0348015141a148c6ab8d750a86194e1478ae48a87068442b85550a861d346d585ab0942194c22f94ab0bba49f26d5d41110c935d642b805300d2005404a89b11346269c3a68165134a0e0c08284971b360c226abcd251346140418b92509a4b0a3c56b8ccb88a632c6280831729e12f1e7de89b696630dbc96c4ae7892e0c1a3b7c857194914462168432892f17743518d8c88d748840ad43e18266556a07ec1990a52481200fc01f01fa215c23540fd803e119c1f0829f01fa0a2c5f685ef06361cec00f81a70b1e4f24514874714da2fbca5f87cf10b254ac2a8890a87c33f5c00f806300a60e6c233905b2ab20264a0594ab078e167c2d485dd24fa125c24790ae803f069c07e83ad003e2cc43d7819f0e822f1c288876f0a02160c1f088270bd21fc45738a1b2a062c1a5e3c44326122f1a598c857196128c61ac941c8edf28c459545118e82067c14f828b17da14042f783e0803f4d5407e8a0d1f261c5403181a7003e02d422e805329560f1c91e883f2482406a00fc0fd141a1c543878063034e0254029839b0172027c04c801f295600ac0d39253246a018c598811d1c6e0c9a07ec05301fa00f40da8d950a2202d405b8095073636f43b745e78e9636f435d42498a6a066495940fd81fa355c6ba8b411a4a179c28880b5016e02b40318119022a09b4124806d1996416c3d74ccb89ea13ec6e58cd526ba332c11b947900de36e49b04d5781fa355a2f3c0fd0bce355e6ca8d750a2202d405b809500a60e6c0318fd70edf1dbc6a6c45d29551dbe66a81070ede0472692cd752a15179e6928d750a22014c1cd8425003e52ac1e385a90bce02d405b811517f220fc03c84028bcf51942f34d2581fa35d428880b5016e35340318119022a09246ab8d25286a36d41678fca849306e404a8249032136562ee86971b1935366ba85e784da2d02124c09500a60e6c92080771b1a00ac0698cd481fb35d45068d452a1634cc12480fd0bce2ed2699cd332a2a35322f3cd750a22014c21294ab078e02d405b8063168209b4a329241107d0926018802f02323cd207eca0d0a22351403780ad0492364407e80810b2a173c3b588650557482420c83ec849328346a28053022a36a49a58419049252ac9ae84e881fb351403780532942)) (q (ReplayFast.packedGroup 6 0x647ec87990ee21f740409361015a12940348085064a1a0a042c08523b503060078033010a16d4014802100320e6c1ce839f234e46c480f912100de030404080ad00d204640fd831f1f2e0afc8da84b10faa437a060c00f0736407c2e3808522420e7c8d887730fbe341408c8f96815f464c1e683db236902161c380c1010a0ba42c980c1001e20c401c820923b21e643ee80af0db603d437a917e815f164c057800e8183003c418839d204e45a42e38039041247643cc87dd074a129473e90b2810b0e1c007839b01820e241c58d53001e00cc1c781ad0b8e08248ec87910f3248243c787710fba02121c5c00f1d86171c01c86db001e3cb490787a301eb003c90783a5109603d43cd820923b10e2600782e90b8e00e410491d90f321f740574333a2be0f448be40af8f0a0e92042c00f1062148c1cd839f00de021404083ef07da065422480af02460ec4311842323621fcc6828d7885d336d400740f5a2ea401a060c5f7207a003c2fb80f50b2200e410491d90f321e543ee876101820b540078831074a0ed43c240f5873e4722060c0f50182030c006800f04122a2401c859123b21e4490485ff0bee0e2c1c388310a460e741cf8d6508ea11e41f5856f07120ba41d986891202257c9a48eb112760ccc4b742e987360e7c0bb81a70352068427388a712c6230c229920481eb003c2fb8399073e359407a81170ff503d600780390b2208248ec87910ffa359441887970f7607041c48a8907160e1c1d9868912020edc07a831d0d16247a07ac7fd038217dc2cd838f0d220ba4244896f11c2142c1f380f500ce1d444389499114d0ede00787950ec220c41dac56323590ece2fd85fd0bee148c41d8839109a20bc37192cf07660ed42ab8922876b2604478858f00ce22ec151846513050ece1d98067076a260445d874d0546260a1dac6f322fd0ece478874711d107062b6856b0911003e0e0839f073246640078477076a20c480a847d035a0e748c8838f234604642e285f7222e11cc3c7879111c9003e1cc901507660e6480a91a31062070423e838f0736462c1ce9191073e46641db85f7001e01bc78843b78bee1714006800308f6071c3c68791076248241f843b380623c42007c1ad076e0ecc1d7800f0ea220143c888d8876f06b41f884850fde1fac1db879b100223669148488890b003c3f783f0876b20c41cc839b23160e748c8839f233240540e0847d2aa60ed2239c3990736462c2e991a0876b12942da85a5071e0e641cf86831d661fec48f83b508e61e3223ec4a5073211f47c6878505ae1bd48a9447d873239f408c915305a2445a0e0c399202a11f40e082c7059e46920e0c399202a42741cf8399233211f4061865b202a06b41ce91910736462c1c781c12aa6071c3c887fd1ba212141da83b711b21e3a0e0c399073e466423e865b202a06b41ce91910736462c1c78119222e46842e9820d038244e43c8447d873211f486b48e58412070246cc3e70ea111f61cc883111b23e3480a95530b6a00a42d2839b073a0e7c15f82c127c64d244728d4108fa0b54191911688fb0e7c1ce9349073246648c8839b23160e3c490891f08fa0ed48d1878d835a17142fb878d038d23961cc9015035a0e7c8cc839d23220e6c8c58831071e1bd48a991a305ae17142fb8921123e071c23e83b50f1923662da80290b4a006426694cb0d0920c62da839907360e741cf91d711b23f248c5919123324054282895111ca1344089811909ce445c48d82d1058e454c86b94dd296e4e94194833912be42641d7883092370e6c1ce839f1242247c9d28519075e060438c8441123525461cc909d073e0e648cc8021003201a425284af1f1a254486b80c30232479c0fd90290002416a4a8c1190b4a4f348f189f912a1416e1cf839923320e748c885050736462c163865b03821e4490487fd09120ebc1f550298042006425283990736462c03481fb23b21e443ce902920c2416c2e989f923d6435a4fcc5a5279a478c17e89f925d222ca8f5c1ad073e0e648cc839d23220e3c32d91398f1e17dc8d150298092175c0f082e105c6478c86b4fc9a3ae0e6c1cf8fc9095a46c41e891c69f93006401088d900d207ec6da88dd8b8e23726dac39b1aa7407c1e8903a91b3475c1cc839d073e02b446c9015204e4aa4761803300de02043b987df22724d82472c39d073e253c81493a51b6a14644ae81750e1a162c7e448d9a3ae236403391db015a0e641cd839d073e354c8f5905b07a2170410691912332141479588e52a4240a429b88f0a3d7019c8ed85b50b4a0e641ce839f23d646448cc91a10a0a083447290290a324a0433f51eb8b8e00e41d282092849354e1cc839b073e462c8d891b50b8e00e4256820d1aa523668eb85b50b4a0e641cd839d073e046426888d9231646c470d84ad129e3ac434248d987360e7c08a84e70732046426888d920b60f448cc84af1f19236603388d9129a0ebc4a08e3725a650028edc39907361f928ebc3990736467e8cf91b307a2472a3c2c5b50b4a1294342424f849e1e128ddc0f109a146b60148019073a1b6c2ae80f71f3a483c7d851a5a22e04647c6519d86460afa8bac029073200641cf84a5255238ac07b8157207139f601480191cf944e62e1903ca1670e741cf91bb09623e72857c38722a542762e291a2a1371bd4268507d8d32) (q (ReplayFast.packedGroup 6 0x1574048c1c501220e241d882210a46155c29f895d129e1afc09184f912b62ce41b5846708ca11640a488a312b225040cb873f02e502461d88221004216d401485a500323a342ab8091057e074c18f809287130e2411043b189e208866f183b2838b25fc4a94021838a13d41d88221038a134c01082a507320e6ca9e897f0e92254c968855f0a8a24d4466897301fe048c1da89f3128e0ebc1db83d9079b0f7c8c643b787320e6c4c99188876b15b4221845b08d2251c45783af032a023c3c387f714364b6c48943b18442071401083b5076e0ec42b684d3054a148ca9e897f12a64b442ae855f0a8a24d44c088cd12e61a4439886bf107621341b5927e876f13d40e243b58442071427a897a8763187c31089471c6e244a110c1c50042155c1528551012313c427c852312b625742ac853f25a22ce41108091125e119c232845902461afc07f88a312b225040ca873102e7023c30f8172838b378c1d88963038a0ece4a684ff12da2ce4232894d09fe25b459c896908ce0a8c45343b1838a13ec4a6438b861a24c20e2c1c50aa254f20e2c55f1186008429181c5054a247c1c592d112610e2e39a836b073a0e7c153830d127652fc9a487cd12be213435f86e08043378c010838b071f230c2af894d0ab225fa1c5c02107120e2c2af84f511990e2e2da85a50d0a0e2c277856311810e2e2b188cc871315442ac822189e22302048c4f1129d008601085510aae37a2010c13b1bc600840148019073e0244174838902e2012c11084a901ee3df21c4c38906c624721c4c4ef06c6248a174c97f129908861cc839f095612dc8a840919bc6148c1ce839f012208844b1895f2692151c49d896f0d824c54399835f2645088604884f5044105c61cc839b073e05c2110c54512e505c68a884d5229902460488171128e38dc4898db9052225ea0b8c0911bc613d44a18e3712220e740b888a708c60a444b441719c6e0a3c488414987360e7c26c84db22b902462528de30042148c2ae809109ea25bc222836b0e8206642c08829109a088a048c123071e0e641cd89631106260435f819706d608840b887830f92282c0a381490a1a107401780bf2006453404887d718c105c61b587350b6a16942d985ad10e21b8c1398e2302e105ce2b581730f1220e440a84d684430e6c1ce839f22b213548b340219bc616d42d280210d0a0e24010894d0aae012a010c5b50b4a008435386f50cfd07162ae896e8183065c09181468043030418585b50b4a1bd433f81c525a200841a8822112be25dc499939d0f621f2c8e894bf12e6155446340218042030437a85b50b4a19fc0e292d106160d441c583b112de0ba49ce43b18a4652cc111886d10e61ed43e9939d297e258c2aa88c28717148c49c94b3044624d443985550fa652fc45f42e98a461ecc3d8884d0f96474411185511301088e35f87350dc108861ce839f269215241bd41c58b6a169437a867f00524672060c021071216d40148399073a0e7c2af81c5057e0b049a480c112da230c4af867712de13345d781a912c641949dd40c18b6a00a4160833906520e6c060822305d20e2c1d883b304423bac16a8ea087670e6c1ce8f9505aa44721d8d07f05aa3d421c5c3990736443c16a8f8685d30e641cd900f07ba408a111c399073e135411182e907320e741cf82d51d4e3e2c7cd8f53044301bc01885c7049617fc1d282210fad0ba68098ec11faa070c81b422387320e7c1e79114838b008411184cd0389088e010896d25a224c41cc839b061a42d41e790b6838b0e6c1cf81c504460b5485b84d52179088e1cd839f1fca13547f041c587360e7c7ae84d51ead024e1cd839f27c604144a6811d0352012e27a895280430e242da80290b4a1bd4060867f038a0afc1608339064624b41cf839d2692248435f83291d66247c44083510a460e3c1cd82e909aa136423f838b00423aec79f901d1fa200cc03781c30bfe04f4372877714e621c4903875103ae012c049822280433acc48f84d5004200641cd83b11d422a245d781fb034e01a21d8cbaf034e068444b88bd00fe35921c5c39907360e74785900f2126461c7c380310496038c9c0927685d30e7c1ce832905c21a9c1cc82e9231e425c78791152026092c93b87a70f76082418e42e99d66247c1cd839f09ea0f3c1ec8923235216145d741c58b6a16941cc839f0cfe3acc48f81c509aa43541ee90f0838b0e641cd90d107ba438207ac263200d03062668e7c810b171c0e24081801e09042d2801923e9003e0408399001e03d41099061042e445c8d080850b4a006406091f52346099c0ee909881830e64040800f01ea085c857911681030e6c1ce8081234e0f448de40818102170c2df91cc81030214037800f00520e641cd839d073e030407a821704261f94040838705d2210442492090fba480c9b084a507160f448d88e1b22be34147468f9687170e741cf917d1c4a0e2637a878485d30a8c91940818bee02140378033071e0e6c1cf808126961dac3b992090fbe212c90193611b0e471c8da907908ee11e41d8870681eb410c00740c1873646dc1e891cc801f003c042c39907363caa007c00f0736354c00780c107a20e748de800f0b8e03041e8803300420064037808503f601a405680810ee61f7c4259361001e1e1436d920f23990216037800f0b8e00cc2da80210b4a) (ReplayFast.packedGroup 6 0x50b2007c00f1bb120e60078df49063003c605482d801e4e9a2d8c00f0b6120560078c5e8863003c2184805801e53da3fbc00f10890ffe00783fe8fe7003c48a47d5801e394a076c00f01d91f160078bfc8d27003c34947bb801e3b423dcc00f269d1ede00793d48f4f003ca7347a3801e30223c6c00f12111e260078bf88f0f003ca0d4785801e2d523bbc00f28091d46007938a8e0f003ca0546f9801e4fa2379c00f18251b9e00793c68dcb003c94446e3801e4ce236fc00f25051b1e00792bc8d67003c43a46af801e498a33ec00f24b1058e00781628ccb003c3634109801e0422081c00f020518be00791f08057003c01545b9801e16e21f5c36b297e4bf41f5425784aa095c78a46258c4a140427a896a8c4b25f427c89608c4714c4370458f8e1e163a23fc47f082118863ac8d67040e3522231c36b08c517fe39a8a308bfb0dc49b645fb8e6e1aca2dac0391cc516ce01c8fd88b5b1d04acd45a58d963f4a2cdc21327e1164e0988eda880318bc2004585802e34aa2a4c0171c11143600b8e5e8a17005c72e4507802e33c226ec0171ca9136e00b8e5889b3003c13a808925a9135e0cc9204891314bca9740f981f25392014c4f500511216397952a88ff105c2a6840288ef027c3d04475851e0222239c4750a6a11ca23ac8c50a4e232a239c52f12e10bb617682898512022222bc353061a331a176c2ed17e20224033828f1111112e0968549261d0ec6197808904ea3f5a197c28b01110cb60198d7085db06d40dc826b243a022214ac1211e69022614a81b70372514c04442eb820e3f0a14bcf4d05923faa044c29508ea11cc044847f08d9022614a82ed011253f4225832d089a11fc458408985da0a5419781bb036e06e4a7e9423242a09fc38f861d0e3222c40448181030e0a5c1a7873d05d60a6c44442eb833e227444c856908ae0bac24288b911260ec41868f330a4e14c423b4485833e0dd44498885061a0a9c0908f330f6e14cc29488a508ef22849e288a885d706ec0db81b9218e4234175905488af0d445f8432f85da115c14a832f05460ca40da81b9065a11fc475848506a209ac23b4485811e06740db81b9284609fc38f861d0e3206040c38297126e121418594a2890b1d048e88f330fa2148c3fc842308420eb41f284eb0a3e259c4ba869101fe141a197c295054606ec0db81b92846485413f8719264e24fa196c475036e06e490a894885db11cc14a847f12f253f415188ac85d70cb419782eb05da497a23fc1b70372485222bc295036e06e490a845688fb13f4856447b8dbe0dda22bc29508ea53f422b847b089622c4226894888f706d40db8edc88af0a54a7e847312f20a84456444b88e60a5423a8457089622b222bc473052a11d422b844f128911e67f18ff505923d0a225c44b113d11de4828355127d11d60548637154911ce14a9423036e06e413f81790e22162c14a94fd284606dc9d081b904fe02240bc871f052e11cc30e85b7004e06d42d781b90a7e091caa084a125ee222447b88fb11f223f4278885a88e71c449c64295aa8223cc14c8295111a019c46a446988a63cca231c52f044511163188286883b0dd40b043f1834a15540ad43eb8dce1be437243e784021f521dbc6950bc50ed601f806887673bfc8b881411ef50ec644c889311722274a1388a4824f3584093439f801e061c05180a718be04721cecdd705460a7c4d5439b801e19c433c93e8873306a42ab8ed4871f1a64183416d89ba05b4963438b8e7215f2040c68d06261aba00cc6c1033e1992007c019001e02048f4438983420562174c55d082908863a38a1c838b1d1468d864c80970d9418b91d08053189441640199bc600641cc839f009608841748ecf119a0714268867701b2248c4c0836d0052233c4b980c10f0621c41114029844200641748ecf038a19dc4c0804b119a248c1b6839f0732134406c85b500520e749a48519127a0b049688935054e4c543e187ad1b060c2c94041c5844200641748ecf12a613c40e242e985d21ee2110c4f5038b012c00c8399073a0e7c46181c5129a134406c891f0442258c0cc83890cee25bc29a873306da54bc4af9349127652dc3e292d1054e24c21c4c1c5129a0ba6a9e8221803216d42d281a91daa154c33f41c5803216d42d284a509f6258c0d4858b1daa1d1c33e40918956466a025c09104420064a0382e909e20064a0382210095024611080910389088600c8399073e46ea0e2c1c500ae258a0b9c4a71f1505c60fb828481270c34a16409189f22eca012c1a102b200860bf811c803300646f1838f09ea024200ccde3012215e4049953d0b6a00a415f80210b4a00640e980250d322e6caaa40939bc602440b8809325a213d41c5891e82e3378c04885792a7a378c0b980910cee05c427a896e82e300840b881730cee0e241b68220871324b41b582218b4a00640e9832507320e6c0a4910082e702440b982211bc60712110c4ef09ee256a0e2c94d09fa25b20b9c0910af23acc27a82e882e300842d2801923ea099c04985a50032074c19280671a765324a1082811165024e04885791bc654f2048c0910aa2378ca9e80930122154401085a5003247d413385a50032074c19280671a76532414095ae812702442a88de312c6024c0b8839b02930f741e79162812702442a880931302157c1b588cc8127)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16002805a8f87001442247bb800a22723d2c005273511ae002846a8273001409c400f800a003a3afc00518950fe600283f88e5700144304729800a366a392c0050f751c8600293728e3700147e74713800a4bd2371c00527a11b460028e768d5f00149104667800a367a328c0050ccd184e00293de81a7001406945f5800a1b8a2bbc0050da115d600292688ae700144294571800a4a82292c00510d512b600286ae894f001492640c5800a0312226c0050e5506460028190877306846f6811c82fb001402d83c6800b15dc2ba94ab02fa00141d086131c5d05f646d83dd000902561b58f32800b05f400287250e2619440be8095000a1d7a04ac17d000a396c46d817d000a02541eb8e2682fb05f4709421189ea322a07ec12301f9062e27b8926800b00142058d1682fb236c1ee8524800f1324a244005800e062c0be8ccf000a001c2264005800e1c840c58b3b03ae0c1c46d82110402001425394bd095a133c8f183b90d52249c16383dd1b5d129e003872103162cec0eb830711b6084410085c1000a129468f82d5287a1e6405d877b1aba357c33184a684230844930817d000e062c08e4211842235440028007031605f4267811c8423236c2b88037042220d22b8c8db106a236c46f81d7000e1c840c583070422236c2df8005094a0e943ef877d074215c40a0857319be02f407183d1059202546e94573a4c2001429185750ae6496c268457181be02ec05e80bf1aba55346dd44ad800e35aa243d2090ffa121a253ccfd01760afc6af43b9800a12947098dc105b7171c16384ac800f0b6c0038d63000e0b6c04a8d5507ae236a003c8db000e08041dc8e35094e0f7c1eb94b90ae23604202894b1c4d15c604a8e390ae233aa253ce6b094e396c2028e8319f639142b8c5f71432488c66c44a787aa129a1dcc3b9000e080416d80d90b820014252852309a2149455584ad07ba22f21dcc005297a133c1dc852507ba129a292c3b90aea15dca558e00895f149c52544ad8bea4cec04242f3933a2654293899685b7085c00285230aea15cc93085cb24e6074c00a8bc8830b17a42f68a50800b0bcc00288db2892061416d83b9094f025471742f39676236c10287130e421aec19282f2800b061400285710ae62a8a179c185000a15c42b98a49161e14a4586418585e617240c284af1a590bce0c284ad094e384a0c2d2a3030a383c2598e6a830b4a8c2e48185289634c20c2d2a30e510016291818502fa00140ad42db8ae215d4280818f89f2321a002c18f24c203640028cd31a1a148c20a8cdb1a11063e0c7852302fa06140ad418f831e231406c94af05b60dd4461852485b752bc06c82db05e614ac0c7871b0a490bce0c782db118a148c2b8817d030a1c842b98b8527720dd40ad8c2b05e60c3418a8c4d163a53140338be1051e28ca179d4af01b21a0417984a70a4b001467a42f381b20bcc226c00519c10bce2b985711856318c19193b3189a0a9c6e0418f85b623142b985310a4a0bcc0c785750ae6329c1ba8b7c85e730c41ba8b4e831f0b6c2778525118a0d440c783750ae615dc5b487e30ae615dc5b48741033e1c84186831516b62b34a6280291679063e16d84ef0a4a14c446283510ae6063ca78830b062a2c8c03388c105e60c3462742f38ae61c943909383051e2f920c7c18f08864a3422642db918a148c2b8857502fa15cc2bb82db191e2dcc6348c8527720dd462b8c17192a067ca138c4105e62c3418a86c5192629cc19181d7075e30e2362c19f09ee1a2c41d42f38ae215cc6478575190a15dc634872126d21d040cf81e300522f3a16dc8c506a2148c0c585710aea05f40c2872105b61e943e18b7b191a4ee40ad8c5d183e1b140cf874105e6311c466830b119523362ba8c8d183e1d04362819f05e6311c0c5872123a21f2c3df924f054a233418447c38a4605f40c2815b118a0dd41a8857516e22d2c2b882db0f4a1d041b98b610d8a067c1798b5903161c843e188cba96e0c123e1c57516e22d2c3a086c5033e0bcc5ac830b23a21f3c42c83230c962de23d2cb7506ea326a16dc8c506a2148c2b8857502fa06142938b75190e4ee40ad8c591832036446587a518860b6c0eb80d919ca15d42b88c870aee0ebc63542db831615c43908309054a493c3e187ad05b629cc64c48cd83ae2cea465c5710e420c3418a8c43161e53140338bd1118f0a3c51048c58a4605f40c2815e918715c42ba857316fe2e142388b748e3715c42ba8573195a32e42388c9a889b15dc38d85250a4e31bc2268a268e3715cc2bb88c1089a1c6a460ca1f0a6228da179c691061a0a9c179838c917f006c03448bd9b820b3c6b148a7914e30da45dc71f284122e61918b3291671564a0348b18a6e1b82457c6c70ca118866d28620915b1b9441648a9851e0a7457240a78146029c373486d90da042c27348a794f614bc61548a58e9a2cda451cfad1f523e3a444c1a1261e03c401048758a5e21d223ac61b08050a26aa0847505122222450c3cf1e35227e2a6812d23e5016e02d8ddc913b1b8c0ad48998346157c44bc7c502b5224e0d0815c911b029c0154885833a5722441c3132aa10a5636082949103122c9e285472a6121d609192c725ba52fa436c4e51cca1a6c15f434386860dea42dc53d0b1605dc9e248458bb22f12249c4930cc6035a41dc3171b62) (ReplayFast.packedGroup 6 0x1f4084436986c20da4540435586aa0d9c53a4251869a04bc1288348931b0e0c084802b0322034418448f9a4a623e2479c5330a62294a1e6c5350bb502be47983cd015e462c1ea91a0879b26341e983cc93e700dc74a475b87b248ba085c10b0eb5126624c861a933b0e040c847e395fe1f8a4cdc2ed1071245676189151e05265e03c83ff08050316081802b018a047212fd17f04be40f23f1c7e3132b0c6c49342ab8556249a4c9c96b266d260e02b837e9303182c2dc423d80ee08f23adc48f09cd1a963ad85350a4e2aba0d5c467035505a638b8980816705a4059824128ae05a405993552a1505a6120898302d21a944c94983932a260c059832503f3086402881f8932b09049d546a580ce260c05990170a023294352499384824eac8f441f98432527c39181f8930702cc120806716cd2606305896a92ff1b5ca8648e18bc616e238cd22726f91a9614c951a8a4b33dc90f4437800a0f22055c0230155095e39086830b3e1a92129d46b057d074634684368167074405992152606344412340b384ae074413a808904a60904284930728a61c4438c80b302d21494372866f11c125f64b5844c91c30de415a88e08fab0e14140920d00aa257a235c01b0fa9095600283c483a3095c13a808904a6090423592db0e8a074413c805112fa0dfc0d088e50eee1f1401e825483a318b412b82750112090414292cd014a074412a497d84820144965897d04ae095600f83b504a925f69aa846a92cf3ffc4b38f7488d7090412b8509013a09d4044838512fa069c4bf85630eee11aa4bfc25312e609041bb497d8482095c284825306f225ce0d3809d00c6147a4afc57103ed21b60cc819513610a6e922886c84af095c1208973048d095e14d8cc904ad1f5600887d49143330c34f85b884af0a6c31682750112094c1208257007a084c10b882d0caa008c00e8179030e0dfc379811c84af0904129837906fe0184118827501121bcc14d825304820dfc0d08379067e056c327939923d2102c1ee825684ab257c4bc825511423c2c1eb8f1292f740441ef901891430f74450497992f2403c1eb901892f30f741e7902292ef067444287011cad25d6512831313ed25ce01e8213050202cc8fa429b84824eac14d49719a06152c20b496f8aae11b24b6cd0305d125ae350869d0b71147e13a8089070a08c419f810303210fc640283ff0a3d0a6e13a8089070a094c120829b2732091c1f8821903ca09e48f483dd04ae00fc2e483ab1a4613240d087c508d525a63a1827501121adc1fc883887e30c9414dc06704822ee49cc829b137e1aa48f4429b80ce09045dc8253042a53ac8f4850109fe0a6c5db811904420fc41bf429b85362d1212bc2572a21259e16790c492c71adc35c844c92c30684235495f9e56095412ed03b202a0f4480f4259867e0dda129c2530482096492541d1807a0744059882d050a0074975425984a6085c12c838704a6534c12e45df80e602aa12ec5df04ba46148ab83dd22fd177e7838efb07ba3c0a1cad10107ba441a1c9c7150e4e19320a4c14922aa0f5c8a642fb87260e548ac425b8bbe0bea12cc95f04b6096477c495f9dd2097488647d5803a1f524aec18102f205724adc05327862f1a4acc1a1107d0ae615c85b884a7094c9614953823604540c841f98e924a0483e857103f125463e28190929f0324015494d8b92130c7a349399fe20f5c7fc477982061de20dfd4f500b62d1a045c08b037d24de49c89368a3b0ffc28e494b882601ec1364949900a14624a3c10101ad2516017877b0ee251024a1d56b09ea55924a0c0bf24dd24fe8ea84f92ad519f633e89f4927b0a2c4ed493b84da0cfc139493996de11245b54937aa66271249ad13b02823bc2499cd8f1431164612a89350b2224ca241d2090ffa480c0068482926b02c40189447125d24ce058806f1b4624ba498c62f09cd24be0189486925b0ff4015492b8d2e4bda491c2630bee0b0a489c913124d05362fb814c9243542463f491f80f201d4357491d9ff207f48264651851e2b82128c651057d09362238a98849709441268f1d0496428a126c24d04c63b5a302c6050805246e89991050dba44da48ac26104bf097c79649138a0213e4611491195820a7c5a9490992120b541638f5a92133dac16790ba92033ad47fd81411e7123f61fd851a91f70b3c16a90be84a33aec81282511fa123e605c923501ae1c1a47bc133025e00aa479c99b232523c60d0805f0eee064404c86f302b523a622885ac90131cec9a28313101123961c18105032119f614e82a3051e0a6457b8c3b174e2d5c4728d1b124e329439d8c370a02114c9fb882b101623a44788351194a30dc2808385125653145ff864f0c9a116c9b38687182a093c9a281a1185209cc08381c911e60a140f2867c91e706840528725285123c638792da91d31b0c185831317fe4e4496d48e585460a3c61d8153174d238690d834891bf028c04c846c91b70c9446cc74b1665184e0d1861291ab0e140d0883f00ca1f12467c1a7013a0642466d4e3173d232e2459274918b4efc98b92c6918708c4099934d241914563a385410b15144e27085130a2a23062268005294122f63a385570b1522760d4886b820e0472430c4d9050d016602c80550321214e06a866d28cd211618691d0906b01dc0c847e395fe2bb402dc313124d)) (q (ReplayFast.packedGroup 6 0x487ca1d4c19a9e230625d0d2ef278619ac5d0827e999f09fc0934cab89b248321f0c3e106f50d1e93e8723068d15562aa8e0a916f0b347a141f1941a07c445b8055088131768f1924509a12d0e229845113652c3e2af93a2911b028c446421196860c9a0aac18f042213fc2788caa82a305540a88190951f289c1b5899094172a8422a899091eb04fc797442f85761e9415e8b4d085e23d2450c36506a63172334ca0b161d0d2666a921f064d0d1e08384e906631c3c45040fba94e0cc41a483470cd203ea450c7170e3e228212fc25f12f50d7655b835d151d331e38b871f0e4622820c7c211031d330e8048f3b02823ada2a1c9950a85329e54f807f1441328e29b8a4c993321dc3f140fd8e8203f2637c7390d551b5649383132b8515de2bb8c6f0da932564b58876906b01cc41a46d58aee1b52394c0c90e51324e34b86ba98c31a546304c8da9e226c2645c0331aed27e60c389f881db05e4076815a990f14bc65b44af8a6a12ba642c6730cf616e2637c22d0b712ba66a3826c94eb0a3c574489b94ea226a634c5ed1721318e9e18c6295f32d3415f4ac595862b0422b8ac495df2be41868aee962f133c83541f7820e39949e081f696172c2c58b84f1161d2c2e27a84fb1615318e2cc83c31c0e17741834c5f8c6e317a630c6970791317e05482868dab1b542dc498187fa260262bc8fb1edd313e2978a3283e71a5ca4f410f940a07c450681f3021e4f02626c2bf248a385a451c0bd017e43ba390cf8d202a0b3c86b4173a1ea3eb4167903881233ea404884b502e502467d4809111451b6635c87210db10bbe1779184989743ac167902e985730ac1e4498f8aba105a48ac915131d311e1b1824c922b0f648ef425f87ba40ba07ac25f01ea245231fd17f0c7e45f2609d03d1f620b3c87c498d9826263261cd0c7059e3dea31fc63f22dd23863728287045225ac47040f584ca03d2222c5a9254a1112618c20123011b6636c89629827008c609819087f70fec57f4b7d96fa402a4b8c971082130ae93687c2851b02cc1464c29a6aa2d040438ce682d31c7c0b448d18b3e4b7a146c08911a20a344824b4d819a2d32611c5090caa515a4bcc7171c6509764bc825c982f167c2d58e1c97ef07f48344bc797ee3f2a3f2cbc70fc930567b98ffd059e430a154c2a904d9304e18481331609302e141945298135374160834504dd2676aa6866301a203344ce82bc97ef0a7c5fb4bff84da09cc1b8946297fb198c34246018c0218cc2184bf9810e4c1c5a046058c0a37f437141a383462cc25fbc28b17452fce0288a690dc6257a5f8c6750959181e303860312c52f965b48b04978f2f1c88c83cf22452f1e1eb83dd221d00e601c8bc692fb0e0c4be4bcfa2e23c8c09f8fa295b32b649ed4b959e5204fc7d64a6b972a0a7c5354b8d84522e32485c6dd028a4922443c90b110d27ce01989f2978f00c401a8e9e9537014ca504949897e105a248c4911291093654d824d156506160c28ab90bde293a5e2cd1324712ece5288b27165e04345814ba78f1a10fa5cdc6e505092e56535828b14d90a0ea188051285e02741414b8d83de16e25bfc96b0f712df65be82d705963d825bed0cd059e3e0a551d0fb005e3b0a352c5790d4912ee29b84ba94b304149f6429586ba0a52458c36d1161188e399862287372dec1cd439f82f20e7a3f9c2ed0fe51c960d0872486ab0d5452c48fd86c22a8a1aac36106a9020639d8080905b508c41648cf81662fda2d8c5a10b611be60598d868d672dec37c466b96f61aca19ec66b0679232e0cc92428da71b4c4654135826a23f2461c0a111851b3e1c288ce8b6b02cc2da45938d9e164a5bdd4fd051115c60eb857090270db479a475f870a1d7a296c52d10250b0e13182c296f30d746ed47a383761e8a043c0b3010d2b26564829d13810ae6104820f207d04be09782b896e3068495a877896c32d847b384ab222926069aa828913012dbe03980770d5d2d8625484b71ed92abe6ce89ab051e2b7a45fc013117d0c163318aae86072d841b2836b14f50426182830302112da6136833904e52d8655b8363186d148639785208f730c0c3dc4b5f86e221fc84d4b5b84ce37e25aac22b069d2d3e117826c85730bb415c834c969b03440c84b4580662cf6a438a7f2465063e0c78c9896770bb4383476d804604cc3b64b33966636241b18c04966736245474afb832e55eca83868b15f52c8e6ea8b159efe401c16790c88d5b1cbc35648e7865e239a15cc22d05720d2a317c62f09d126063638980961b01dc11f4aff89a2034c5e4421189f614041084af78d2e38a2418d4a30ae71d141c9940f106215cc41c40b7816e02d40c848a191421132576c74910612b962808bf300952aae5558b5683eb328c0d38059119e07d2566c55d0e8a1bda557c66101ad281e059874917ed0cf619e82bc923b281c48e461386fe184c1bc4a5394a613ec27f8b8c932b0c544ca4aab86d6295a552c73b0e6a2e52551c36506c62992518ca311fda3eec103900a946328c410681ff20b1128606984a095130f7c1e99162950304bc3c2447b88f60dfa53ac31b06222d7a2b8c7590ae1062e5a8818b1699294e5bc850116e9292e7038a4a886f1f0c21b4a4b941a4ffc1e14a49a6324332518d0490402442a50ec2ed02be058401d87c494172c5452449f982fe) (q (ReplayFast.packedGroup 6 0x53c45938a4d164a17a457d42cb8d9e2d0215cc063034e23e446b80b685070dfc5b4837a847b019ca1792a505061b3c2d4823c84ab09546af903e84ab082c1028fc6826b019c03181a7091e39943838785107e04cc03b8ba11731027e26784c9013e0ee4267809f0992130c12a82b900c6069c08e82ed020604d40d58105020e04040339355286e55343f18303182a0b2c59182af13190cbe81f81ff20f50ae612a85c9099e027c0d581a7023a04140838101031205fc033806300be4d54a1b954d0fc60ae437886eb12be10dc1818c15127234cc31c8c56860735bc489914285730404082954d0cfe197c0c24255899e027c03381ab034e0474082810102fe132433b94372502553412a834b049e09cc0598ac505722d5c18a959e85730ae48844255a502018c0c2c17f06fe0dec1a781b90456040a04fc09f030a0c2c26484cf034e017c03180670356227c44b88e7065e16dc47794b311c5027e0c284c90986133c0d383e3064a19c41918cd51d9e045442a833d05da159c04f417387ae456a04fd273013e02d413980b311fa05cc52e8ab482e737cc7c08af915d9027e9aa809f02e62c8c12a8c391fc622dc80242559a0a0f7c1818b7c82e74d54a1a8af9013a229c1d98a6a813f11cc04f817307be3eca04fc30b26aa50d4aa68af901a2027404f825507cd11ce8b88fa305ae40b21f3cc47151211ca19ec85500c6017c08a83e3064a49cc2648ecf0986335419186b9030a133c25281a706fe0dec312833d15ae0f9a239d2510f5d0f9e03181a711f205cc7d981b707cd0cf61bd940d07024d5423988f901720cf419c809d12be12bc453cd050f5d12be9aa80ad1dba24643d78a6b095e13d454e4473865e11cc4774855822a0f8c1929273030a069c42a9273114d159e26484c3281a4ef42b348d782662a02453d35504e602cc4884855a6aa0dfc1bd8625017202745e34625870224ec05b45b7865e235a2b3c4c3099e51640d388550ace1e121f1c06707c5062e0c58b8316290f8e0c285c90cfe1ad426484c3099e06ac93993550b9219fc32f85b71a820c2c1d0805f00c614741f189130c7210747d9898d0bda274a20ecab1196613e46568cd719410f8e4518ab107c6229c85585ef27c90f8e1f186a4830b132426184cf034e19dc2a9818500ce10741938349020a2bc41c1862511e12bc69aa806d051a23c20c2c0670309263631c85ed1551228e0b98d6f2395061693993550cee228c0c281a70aa619cc26184cf0b920c9c1a4810500be018c55c8625131a0c9c3128063034e32ec9aa826d11f21ebc5c680b509312ae6193935515722bc40dd898d85ee0be44c6809d0f5d2bc69aa90ab1fb62c942f78cc0957330cc14f8af0955332a427c8cc09147132426186cb0c3614642029234830b069c2a986770992130c26784a5075206121f3c3df07cd0abe2808aa8830b17240d39355022a520402f8067064e0d241708ab9030a35bc4898faf238e40ec87b88a319fa49941574185830a05cc7d989d30c8232fa55cc32703760bdc17c898d013a02d42098bff185126361c1898c87c711442f483e30d6106160c28ab90a023f6a55ccaa91fb5061655c8501215617bc0c28529163d32ee0598b82957332ec55c4aa9a96214a45544cbfa0823ed416790fc986332fc6184d538e66160a694c22f04dd328e011848f0c5d0a6e732829a967f02cc59f436983c64e821b3c36706d1192e9a18d290c952d46059947e8317062ca788b5098e7354c4934b298ad215b42b78c7291e723cc6518b2887cf3e8c8e1902d20de0f9c8744d5f83fa41ea1fcc8390d260fe2165d1091ff60b2c8604d5d81ae05d408e4d5589523d124ebc28b13ad354e4f784f713d532fe14e8fb89863268c14589cc96df2dbc3734bcf84f2177a5cdd05718624022576d009059e432a10fc205043d1d9e663876689332dec5cd413182621262572c4cd1bc1180e2d78aec8b632dec2d8427d8c0609f24a7c1bb129d249614493551249255e144935512ad24161449355120923ae144935511d5202627c880884af1c3c12b4abd862e2b9255acb8f170a14bc52f4ab1979e2ad455e852715612d965b28b92889f39c48d789c5089e2daa643cd51028a050c74d415f8f8a057a5abcb5714ae14d45a84bcf990e14d42948cbe87670ecc5e74d519eca44240a08ee89a930a8c4c34d31938a0a8c5c54d2d857e0af4068929484fb09f48d54d2b83c61662663c70f198d03ee11280fa9a4727e41804d1f80821b4268bcb4d0575344e094807c88771e8421d863307910ed602883b483e347b46d581f0888f288c2238a0e99cf339c01780351d7d339e7a180311d490ece67383b2948309c45208b2c98073614601427b83ca09ea686c1e50ea1342634d927c9263032c498433382920ccc8a94d0588a21a9267dccfb13e2114c6194cfb88aa11444f74cf7844e33121a1c37b07020d0a67ac01f28264e8404642559b3209525e5cba128750d0e0c883430899292e5e58a4a99e3507caba4ba1a5de2e82335c66b265e33125d0cba12786167c8104ceb82f2162a673c143028a3a9261ccc3905ae0b2c7ad4ce5828205147c148f391e619a2662c4d904fd09ee13d875086bb0d741ad95ac990f321c6624ce18332160a055c87d0da202ac07b4cdfa9a2362a0d2c1a50ab2057c9498b0c99b70a8c6194cd3a6fa) (ReplayFast.packedGroup 6 0x4d5415687490c9a18ac4d492db1342193c221823d05190ab69aa82890ae50a369aa8985136e503c3a494bf06161aea11ec7d10ff20ebc50d422f8036004c034c05f00d1078629e848b10b6162c38b90a6834f113417c87a4834700c48ec418f8ac605820bec015003a01a20a8c3bd0ecd02e6a788b8a816f2834525409d813a2e245ca409d9efe3c0c0a0917a8133114453040798bb213b203bc647239d019e5ad837e80c717540f0405f80f201dc02f806300ce4b8c08c806d28861884340855b0dd9018e02f806700da01e49aa9449046e018c25b83dd1a79018e1c2888680bf018c02f807700f2069c05b8099022603a40a88a1d11e2053c2d785a71b3205f41d580ae8133026405b81a70172019c0c7409980ee02dc0d380b9013a026402f80630fe6019c03c8375286e140c11740b780be01dc03c81a7016a02dc357872b029e287205bc0b700ee01e41d5840b0b4e37b447840b780be069c03b80630fe602d4033807926aa02dc1468777112e239437a8c49254a30a205bc05f034e01dc03187f3016a02dc033807926aa068c1ba811d0202041c08282bb057250dc62494851b1a221c5e387e504ba0b541638f5d1eaa12a47af41f5803e1f9205bc077016e04640338079034e4d5405c8099013a07d41d58d470b422d04117c1a3265107d615680b7822a019c03b9355016e0ec43bb41cd89fe249a0a8c157167605420c6cb61154d01de03c944900ed062627f81d080ef01dc156409f8b8a0cec50c4077a6aa01dc1c2809f00ce2d0204fc077031201e40d38067013e0474a21806d0e2a4b8c31086ed0b16393c139409f80c601e494c8dbd00ee0624393818d0e2a1c8c1c281a704e60d0c37a83fe80ef02d4031807700f2069c04f81070399027e6a680b500ce069c117809f020e20fc732823c813f02d4031807700f2069c04f8105039b1b4408e409f816a018c03c81a70da201dc05a822f039a110c0d3811d020205fc033806300f24d544ce809f29924a045a0882d03ea305c333409fa6aa05fc34082cb013d08be05a806726aa08bc08393af1b961a6c1d8837c8573019c031805f034e2dec15c422f80ee02d423c844304e6069c03c80630da20474082899d0202019c02f82cb29924a043a88185285e19d433783b72a8209b42dc822f01890b2e1a8935505ee1a046f090310de24be469982ca86931f8c3f242b9818a089c60542599c521a1203bc0792892019c03b8115016e04640d3825905da235c05982b9175e08f215cc0b500f24d5419382b90692294ca9c84611732256c732434986aa45f211ed355051a08f212cc25906cd063e9aa888e82cf1f0c1e4407788ce550405a81a7022a064423c827304da01dc3c280d300ce2d343c4844311ae0dec1a886f50dd6059c30389691619059e1a481150232018c02f830b00f2069c9aa847b02ce063c8558c1888f74d543fd8091257e228c32088b5157111e6033943687ff2ffc20a43fb862a2fd21f3ccbf0c823eca1f0c5e90d610e0e7a790750962418a0b3c88b02cd0df603c81a70f1212821b3d35517f1095e12b844c85ef167c5df407980f212bc031805f00f203c417b954111310cf60418303a92a037a17bc079067a01e408a80b500be069c07880630fe6019c9aa861301e215842b342ad80ce026a0d5c8fd05ed04d6186831718a1016e02d8bfa8137007c057407980f2061c09a81ab05da026c04c86e7034e047203cc067286e01e20a4cd8d0fc901e603c81ab04e5027e94e82ac80f306ac176809f026a069c082811d11ca017c0318383018a01e458b409f80ce492c033809f020e21a4614409f8356017c176809f0292019c1c28b6f181505260338a16813f06ac0d3806700c60bb409a809f023a0404081954d01664d545a0824511860ab456286770bd6052473942f786ce2aaa156c7e3055a0d54acf42ad9ade0d5488541ab85ee04d40d5805f034e061c04c811d2a821b9a0d5c2f700ce04d404f81a703560e1439187150e4e062408e834305d219ec92e8bfe8357069c05c82f72a82018c02f81ab026a027c357883f018a0ab41f0840707f50ab62ae83fb05d1092e48484788487092c12183cf05590bde0d5809f06060e0c08280b705ed0c0e181806300be06ac09a81a70172494c04c811d0dce253c0dc847a8607019c03181ab013e069c9aa8ced016e2d045bd875f020625cc03d82e906f90bde4c7837e859718e418142b9857230d20d5c1ab00ce48d498285a1036a235c031805f013e11744cb82e906f50ae6a6d8c68835748d422e8067030606040bf809f26aa0ec446b878906ee0dec4b6826c826b36f409a418b87ae434209ac13504e6027c09a811502325504136818b0d9e06ac1bd838116d20ae405b894883570dc437a8d56831704d404f826d2a8204640d38181030624ec03b837b0f0a034c84d41358356019c08a935505960f9c17685b702320c8c033806300be0c2c0c088d707fe48d409a8443097e0d240598c2905ee0d540c541358706027c0d384d1026a2bfa2dbc3e700ce04549aa82cb05da019c11ec8d7047a30a21f3c09f06fe04544c780b507cd0a1e9be828718be55122b3c3b1112d12be2af888888e7040c373811c886f451c7b981411ded0c0e3f18302865f0cbc4fd43e780ce069c9aa83770702064414688d687c752ac432869f24f90cf691a8fcc8607)))) (q (q (ReplayFast.packedGroup 6 0x17c2072c0e5046e0f7403640e5846e03940c18da119fe0e141c094631c9202cc39387151d1e19342e181710db6076c8fd841900be25bc208417181ca0e046fb824f046e03940c18da11d1e170c39387150c9a0e141c094631c9233fc03780b302764dc40b8876b094a4824281947d034a1064208823980be11b20c1ce8f043603940c1826f26ea039410d8183016609bc11b875907020e141c18277166a08e4a1a8ce30656337211cc381070a1d6413b8b350b8600cc0c982391a960d6425042398eb20e041c2827704722cd490383570f2216d46a5418384361d6413b80b301ca0e040bd8183070a09bc0ac8b3501320d5c6fb41e980c2019401541938b8e00cc8ec87950ec21e4490381e90325039611b80b319fe03947278e8504fa359c1c188dd096601b213ece4f1d0a00cc059875926ea3a3c13e82670b86368411c87a9240e1dc43ee8841065a0e9429b86188bb3017c2ec40e58eb208dc45b8d670b6a1e643bd8d3d19fe02cc1c094351b8602f416780e506f61bd48f08e8481cb08dc019813b1116039245bc23719fe00cc059875907024eac1338e8f1b42170c11c87a9240e1dc44208d71289a365a45ac05f279d229e0a1809883d348ac14981e88c5f331c31748a389864cca0a1c1431f0a3abc0a28fb4913f017c4d1455d8aba30f244cd41901bd050e44c8143027e3cc244ccf090282460a44bc89702860504783489791ea4602447c417082a116c681488b846e12dc0364887866a0cca16ec2df05ba0c2c9c448698886017c4938b3919f5165601f859490b7007400a806890ab385c90f82be813f171404f484b8b8648ca143c0a9050d203e00a8ca2892316ac24847f59852308a257c101095d0ae61d082b88f9304cc5aa405580aa2f3a3d7cb7b11c115de176857684a30e0412840d181a23022248c5a309211e4ea188bf284cb0994485478998c639923c2c1a9271d057e17681a102bd192e07887788c674d5414487450ce61fda2d7c0b308c113a66438d511dea04fc7b844e789d2139c2ee83c68aa702cc5644477843201a221cd5090755028e3198477087a028c32781268147193c31987a1014610e41de8477087a0eb42f085dd0b5e05e42d5859f0d0624fc2d5859f0cfe154c9b4864a8eef41dc4ee45af82f216bc2d58325043238a436f933e8c9755acab291d513fe1764325476da5025324305475f84c623723abc42510c912f602f89b8829b372c25e9416813f01bc50c814d0bee098c0d1852f013d1d46420884b24121e6c90094c08e1709d46694707807e01a236ac4071b551b3e10c8571122d1b2677781411ed51a963528a448d3714d4627466999461c5c38f860b198d1886ad48c968ab718c42ad451f8daa4f3a254c05f2aca55ac27b91d488f30e4c1c2838980be049a1c1c1190c410df602f893e86e70e4c093434f8eb2075c10c427da8f63a3a11dcc3126aa3f2a0ffc38102ea06040958d1e83d707ac64a417180661d5a09cc37d1c5501660ff820d0705009602c86c9004901ce1be82d5058e3d542548f5c804b068402c8baf00e64a0408e81870272013ca64812b0702017c012837327564e7c2818c4902e2147c48b871282e3004c0328171047504e6095869a80e719a43678059022a04e409583810d6e1ae41c48073069e2e5c23c407380e609f2334c059022a19a409c46cf8cc60c940d08059175e017c0be82be88f30c9402c84790d930684598405982320162357d23300de35ea02cc0f101d204ac1c081a100b21abc48f86c925a21a6415a870b04b11b261c0812b034203a435786c9250249ec3b646c983420e0409580e90d5e016403989608d5f017c14485f480b304ac0ab80592502478c1a5405981de03a409583810342017c1448a7311ca016426c888d0bbe4a049ee469f848a4f6a34dc99d069d19a61b794288ccf0a7c51c462590ca02ba198c33109c9184e0bc8187023917ae0598b3f0a0229522ecd1d5201a362a2dbc9f902d20c1a2d3c05f0669165602880688ae7286416187930b2a51d22b3c7450a110926360835f0491058e61e868302c61984317455b8d924d42276d43f031d12be07493ee87f70fec577418f86ea063a255c37529124b8c0c74287850e36aa0d1c0311ae6068a13ed3a904fa1132250cd7114fe365a23dc03b023911e602f8508865f27ec4fe832e88c3058404e809886fb0df425b8d5486fb404c2558f3c86cf4914a0693bc836f075c3ac81b717e10d0e1f18dca8133026452d837d14be0d0c530874d010e4e120b6c85f101e1f240b6409980be261c1b38a0714c6229404c43678546298204cca5f013214041b343ff8dea3b3a1d8c1a911790df62bc809909f60d9e02f8987033a0d9c5328d5310661f4c1a18a6114ca281c531804b14ad0d9e1a18a610e8a233a1a1c05f1a91026604c8a5e84af1a0437582568677116459c40998132114c9aa898685970b2c39e90b085972c9439b8b26857300e44f9428d89f62de211ec26d04e608ac1bd409791e619a2014d355005226b4a07801f275d00a6327846526aa025c4da89b10e7208f44db87450c9a4b6c3158029134108f69aa89b1012e26d436289a2812f4d543a4864d25b6268415689b7012e26c439993550c5600a64d4819f0051025e11e93550e924b6c4d0864d0c5626a404b861d0c9e110ca0489ab09e21fd445c89a4847b) (ReplayFast.packedGroup 6 0x15a41008801104214e40a08d1d098e38347088dd107ae36b46ff8c5d125e2ea424b811910ed08062a483e90ade1e5c3f5947d1c0a173c6a78a19040235fc7088ba907ae37fa2e7c3e9108e16f43f48e150b9602cc320922b0c2e364c36e8de704ce3a22283c0b30a75081e3f48e1507d238441eb8dff040e387c6de8d4f0a922a6c3ff842517521d5c91e8d7f0b56080450c87991046141c6f386830d0a1bac47342079c220f5c6ff854907d215bc6e786a9123e206c40e92090eaa387c2de947d1c0a2ea43ab8d7f0b9e081c6d3491f9c220f5c6ff87e91c2a15241f48e1f0a0e379c4978757123e1bac37887c2925f1fa420a491f8a9231243ab47e99c3e0fa42b7891f1c0a51f42fb920910821fa248fc4070a911ffe1318e048fd31be470c42638ade51f490488410fde1e6c3b985c504c6286449782a1246514ee95692171af9141e2b58569028a1b7429d43e987d2333449c943f19d1070632d80c303810fa61f4893919d10fa648f84a5098633cca4b87ff0fd2141c67783e91a0d141e2028506923f33e4a24891f19d124e667c891f87ba340248cce6107d1244e2b785691652122c6354621a5de1882488c06f0ade15aca30856b0ad2527245dd2ad245a4d82450d47d23f2212a289d27d275e06a43a58ecf0a262ce238dc8a118020d6460f44d985aa1362002c00507861c6c095926c89b300d44aa434d80be0a2426c8227117509a6034826905123444aaa834d1a4523ee7c383d71f2101ce0c6813900e60b1c47d8f5e921b017c14480ef0226170a485c05f0512019403085c29177040c0c84005800a0f121cec05f073905ee0bd805f11760c9455748bb82f624345e987399176527a23dc107034211ec2e1417b80be27540bd8bc308922f544858bd10e720674280858310661f4c0c1829d15be346c4948bd700962e72485c05f266a46e20bdc18308b605ec5e8805f13aa2f54229890b19622e72485c62b29ae242a0bdc90d17a6117c20c817a921b017c15189d492172e741b28bd69213171498891d88e8f1d1c97648f9832e0262036c06d12a523d6036891e906b01b441a425780da095a198c06d0661069e03681a682cf01b40b348f380da345a478c06d16dd02ae03680aa885f01b421748ef80da30aa36cc06d0db1181e0368606818b01b406248e780da258a471c06d12b1144e0368512918301b4460400580da00123e1c06d0f851eee03687ba8f4b01b43d248e180da2582395c06d0e551c6e036871a8e2701b438946d180da1b4241fc06d107d034e03680d28beb01b42fa457580da15d2256c06d09591136036844c832301b40c848d78e9a119485448c3a78a122c486471d8a6a066496b92570e3922e616382d51ec23d541e88f56916f0b1c16a8f6091170b1c16a8f548263008c61e86830262100a40ccb431362115459247dd9a5a4b023d4c01312c91da602f8b668e4f0c8c34c949f0e4d1d6601d82e48e530dfc01283788e4f017c28492e916cd1c8e1f98daa8e2b0c8c46c466b853a0a7c4e59355172518660098023094116d600985b48b8f01b441a80c48b8701b40d089508b6b008c67b450f80da0194062450383521b7a250cd0d105911e6082800e812b14d404a4109802a0acc084425588124f22107c03f0b4d080e036803d00be0a240d081fd02261bcc41a826e83fb017c1448b708367017c618404783f6007c10782031b7a11e4a008047079e3642023c06d040636f401f85c923ee132412a84a503f601a402680470236017c389935d02fa007c1078479280204643fa83d31dba101449d8d45176a2c1403784a103fa00c482381b320e912860378f4b1fd240d401781b288f32fdc811420383f634cc9398479040607ec0fa447983f6083c00f905120c641a41e78a00841f0814105820f03f6007c23c8205041607ec7e2906707a249cc830447987ae0f747df904b1a1e4172223c1a10fe50fbe170954c874b06e4015822b23e90e4e331867f0d8e50821a6c06d0e1e1c5c38f834d0e510e0e6de93750726099c1c1914e8727444c84a8f0d232e34ec8ca81dd20bd0e1602f8d8a87074b8c10b838722250e067c183811ef63e1432085bd01660da47bb840508163de474e85f7246601bc420920907de4d746d4438187be3dfa1b9d2070f3a087a1b4cf8307ba3dfa1a7c769138d0cb674e8eb705aa3ba2195c2d1058a0b4c79b427d844a19aa0d2d335034908de02f8aae834b110c02b950900be282c11b8443263654240d28455193d069611b8195034a110c59c950900be09f41968c9d0e5e0dac1c6839d2a2e0da4195432d88aa08da13ec23704fa115411b84432a1232442c6832b889231b213ec7cd109a118a11bc05f0886542413e8a1f2636289c02b8991034a111c5e083e50a1e20643e9805f144e2644547823684fb110ca84805f0b1a111a11bc05f032e110c59c9267073a25d41b4844683b714bc35f87cd109a4a3a0d2c4432a12060e02f91b882f73ef4a8492111785039602f8c7e80db017c1c2837301ca060c02f8385064a01b41c991fc81cb060c02f80e50e2a05ec391838508f20c94036839323aa24fc280927d28be55920c1c05f070a0dcc1a780e503060e4c0ed8d4700be0e1438a8723166e1aecab281a523a9076e192805f070a47540728d4700be0e1438a8b372aca0696280806c830749cc0724171a6ae)) (q (ReplayFast.packedGroup 6 0x15bc05b8c79084a08042038e31079e39d200bc56b0ad2051c05b8aad07d204fc0a08c8f04020e8438286ff019e0ba400b8cb925c2213a00bc56b0ad2051c05b8aad0ade31e426d83e9040200cc00b87090dfe117422d8a33196a01fc150864905262e1446e891917c235646f5826725dd033e10083e90b7e0f7445d8e42816f136c1f487050ade05bc37f8569016e148c20385450a96033c9a481c1040e31ac64d814518b2117422d813f14421b8443387bf066e086c3104207816e136c203812507d2081c6938d43255a17dc90488410df234fa103c0cf040212c425b8e688383033c05b854b0a8a136c203814707d20804019856f0ad22a6454f8ab7040e116c5598611072214ec2588e3c819f02dc2a5854509b6101c0a382010ade15a40678a99153e2adc22d835d1565033e33080b70a96151426d84070a46051c1f482010066005c38487050dfe15a406789131936117422d8a21194e325c15088dd028a04fc370886f10a2070448c88bb0b7e19220e0cdeb1b8a35620a2c12507d208040198d271232350a067c0b70cc2152c2a284db080e04941f480cf1a4e350c131933f1a15033e10084b7016e19842a5854509b6101c99f80b3019e15241f440cf87d208042b78d591ada22843208d68816f142c9aa863b028e049426d820107d215bc2b5856d0ad2116c54c8a1500fe141c05b80cf102e322c3eb85970ffa120469781411cd9033e05b856f0ad2051c28584db08b62a641f49355142a01fc28381450c760494100870502de05ac37f80cf190654b429b84b11cd9033ea06856f0ad21b6c30b8c0f1a4a210406d8d150ffa070469740b784020e84285856f09b6116c2b4814715320fa49aa8a1500fe2dac0a28b29024a244c067850d19061d141b88c0f10fe315406d8d1525b634fc15384dd187e348435181112a9602da286c56f0ad2051c54c870502de05ac37f85148a17017c2854145824a0fa409f81451a71141e092850707d1142e26d821d07e611b2283cd4302823a2a10ec201074210520a3c14709b6116c09d82010ad615a410e84070a9a158c2af8cb51972323c1aec391096e0fa410080331d020d747214391824a0fa410080331a4e350c1aec6110a75087626d814708ba116c0928201074215ac2b48ded082a10a41f98cb514660a844858b1c840f04941008d43096e3a020a3c1470ad615a42b78c79024a136c203874e828f15ac2b4856f18f208041d0854d08290496286850b043a136c2b4835d0cc24a7c0658513267e145c22e845b05120e44092837f17ca0dfc1bd897f044a5592092c50b06ba1984286929f0a2e136c22e8289072204943ac8a90824b142c1ae820704020e8420a851709b61984286929f043a117414483910a2615a40a3812507d2080401985071bd50e46065812d0721145e289821d040e08041d0856f0ad2320c20a85690a1a08742b78c6b0a161c140b7816b0dfe153454c85159026303a289c50b040e08041d0854b08290e4647180ef11190d7610382010742105428582072692143410e84db07d20804019856f0ad2152c2a68147153e232454c8ab708b62acc28382010746142c1039349296e0e4471e8e511b6e070432d860d10061e2c2f28e4a828f142c2a585230a1a087410380d909b60fa4382856f02de05ac37f856906ba051c3bf87830f7e21c43708c8318ca117419b8a3d043601fc5c7854b04da09bc99f85931d190d76285854d0a9608742b4835d180a0874285854d0ad2152c1ae835f186d14361038b168a17081c58b821d0ad615a4647821d0ad215ac2b68ca12476335465b820707d2487c8f184ff1c8639a46df92ad23fe070210ec56f0ad615b40d4850d0a1648ec6388cd524fa1c3c10e450b840e144c0d4850b0cc24a7c20685150d01142e10385130a1a036429f934900ae522c28c850b0e2e49f2289c4cd098e41143c2450d88b2136a206c6970a25081e26d840d08b2081a285c7050ade05bc0b586ff0ada319c54a8c770a16314a103c40d040e14342b7856b0ada14e428b805f282e284463888d7054631d229cc05710f9145e76782f7078d103626d840d00be11b429c856b0ad215bc63c820718d61614382816f02d61bfc607867919061a0462488131256459454c851711c519e63a286cb0f861d5a29cc585081a15a4103856f18d615bc2b482eb190213fc71684dd1cf5103620683f32475103626d84251b961612103c4db098e14e433c8207084a372a103c4db098e14e433c8239081a2cda0f0c1e10e1e081a33cc58509b6173e2b7856d08b2119c63a82a3142116162b5856d0ad22ca41f98ca08a73136c2c285390b9e0fcc59445cf88ca136a2c2c4db08ca15a42b784db08b6131c286856b18f2503462a86d3243e30fc9aa82890b0a331c5cb88c28b0b15bc2b486790cf6303c6408165190514e62b7856b0ada15a4650845f18e1143620384da8a170d7ca9644db840214341ee84da89bb0f44100c3e9040250fc29c8585289215ac2b484a50992130c285881f09b914e6a1f840b080a14e4a24935d094a1ffc3f585cf1a851ffe2b585691c8e349c40f8e3c8fd74ab42fb87e9a4121e5e42086f88b9f3a2c4888e508a93390c1318e808a7350fc7438d3f1c963a444888263094a351c6b44497816635f2100ce190402387a103c70d1185080610384a50fd238542a483e90ad6) (q (ReplayFast.packedGroup 6 0x130226cc09508cb11940a344ab816619aa253c29d1391012e41987d3009639fa250c64f0a11127e35b82a10cde19d437244938a024fda240c6e90dde113223bc67b0c6500860ba802088d322a449e89b088cf127c2cc924488c3010499f812501ed106e02f881888071b5423643fd8a4e2c821e5c05f0512041c93e811d00a622fc40a43c18c6e504a1d1c19b1c750d9e38b869702cd0d762ee83c1101e00aa1a7c04d08810bfe2d88b7e817309cc05c42bd892619fa155c2ab02f60af428088c6855713fc27d8a3a839b073415542f385e613d42808a2f051e2f7217ec0911a810be608b85c685e70bcc27c8a3a85e728ac1478bd8857f02cc1398161114d0af61478a248567121c3b58d7c850f0bcc34d8a370a5228f212bc4291e4d090e182867e839f0a8cac841a7924e29ec27b8a7882d30a7453a41318a12049c112826a81eb362c1128baa819b008c159823e817303d4230409180be033404880b906e21c9a05cc0b90376198c06686750de21bac04886e30f1a1bd433b81310829024606686750dea1bac33b8663057e00548fb943306e20754378801d248a2d24668816706720d9c8f1812506a2017c97681690122090c04c8b5913822dcc5a58b75061a14a4234416980464d4c47382bd0fc9033637a86f10cc6033415f8367004605a43418c3d0b921054973887b0536095a0b4c0cd0dea069c62e40cd8dea1bc414380cd05420be417f82fd02d219ec2e485cb039e04945738759069e4bb40aa434f893e01ac15ec25d1e56467c84482d5028229dc5338098839f198c37a828702d219ec2e585c90b76033415082ff05f21bc4375824106e252dc16080bb003a059c08e81a902aa01ac12e8f2b233e42240a084d882d305a40d3c05f017105a606682a103761bd433186832a9e0ce40b482b30de21bac0d381bb12fa0194030892c834f1bd433186832a9e0ce415e80cd05420bf417f82f9039e2b9c0d387e4819b0a1c331805f0172033434182bd010d033605c866329ba1bd433d849f0c36033433182c100460d3c20a42bd86e252dc5af41cf8b96073c971927316bd0a1e35182a1243e033443f41a784860512098c6f50de2198c1608d25026103361b880868173198c05c82bd07460a8406682fd0de21bac0d382c1003a005423b85c9037647d4133835d02d10336378866301720af437585c907460a8435082fd0dc61a0c0d3887f243e0a1c16080cd003a0054a5b81250796088408e846d18fe05e41bb87af08ee099c49f83e9a37e44c483690a52382077479043a3850e198c05c82c100461bd469283a287233fe48a091451de6027c89342878cc6172437881bb0fed02e605c86630b9206ec363892881730e4400a85c9017247da123c6c9226502e61f482a10dea0e4406a82b3019a00741b88c2f067217241a881bb0cee0a1c9ad81bb08260ff412381bf040e2e0c05c43fd998e0fd427340b9920e02e2143c015076210142368669050e2d9a1f4c66329ba1bd41c880d50c36008c1d1c5c903761e346fe83a308250e461fe86630b9206ec1f4878d07460e421f4c3910cc60afc19c85c903760fa21fec3910cc60afc19c85c903761b1c1f4c2a1080a05a21c8c6630b921bc40dd88af0dea198c15f841307220dc42e494dd07d20d3c30d872711450fa633182bf06e20ce42e486f10dd606ec37182a112fa30f417e83a910c22d9a1c8c5c90cc61bd437886eb03760e442b882fd0b720a84253878d07460fa21c8c3710de21bac1c887c30d42021c2f143918cc6172437a81bb0b720e441f4c3fd08250e460dd86630dd6172419c83910b720ff4305878d07470ec42364391930216e2098c023080618142d0813086bb06ec1fa896a869f198c0dd887b1bfa17243c6433781e20552188d35505121b1a0b7c27501121b92092c12502dd098e9578262802f005ca1542e9802e20da150c6f10dd611320a7c3f508d904962b182010542053c2b180e90342017c14481250f7623d420a42a181de158c030815e84c72574485421d834213b41ba856302c212ac9e993b904de105407480ef0942518a103c34f08a611545c542019bda06840ad81811215070607785c2828b150c0a28727062a0c34561416f8956017c0b5c5090ace233a0a3c9c5053a2b3a0a2cac10a860c443938b46824b50fc20d9448819f1b4c66340b78166026203fc4e7078900ce38c8bca802f00cc26d8407002e01fc26d856f08b2119c23280b7019e078450782a318d9033e00b84db08ca173a05bc4db002e119423384590ade15ac63d82a3142501fe100807f016e12e473a40b780fe049469a407f824a080425b84b31a7100ce10e80170a7e00cc00b84db0ade15ac22c950e806700cc00b84db0ade15ac22c8559152d00ce00b84db0e0a15bc2b5816f02d61bfc01986f508b231f44098c0c8067049410080331a6a0f7469f403384020fa409f84b71be1005e09284db04020fa42b7856b0ad2051c05b8c79155a005c1d184a508ba28cc03f8033019e30842b286db028a04fc69391fb1a8505162b78dfb23f637aa067c21d006702dc2b585690402005c0a38aad09b60fa42038033028212dc73a4033816e15ac2b4820109b604942b78c79084a34841e88d3e802f15ac2b480b7028e2ab42b78c79024a136c1f48017084a00cc0a08d2109ba34fa00bc017028900ce26d856b0ad2) (ReplayFast.packedGroup 6 0x29bc19e41f583ea02b410c41f583ea074e05680a3063607ec1da891c8147193c05140dfa28602b489083d522620c6c3f240ad815a074c91880a3222d02b677994fb228645142de81d30482080c8428267220e037c05682652282102c2039117168a449a101c5bd00d648ac4208373056241320e9c03d00d6074c327940f293e346c494813f0fca116c02988d1078d04fea1f808281bf00f403581d304ce441c77981b50482018410194f9044a0e9447b8cdf01761b6c94e861701aa0324424814701061dec017813f031a037a051cef3228644c403586470162028c02f89b3260a2f12051c1fb2946017c898803f00d6028c49091f68147106489891430c8e3bcc05880b3138e00fc03591f707aa4484029843914720e44893843d014616444ee8d8d1ff2054468884010ea61b9c13381a2872300fc1fb83f30812192c51a84c522810e3601d80f686bb2ce463f433d9752449a18dc40b080a0e42159c72308d9078629e81e08533041c9b74137826e30ec3a182991926309214ccb53026e30ec0928a7d00be27c40cd82b317f60cf40eb829927ea0c6c3d987b10c6e4bbc3e087cb0bfa086c60394f90242537c1c6429983ce0acc5fd8b53124a0a6497782290626249c09b883918750a661598bfb18220c4c14c433da7420c6e608880905330a6449342b396a624940f185b105650c0e0f185b116f60ace64a81cb23890a6602f89f1064a4ba409b8bfb18760e6461986fd15ee309209bc05f13e2249436d81371866015c3a5829916a60acc1bd822504da072c0e48d1104f90ace192826f04e608a40e586930d7504de159813714f90ace3538869064a0aca09bd2e900be27c4181813726d6301a181c6a710d104de1b585350e6a017c4f892d7104e20a407a87f1109a4bbc608808f0dc21c0c35f8421185a0f9409b42b3824a30ec0128c0706b21b0402b8c330e82017c4f8819d056620a442686e100ae30cc2918531040203c460d42b380ae30cc39985810a4614c44448c1a853709cc025407f885a01fa126c4a90139087e3b8877b028222620eac8351955035e00a80d7095e23dc1bd41c7807a09ca0ddc153193103b60c080ec8347020c01f814705da02cc0d18d4729aa193c3ed841309d20264137807b0c1206ec89b91351236190455d83b115ea4a9c33b8c85156634ec2f1835d13a644c20ddc1bb22160f7c88341bb8c9e06ec059809904de104c0e391e515760d9453e41c7807e0bb403d86090c9e351c25283b115ea4a9c642824d1a76178c1df802b017600bc058833c83773bdc1ef8ef2834702cc0a38ff51d6a3fb4139813f010e02640b085592852102402f87a1126d020e0a3840b28924d7425284050106068c01781c7016606ea0e3d35d007e051c0e39125225244ac05980bf028219040ea86f90c2e22ac36e8dc7220507560179490838f051c017935d007e17dc0e39147016616f432086f9167a210442480ad240e1e743b88d111afa413c274821f03aa099c84341c78bee00bc0a081c7053602fca6982b285371be489e41c790921dc424b41a39dea3bb477c8ef11de63bdc2fb85050df2210490484831cde134c26a841929563baa041c405289212949ae840b028e26fc18d803503761714041820f03f6547c3ca8761038e068c77641c7828e102c9ae85c92892129420289bf063600d40dd85c50106083c0fd951f0f2a1d840e382cf05ae0a6c85c91030122198c6a0885526fa4cc214dc5c5013e12ac91941bb9df244b489f9149017e1192041c40b26ba512425284050636020c77a8eed1de23bcc775850509aa120c42081a394de3bda041c40b26ba51242528405063617144df8147010624d48928a930345020e205935d0b92512425284050636051c4df81c705ae0b3c01785c5017e130426c82b3224e447485c910309aa06ec0488d4105360c0c0418d71015a4204749833902fa0404a198393071e078cab54303805e0c0a26cd1290346082c8a344c1828e0b3c09d84e9028243040488282838f051c01785c5038e1e644a2894112690c6e18d8ff6895719048a344a7805e35f2250c02f08cb0504159431b828e02fc4df8ffb1d6a24047f9802f056505ae2ca8046828f3a6c18d814702d63daa22fc05f0511051e221814683d7017c144859f0b5207aa18dcf671ee60f747b7416b9ee63dd4202840b1ed23dc42fb86f91082482466c935d1ed9051e7b98f6b07be3dba025c05f02d6012a085c46b0e0d012e025808728421422025c0b3028e2b5408584a10a1211940598ad3133e066c025847c828f128428480b308ca129c18d84ab021602cc27e90711cfd042e05981450216128422185090166051c5698ad508be136404c445f81662b5422f84dd1595051e08580b3094e12ac14e81471386117e00f8e64828f02cc260868b0166015c04c88f90bde13e4ab8410b81662a9425084431136136c085845f094e12ac14e89c309ce051c02b809911f217bc27c958489cf067c37d445f8216136c059889b15a62b5456580ff08be026426ec0570983051c3628e7e88bf1284221850901660254a5f81470f9e117c4058bad158d042e059889b0aa6128422185090982026408584d915a9042e25085090166042c23244db81662b0c14e89bc898303c40d0832710d5042e35a84a1088602cc2558095013203c40d08879003e1fd46e5810b0302))))) (q (q (q (ReplayFast.packedGroup 6 0x108c8db85bd246617440b8438fa6aa26d40b488a5164e18e4229864f08b60e3c799830b281e06ec9e193ae871f2c9c664940f165e4d641fe436988a626d20c3c17926aa26d40548b090892012c36d8fbd06d2086c1128bb282f34c7c3768b27024a2cbc9aa89b501522c2422480a5030e05e4589804b11da1c94598837796062de44934369a6aa012c90a8d1104d90d9e02f8a3e86632cac151831b80be26d217dc69711010bd61bc812506ed0b4625f8e02857f0b541688368855f4aec34e94b4826b562cac3892680b704d402d420d934e0a8c58041d58c5a24a415441af8cea0fe20d1c05f1bbd05ce0798b6682bf09b402540038b3e16ac34a8258800306bc10682b9007200040af935d289213240b98003005e3b140d181d5080a3af42fb85050fd2480a0eac20d03aa057a001c20d02be068c0ea820d02be0ae401c944909923d2474a84a526ba05cc00184051e8217dc2438796841b00d401882b900720004756935d28923a9c2648eab041a10147578ea30a0a5174901420d806a00c475681d587be339a0d7d0fb006a2a8a0d3c1ab06fe00220d1cec9005e3d320b9cf45005e3b020afcf4b005e3b1a01cc0391d7200bc79e414d8c5a18aca3b414380be2ee20a0c97926b103ce02f804b01e60c945dc40f380be2eac0a080f300910276059809d137905060258365042a017c07580b32742113c65840f380be2eac059873b01d60c2c092809911f2081c280858310661f4ca8e40eb816634c2073cb7b01e61b9c07581d4816f157457a40ad8e860d9c0db409d85462d72024c0b316c90026a2484c9099e05841c080091a1e0a6c13980b30b5e07ec04c82bf112e330c2e2951f0f2a1d841c08a6f07be02dc2028efd028245aa004c05f009251242648ecf0012012404e873908d90276a24800900921324a61809d00be31fc68c949e813b512400484c307c602b2024d449099e0024a24804909860f8a024c613007e01242e49449098613240a684a501ce01a4027805114620274271863881cf512402485c9098613240a684a503f602740af8083080a039c1da409d870245fc803806b22ee0274314814281cf1aa4024944900be039ca6a84c9098617240af8021080a146c1398173114a2ee20b9cb83250a0abc106415f801210e4056864f01c9053617684e505ea0cc2024c04900124d741f1404980be0124205840507020024a2480b302be05348be917f013a3c0c8b485bd0c8200bc357414d82e611b40a6893e82e72294a0793af05e5057e69d8655050a4edc2364049809202b68b9817322dd012600494490c9e542407240098346102c00491810012068c2058049080a0c6c22e845b0832512417680ad1a764614783916d274251f40598b670fde09bc3b988f10702339425340ad807e01a40fd83b4801300fc0d1840b0092101418d815f0832069c00480ad016609cc04c8141287e0e020a1c2d51a6d02b6a2481a3080a102c22d845900920c6c22e803f0832069c00483a71e12057c17680b30c8209cc5c5809916ce14a46d593a1170e17841f84009807e01240d18405063601a40fd845d08b2116c2058443083234ec68793a1028616f40568ee91dfa3b342fb86410baa1be442088431b161e74904875507da17c4004830f00c5050e01f8d0f1a76057ca2482ed221a55945b3826f1b1623c41c081430592433c0e78cb1061a198c06f91d5071e2a1a056c1a308ba00fc02484050636343c69d93a10832102c0d3815f08b6512417680ad2206414c32081dd211623c41c081411c8102b620c80ac834f460c782916b015b17dc3f4947c8093068c20c944905da1c7c388842b084e18ac17d83b30f1a102c22c8657092219cc1c88d3b1a1e1aec0248b0f076e460c782916122d6415c2de85d30bee51f40d787ec809351248c28f0722da46048b1905928fa175c02487e70fc20eec269943f015a45f4a6a8ce5034d0ede35285e915610ed68c28f0722da460404f900a87670e9ca24439184e6021a17acaf51ccd068e17a8d0f05da173401f94490992104c1fb8d3b07ea2dfc1f981bd287e068ca6a95090c9e37349d083910d4a19dc2ec4391a2f645c41ef918085eb51241d382f4866f017c10342f5807e0dcc1f9840928920bb41c8820f00d2233402780510e2218ac953878d0c0212342c383b50766535419b82f4876b45ec5cd863887671a9420e863e874b17142b9439186e61024a2482ed07220e4e03081d287230e040b080b304e602dc05c809907be225a1b9d4490992104a05bc161076602da1a7d4c9076d0cb6192820e841b45ec1eb916081cf3c1c7748eb7041a1704a1f944926ba0e0419684a501ce3c0219ec3812b3e0b541648fde85df4f9c177431b80a60d3a162c46d07ee1102158c107079613aa132c0a70c25080e065866108c1074e47a86e681bf04145a440ad815a037c88582d50592292480540df859a0b4c16b90c326323ff2056c14707020b441628f4b26323d82051c06b14861d6c1ef911880d701ac05680a301be01440e982030e0e07ec18d420380d602b406f81d31ff2028c88b9143228a02cc5e294fb07a216cc890879517521d84425912683eb07ec02541d3807a356a06fc0df015a086402540df815a01ac74440a3814648c488b40ad80be074c88b9231015a3fe40e99117228a09045e285b30f2a1d840fa914301be) (ReplayFast.packedGroup 6 0x2bcc0a580271622029458c80fb164a13bc02f89b3023e2cb4399836d0afe050458f849508de4d2438183e507e62034583411f8296009c58880a5163203ec59284ef0a66017c4d98195259e02cc1b1882915a21e04093926b023e32f20a5c0271622029458c80fb164a13bc2998b0115e6036c0f640fb81f61c5480040fb9d9e148c0d4802716222bcc07d88bd165903ee1b180db0e6a52fc3e787d10f9a0fac3d68783109a0b7c0a588b10d7a0b0a052c0a5035203ec59681df19aa1a5c23782b1061621d42068b1e83bf05a40ef831715e5077e02f89b3032a03ec5968027162214dc1b585210e0213fc71d40fb876202960138b11164a14cc57982dd014a077c0b440a5964a029459682dd15e633540138b1101b614cc02f80b303da2b44580812706e203ea052c0a515e50b76592802709f62c42052cb25004e2c4408380a502d2335423784fb0283232c40384ba814b009c58880db06da14cc02f89b3032a25dc43195c909fa0c3c41588290d7a176c57e87ad0f021a8c16e82c30295009e0138b25014a05a42808141060e2cb40138b250a6a02940b481df15e5050652780a502d20c1c5968027164a2bcc18b86c529662c640a08b1e814b017c0138819004e2c941838b2d014a293c579836506623ccc293844b163d0cc62af830b045502961838b2d004e2c9402f8095024e029480d8b00814b0c2c02588eb01430cc499680a50c26028437343318c6218d421843078cee049402f8027103205a45928af3149e0bfe1b18cb0804f088402f89b3004e2cb42918057149e14bc1838ecf066205a4ad58af2804f0e241b085512792116458382ff163211642a892ed282e1c3c38893c31742009c4168d030752105217fc4d305fd0d862a881e10b1a2c6458382ff848a0ebc767816909f246ca17dc125149d07b69649257259d006e008801b03da1ee20e7c1cf1c810aee8ee8bbd051e282215bc03b052b01d4172414d8576053447942318c82081e059801281e7474c11382fe818300ec08982f88027012c009831f0ed203045c88013009634ac5c084f90096004c04380f31716017c4e393830d122d4c0608b91062e015c12b83a2818303cc5c5804b11b6004e0258013064a03040798b8b17221cec02b8099032e004c1858b5304ae547411082070fa22ddc2a0878327962e1a103c0f317161d1c060cb530182004c0798b8b00960c945c9830b16ba2e440b2805703522d8c47c809906fe50b43e6858b109a30742318b868183004c2918b93061603cc5c5804b00ae0c9447c885d1722148435f909e80272d7415b80f31716017c5b382070132004c5bb82950182155c0798b8b040e017c5b3809900262ddc14a87470183036404c80f31716021c4828b9310ba14dca5f87d10f0608c40608b870a7e1b5ca06935f08d6205214ac207013203cc5c5805f16ce004c5bb889d170213c4035423181322e4c39a819716c60a545a9401381e62e2c0258087120a140c110801300462e4c65594bf043608c43e593d916c5081e0798057171503ce10380f30e4e2d7415bc30d16a5081e5c894d901e715e4103836116ee0de404c85290a6a2e1c5c9876901e6017c1b48377121e0bec15b86c317210de61b08b770a4604945c98527170e1da42bc80f300be03a41bbc36917020914159930b223e0ebc5b6436988864c2c22743618a6614c41b08098840f017c5a98579040e3ccc12b836506c304945c9408984ea02243c382a0869b01d4449433180be148c767822125da05a43a684f9060e148c976874d00ae017c198852f130a0a8c527433180be26dc1518b2c860f0c1c58f82a3135d0c1e0f08a2c85571a2c1d14299804a04941bc422b80ea0ee20e0c365055503be011893081d304b414c4075838201d41368075038203a407781a104562f341a6422b860e50fc1158d56860f01d455f81c080eb01d497142af8fc601aa115c1c106de09bc0e0812b01d2068402f8289045617d20e0c04b00eb046403a40f1855e0c1a03ac07529925084078805700be0a24030811328921bcc0e088f511be1042155c359180d09a6147817a82af109420a407581e203a407780570342017c144806102261bcc4868725106a01d444682ab18c639940aa806b02ae2d4418b8b3e82af0a243e2811304d2055c574841485570cc4155806a86634f3c09ac28f0269095e1b18361013106be3a181ae816b02d412b42b98d2a1aea01cc2b9007104260118108804f009c407414da6aa0532101c4c7040507ae18f81ea83f3054c0fc431b93a62aa2143c29d13ad06ee5bd88ac837306e44784187a742049a0bcc28708aa1a920b8c8b904b905a619881bb02d202cc569416982d22cbc0b88b0302f229441989355136a4d949b5417182e20cc49aa865282e305a4597817914a20894198836b25e205c40c34169863638840bc8a5102d20da4581835702e10da60b4804b0d9a0dc456641698af21bb40bc8a51162614cc0259355136a066496788290f02249ca948b0302d218b42fe417980960d9c9aa89b5024a23b40b481790abe05c407692f31cf105e69aa89b502d20da40928b2f0af22c4c376817925e60dda1b4c36926aa114459541bba66a2c9a0b8c64f114a2c9c1c79355136a1d049fb88270fe2114ca7881690166116c9aa89b51612023c18584530c76503c0dd93c3275e2c6c1d791b5083e)) (q (ReplayFast.packedGroup 6 0xbf41eb832d1e2d022e78680791d4a1d8c0454331817e3c7c9ae8f0c81170774059808a8657153418ec0750e9d0b362218d188413011c1048d3b04b9077e1448c94830f27d44f7852713d904b619e832b028e0b5c1668fdc8087198c3378066800b50fc02f804f064a001c767800508da010c968840503e2061a002c04f064a017c09381df009e0c94939804325a2001c76783a100be0a2456c831d1bbe012c0ee815f004e089435c849f129a3f6c3ba837b064253bc66a8b0b07ae0b3c7e6812d000a43720efc04f064a49cc14d4185893e0aa2027d43f000e017c0218289023a184c1dc804f007e031494c86772502069c0ef81852871007602f82890046007423940438662010c03a82e5099e0cc61988baf13390cc619883250c250cc602f8181007e1c4a190cc4b1f4907261b78fc081e707240e581e301e50c76221835c84bf097c815430f91be01f2183cf19234e46cc04f901e85f717a42f6816885e709cc5d542d3900a147203cd43f00f1093626582b6844f046410c41dd83f605ac03cc64f120601e404d81dd042e09340578ba1044a089c114809b04e608549d0897108fe0dea0eec079015e2e84122809b22260f0469581dd0432014c0f38279070e453c169824d015e2e840298225048a017c14488d506f50b4e056805a83bb09341339113070e453a03cc1dd049a09cc0ee9011015e017c1268417082209b403c946316d20d048698d8b059e0b1c7c4911311ce2b920eec2f305a6453c10b81dd22250b4e179805f1b160b4c10b911285a70b4c1c18f8885e702bc506804705e50776126859b04ce417c8cb91951e1a077484a42f39206009a16fc05f175509368cb91950c9e08c20dac6b502a21e346f74077849e09f466f40458b9a01148fb8d3b0b9a4c1416f84c30992133c6179481008a06d402f80610042184c7e6864f049a0e6c940867719aa147403b826719be002203bc5cd0c9e5204179817900ee5594ab584f508a61dda179c94307d109362e684cf2902184c69d8021185e3f3417d86730932193c02f82df098613240da8413060e093413786eb05e50936133824d039d0bce0da85cd09864c142648c2f2902133c0108fcd05f6104c18386131a7619cc24c864f00c20b7c13786f105e50c1e1a183f5068d0bce02f85cd290206d40b3811f18fe0bcc1f442fb8b9a350433f865f05b90b7e26494c30b0e16242aa935b0e1a05d498c82dd83be019c1a542d989a21054245860925cd0b0e1bd824f0665077e1bd81de8573157c0ca4297852e3ffa158c2d5058e3d8a134c1170076046402f828911ea10a406242238f6e12b2018c031126503be05f84a080ff0e74103807f02f6017c1478a2280ff01fc16192e9188a0c3460d407f81de327403f88ff01de327413487cf10b21cec03f93e1191103be1118aa118360d8c03f8c8900be288c0778c9708a60b62077c399064a01fc1588c971d9e2ce43a582b91b1a102c3f2407f84462a840778cd508de01fc64f82b110ea325c2068c908563327c1118aa105620252077c2231542327439d82690fa220bc07781a905ba325a077cc9d04d21f440778c9d0e7620bc64b822315420b7616e850119c103e641a826c81df03e41118957020e019407d80ef0196018c2c7927c81f3327413487d1105e1cec02f8a2318360b7c64b889d042a0c7c07c8c45117a327c0b28c5b051e05ec112828085bf017c2498a2284d31cec1118aa12a3a306a111c05f14460b7c0928c9f03361cd402b8223192e148c2c088330fa609a4a168c1a84d309a4083807503420c2c08e426980be288c0cd8125193e1cd402b8c9705be088c291858110661f4c13480272a6e306a134c057192e322427a805f1446066c0928c9f0e6a0b7c11185230b0220ac40582fb188a1bf49a18c6d075a09a4201869e85f701d40d08105063e0472111c057192e01d40d0812505f6088c3a78c9085f7015c16e4223993e017c511819d27fa149c414884d01662ddc9dc871b04450b7e0d282dd8562325a161cbbb19390ac602f8453144507b6150837a83bf093c00440e190ca0cca06ec6db0d01021603a81a100c201943f9407f864a2bda031c87d0da203dc065807e801b017c67d400b801600dc3be80dd001a038425b879b0ee650dc059944f26e23b0a005c79b03f6021401b877d01ba02ec00580e1096212dc0ef8dc90eca07b481d90331fce0ac4aa6885305c2018c7e242b18f3607ec042877d01c212dc01b8dc90eca1ef40ef84b101ba002c05d81ed1fce40cc81c84a500d64914170831d0d4e0e1c6f0900683db07ec2528217042607b415890ef20e60fbc03142b180d6198423390f51b8a0e1c86441ed8b9643dc8e3814b0cc65214341954d06422bda0efc4b901c1065603a8200829b514c9d0828104fe11b43888cea8297172c5fe41418dea26740c2411f84ca2e9a07dc075071902960a687a4804f009c58880a5149e015c59280fb163e017c4d9811f165a1afc0a08169110a0d945794141823e2cb40528a4f004a2c0402f8057164a009c588881909f62de4579411f814a0bea07dc0a5149e04b407d854d069903ee0138b11014a293c02b8b2500be01d40d08125165a0d4402581271c7e2c0457986c10032188c0b488730fa62ebc4228afc814b029458c80fb02d21a2c0138b1109e6017c4d9819515e60d8c18b8e3a81f7) (q (ReplayFast.packedGroup 6 0x34ec02f806318c238a40338c4d00be02d46c580a3061a27fa05ac05f08860236ab58d8b13fe073cab284f51da5018ea6494210b964a04144834f015e16e46f2846c804700f469d805f0046533410b94811b66046c08a817d0b46331438980d1024e0c9ca0783088047000c309803d1a76017c144808d0046018c05a817703520a14ab2876923aa049c13381cb0a0201ac2ec8ae703be16dc0a780ae8047023469d8073281e21dc0118d1b125201541bf408d8006184c010803d1a76017c1448335008a17346a39273185e101413385b700fa09fc3d385d903d2023449482bc816b021c38f806302ee34ec13380b519ea13aa05acd3b0006184c13f871f10ee017c03840638006008401e8d3b00be0a2408e87130206018c04385b50119018e001811d00be00f469d80210c2620fc4728101105a01c2026cd8d015d01063cf82c4800700f469d805f000601040318069288a01341338cce80c750fc03140718bb224fc03540638226046405a80610006045c03a803d1b8e2e84064841700c601c458b40c995ca13347468dc52502031c02140b580c2000c08c8075007a34ec05780c9016a4a04a648dc723c60a0403884150dea13341bd81ff00cd01c608c811700be0a2403840c980c20104001811900be044c01e8d3b0512555418080f1056a1c3c19c8295129e53741c98b37061d02d603080af0082000c08c811700be00f469d82891b8e2b940a6841500e323d405a80c48083000c08c803d1a76503ca4f9375286e371ca1f921500aa0234150402380be0cb49398348800701d401e85cb04064dd4a1f8003004603dc3428c490cbe34240978d8d0585008e971806100be0a240114003a5c60184a1f805f0512000c011c4cd03a61052001d43f26ea04641378023000638a46ca83328007010403a803d01ee031c94e92e326ea172c08c805f0512008c71480030cde20c434992b10ab6073c15d835b1b15008e03a803d01ee031c011804125c650fc2e581171a76017c14481c505ee058c0388d8d274202bc45e846c8173032434084bf017103269ae866105da03249d594370b964cfc0f984bf091e07a40658d2902a1032613980e30e4e0322071c05f00d602cc0a281f90e4e49140968baa8173557c05c80532abe0a6c06492270a4a34ac071805f0bd5038e0e387a304d5032e02f846d082d032606493c304320a6a064d24501924d740658681097e1dba065c4e1248a0324096935d019619ec07184810dd21bbc54d86370d9e026a071c7470399032e1768661248a03241de86830b72123c14d8219122e07a411a8bca81932bdc940935d0cc203249d58d3b007a172c99f84bf091e00840dd834b1aae09ba064c1f300be04b417940c1898e032a020c041052902ee118800a814f4d54234408b862a0c5c0b4407b8b9219fa038cc3d0d024a7411f406f8122092a01bc3730821002e01b83811e0e4614005900b00124554139804b03f61d7c25b917c8017002c6de910a806f0304005c0710702002c0049155057e402c2e582c9219a4614185813305da00f469d93ab1e0e09bc01b840700f6182444b8b7f0eba056201bcf07001600248aa8071057e402c1c093ab048234ec0239059230a00dc8be84b7104a1f643b087df0ee61f5c904879d22da1054037947d294a483ca4385232406190c14986bf0dc2526c4698870801700248aa8071070245f425b800b0116402a005c5cb1e0e01c41c091850012455401b917d096e20943ef877d01c602f486680bb027a45e433682c10652002c09981c3112e423c20384bf05a20d142d28bfc80e3002401d80c90616063c109905903f600248aa813302260ccc0538ae7230201c407390cc831f07ec004915502660bb48058f07230a0bbc0c982190666423c0288113278610b417c4133801224548b940cb819603ea064c05f110d01c6099824d0192010403a80f7094a245403891728267402c05982b7094a132c46e915480e34554199803b00a6101c4a7811322da045c41a8f07211e01c440b918480e301c43eb40a780a645f4259803b00ea0464176818f219a478ca5b82e5129e318c09981d30372029c03e418f8232442c01d85a702260b6c805821320b22b9c073c2e300be046401d80530106045c03a8a9b0226018c07389fe82b349148bc40c18232442a038d209240e02cc0d8807104ee10649e1905880ab503c041806500e64d543f280551a76072c43b82c3279e09f409a405581061f94a07864f08b60194030807326aa0a2410c827304da097402a80c1047a0aa416182830056042445c851e81830a2406040838c9e116c42b892910ca0cf44684073810601cc0309355051201943e280b3034201d40c7815905324bec0df418f80e601d415c818f281e527c34040838c9e068403a845b010621aca55408380ea020c3f2407384560d040d0807500e64bec3f1407386820d0c2af854d26aa05f419e82eb093a001c0128075286e2c14968807307f50d0e0a981b286834d5445f807503424cd414480210c26047403587790aea11ec9cf8ded007e05542b1854d0e92009447787e4867b3654a4f43358106011217cc03b05f10cc6a0786ba85fb172417e407980f23c941ee8f20865b00f419a408b8166359203ccf0d008a3afc03c8ea5065a0cc4045432d9d7e3c9478685c900f23a9479082d5059e0b5c7778ee31dfe) (ReplayFast.packedGroup 6 0x8fa047c01b00e20c6406481970e5e54743e788590fa220bc3e6884d08c6039c031808f140a08fa031c01b00e203243978327011e08fc031937f017211f411b40a78032006c038831900960dc439d951d0f9e2164053808f173208fa053c07106321ceca8e87cf0f6a0dc40a280d10d1a0a9c17881d7008d025e1458018811f13e49f04063a9c23292020c0190516038a00cc0a7003605a41a8804b01e204941b7805700c6025c14086c101fe022c0cf86c500321484a59808f046e148c074804081ff029c078812500c6012c1b780970d82006c0b4805705020d440ce8885046e022c3628521051e52cc047852301d22b8a078ca47051e03fa053c0a706a203c40f98281003605a4280814b0262023a0a5ca05055d04c600d81690a021a2c0458e3a81e34cd41c440dd89fa54fa053c01b014e018c06e80a700c60e24452801b02d20c2c9f58280814f006c1c4816906a2012c1b8809702424c7405392b708ee08da031caeb051e018a04bcadb051e03c2047c6510205006e0148389012e00a4025814b00360dbc098401b8296025c025826d045222cc00d8097024a023c014801f015e0a1c11c86370db1052e6de801a82170d940d140978036012c04b8dbd0551025e1428675290209ca047c01b24e600a4025800503420614139401ba502012c04b92ef04524e840d787930e1e006c0478ad8803708a400d81ef25a209fc0e1814b0551023e04b93a125de012c11486370f261cb40d7833b044a086c054802903e247b4175846b04d24a942d580210e0e216c14482870fca238425184d10412023a04bc04b29924a0404b874b00ae236435d87d5045206bc0dd85cb0551025e01482390215023e127824d004e083404b8ba5011d042e00f94c9021602ba03bc2a300ed023e15180fe805308ec04780288477011c30181532649023e3278153051e116c56e828f0476023c221819b055a2bac3a483310c9a0c2c30e92670fa21fe421183ad075e0bac570423b84760d8c1b28a47024a2baa015c075129e00ac0638df8856b512420a42b3803204f2125c29d0495061e14b8217070a05dc0b2819280bf017c0c3418588be0612158c05f17bd03ce22f80f28533117c16941b588be06d2111c45f04450a5e02f82ba83d3117c0f4411f88be047a0b9c05f02e5028622f80a082f3017c0bc40eb80be03aa14ac05f27ad027602f809c841b017c106426588be0992024c05f00910a4e02f947681af117c06b40ed88be03b2144c05f08050a1e02f82b2850b117c24f413180be04c207ac05f01e90a0602f8468819f117c067427f88be11e213ec45f0a1d09de22f850284e3117c41c426b88be18ba133c45f11ed073e02f81ce849b017c520424b80be199a120c05f18e506be22f81ae847f017c143423580be103a10bc05f19e102ae02f80aa8427017c538420380be177a0ffc05f191907f622f8c9483f3017cac040c588be03120f9c05f10d9077e22f899283a7117c3bc41cd80be19f20e5c45f073d003e22f800e838f117c40a41c580be09c20e1c45f086106ee22f86928373017c5db41b180be2e7a0c9c05f13fd063e02f956a82fb017cab2417780be47520b1c45f0f19056622f86de82a3117c332414f80be22520a6c05f1121051602f89d08283017c4f4413d80be2792099c05f13e904be02f89e2825b017c4f5412780be27ba015c45f0055040e02f89ac81ff017c4c240f780be26ea078c05f134d039e02f89d881c7017c4c440d180be273a065c05f1399032602f89e08173017c4ed40b780be27da05ac05f1471023602f89e680fb017c4f8407780be26c2038c05f13bd019e02f898a80c7017c4db404d80be2662022c05f13b9010e02f89ec8083017c4d7403d92ce0ac414b4023a11223ec1e783dd1f31000e0208dbd29924eaca108003007a008c0fe85cb1a76184c142802100be362c0e780430352179c3a580050d2a36542bb833306b60aea021c05f004636f469d80030c260104a64828500865084ab5803d03fa073c6c5956509ea011471486771b2a351c8dc80db211101160208dbd29924eaca108003007a008c0fe85cb1a76017c02280770013002419940458086000c6de803d004601049d581fd0b9634ec30994c9050a29cc02f83ad010627fc0e7956b2aca01dc67881970d2203fc27a8009122a137c6a940439b7a01040118003113a2bdc66a80b905d50106a1b8dbd0006184c010803d1a76017c2e593ab008201148ea8043113a1664ab285d90a0201aa021cd3b007a000c6de80210c2650dc2e593ab008a010c020802300be01c443b80b703bd011602f8289093216d4081830503d1010e02080031b7a00f401193ab03fa172ca1b8061004234ec02f82890d02399c4689271263201dc3b383c90cbe0b741994041a86e0714a1b8b97000636f401e8023275607f4010931905ba0152011c023000600f402f82891b7a00843099281286e53240308dc7284201142d5865d008619c42f3890b08f61de46898d4700820132022c03d004636f46e3943700c24a040018613004234ec539805f051201140bb810300c6015c0a08ece80c75324a108177000a041c031930d07890116011803d1b7a5324a1b94211b8e172c69d80030c260a14030802114e6017c144811d121606a40338045080a4d74221876d00fa18bc0464067807a5324a108dc72502)))) (q (q (ReplayFast.packedGroup 6 0x4d445a406d80aa0184051800304e609b44948029022a046c08c8835050607a49ae80d680ab028c001826d04e65084494864f00aa00a408a811b106a0dec0f4833f00da116c14940a3800602bc13682730c4e18aca0780a3266e0ce40668b04815f09b4139862b0e222e5c36780a3822a018408d87c704060cfc0c840839d960b3c74b404d837a09cc004403580aa0022018c0310006028c7f7911922361f9400f821917524f0c88884190bee082c05987510df100c600180af027e00d40188037009a193c01b820f00d600fc12a8083020e13ac38f81b101c9020e04186a702a9020e10780e504ca4f6c21f881108120e9c1f9822b0836047c197867302f100c6035813f015e00c404180b7007e02ec05f862b036102fe68c949f266a0a5205dc0bb08124f2407240bb841e4f6c00c4083815e00c40358083016f0f7c8954083827e0136204806b07be0f4c8918083032a4f24a1f8437009900c6035803107be3ff2018c031015b07ec0b54031816601ac1ef8ef70b8a00c201ac035226a01ac1eb80ad223d00d67fa81dd00d61024899943f028e00d425a8247016e153c05f935d225d02de50c8078815f452c09f913707be01aa056c053007e50fc9ae85c92532184c1f181b5087502a60078072813b000c154405982360012000c0630001002e0808d5c80030ab433a86772502002c1d580af0cea19bc33b825903760004767823907ea0ad2000c6e9000e000437a833300171d0c3e188651b2a02a2000c66f0cea0004188816f02c61c7c33b800b0aae08e2005c09d064a0962000c6750dd21d0c22681bb0be61a5c34a88e70dc61bd4005866f0cee1b6c05d80ad0fba182411984350936001c008818d0ff60d2c00182530272000402c8261121102b62ab86e911ce1d0c2268697015a049460180b7001502ee3748743089a1a5c05681250dc6239c8f186f50cee00441a58c030016155c05bcb3309de0e1c03540ad8cea1ba43a1844d0d2e239c37186f50016049412b835306c603a45468a83061a01ac2778557166500460ba817f03021cac08e400b8cea19dc0928743015a038407580110dea02ec00886f5015a1d0c075844d0cee1a5c47386e3001602dc0038394816f001c1fd806102ce0cca008c3990cea02b43a180eb089a19dc34b86950dc6038433781250dee0d44048801107f602dc001806102ce0eac0b840b781b24a7c43e80f1061a02dc6218c41150a0a8c07e82cd00fd03c601d8298802319dc056874301d6239c22686750d2e1a540788011007e31843f240f1a3ee052205dc0bb01d2095a075c6770cde19d40b78311030503a6371844d04a208b40dd40e18cee0ab410940bb86a60d8c54540ad8cea054433b801b172e0c940c181e7008101de3098076803b336c0934015802a0072054c6750445029e03a8262814b01d40e9409d8c9e0e2204cc01b06cd025e1928136811f0dac0ed4087874e10e203dc02f043d01de030827c809f0294217400f801e013c0038194801f00a4027800f063e018c0928057034201d408a890b00ee02bc21988d10c4901de11c80a91662061a027c063024a013a037c025064a0c8c36c86070889018e192801a809f013c014805703460d9c126824b0bde2af2027c0290616015c013841b003605a4165812500ee0714280810b07c207fc30a885e805300a40318125009d00a6192802880c7018c03a816080c701d41008075034201bc0ad806300f61d240a9800304da309c326407b80de0c740318075064e216c117800300f61c3c1368097011e021c02881f70b2a0b6204bc31d111e216c2ca83ab0b462962043c85b17921654047407b80ea0c9c031806f25b62e6442d8375063a021c5e48595011e1a7403d408f960a0842043c06f06ea1a02037c2f500c701d40d0812b02ba0dbc004c0630012012c00783250232018403284470c9e021c49481ab034e116c46880e080c70024025800f010e24a4192837f05ea01d40d0812b02b6013e2af8680801f012c004817300ae0c940a180b3002617a400781ab06fe002a007c009076205ca004c04b00c6002402081e70e4e021c00781250e8606dc38b804f06a20d544cd823304a1013e00480870096010403181e7001e06dc0f280ad28420b7c0598013009e0cdc0478097015e50fc617806e812f08e413883f51b55023e57a82891b99013e0d483ff009e0cca007c009010e508416f8727013a02cc0098729001e06ac0058641061a4432007c00900961ca40424009801202cc00781250132023c07580b302860b7c19b82fe811f003c0a180b300c6012c11081b9008213fc0f181bf00d5003e16f80b30026003c0a1808f00ae23f42f4800a811f003c0a1804b01d6140404280490166026447e88f901760f32007c063009602cc4c1808f00822e0c0f28107001e0dfa047c0eb0092025c059801306a20cdc0a1873d0afa20ac42c85e9011e1c0463740978a46012c0598535032a0262047d2ab0715018e3b48009810e020c039892906fe06ac004404d846a1144229804c8083000c10c401980060a6c0d980190516006414e83890096010400c836f263e0a04092801b0192051403886c502ca08fc5cc80d08083006414e83890032006c020809700e20c6405380c90e5e54740cb87cf0fa21f343da8859105e213423180e700c6023c068868d0d5a081402393f5021e) (ReplayFast.packedGroup 6 0x4c20b402f83424e7c007811c802f1a9c02c401382ae0272006c0130546025c4938017004e00341d880cd00ae03fc1b5802f020a0c7c0f5804301c213e402a80e907860ebc02d827709c615448db88f500060c1a02dc3b10d010156006805701fe0ec4066858d08b202a4a84852d00fd010e18f81a9243e1e2429280610396019413388e4805f00341d880cd00ae03fc1b589270e6a004c0cd80fd00b6220c3e6884d031201fc01780e103c202a435f852f0dc100be009819b001a0ec4066836b11061f3c3da880b09f24fd49a281d701d20a3c9d080ea802f0a74009c01300fa005c192829f113d005e009800d002e04b466a80c11139005e00680131d9e14fc009800d0e2a04bc34880170282015c033807d076204cc39880430676420c30f808c803b2ce40d4874b05d61a5c460401780263e4c0064013826a249c00683b10266004c03380170282015400e831f031204ba00ec927001a0ec4033807d026613fc14f81d10522227c09780cb01e60aa200bc013001a019c493807d002e0c2c4ca88b5113e041413b84e302c21a1c14880ca802f003403e83b1026652fc3e7808f10b2010c0f085fb0259004e02b800d8256002402f830b00aa043c0068303116900360958013021e017c18580730282002403780a10019004e087805500be01cc0958141001219dc18588b501e6078c0b18272801b04ac099800d0246007403392d7104e1efc29a8013029e053439e80b3027a01b4090835f049217e426b860f0c7a005c01793150cb251a405e876b0f561a3c3c7405f80e604ac0a08009001a048c00e80770266025403381a100ea112c598805f107a04f203bc10f00e604ac0a08009001a048c00e8125019e019c09e83571e6653c429480430002090404480848027007403b89270a0203b400e812b0102019c0cc8009001a048c2d688330fa64284009955681db043c02a8077010201cc095814100120034091830b116a474c0f1821b01ea08a40fe867b00d902162a38af5110101de00e812b0102019c0068123000204cc38e813d003a01cc09581410012003409180f1012a032c18580a080df0024095821d00e605040d080050abe3f3476c841501da0c74115812900ee01ba040c0730256050415c805480e700340598107021e02040e48081024a01cc493801d02560acc09940738036020410e812b026603c40658073003a0034091819f280620a442688270f7e1cf4042835106de3ccc09e85ff0d8218f417480f7249e0cac02140f78d120c2c15282e726f604ba042c0850103020407b800c80e700742988081001a01cc07bc2a300cd01ce006812500e5020604080f184ea043a009c013039902060068123027602cc0788145025603dc02a808106f601b410d826e8103020449392e9025e02cc07b822526f202340a48ba105d5052600e8199001a048c29994031056202c9a3812c828b0204000892681e3003415180ca81030154078830b0102007427e800d024604ac097810f070e078c8e992bb043603d41528a03027904ae151800c81e3003405980f1020f0a8c07b40f1803a066400681230a66500c41987d301e25544151801281e30034091801d012a0732040c01d09fa066400681230a66500c41588590101004e06783570279003600680b30026025c0878055028a03c406681250166004c0678107012e249c361801c819f0dc406740f18166004c07880ff02560d44067814881e301540878097003a025480d830b00b603c407a91d28257015408780970166004c00e812b1e660516185830300b504ae29885270256112c05440978166006c04b810e819f03d41374089811219ec0674123828a1cdc22a800d076204cc091812d02aa17a42c68043034a13e4345852b08e205b4a0a412388aa00341d88133088654240a087371452019c0fc85372792548c29f870f008649f4091846f0c8a23120b1c091257501662f78058815730f423a868080ef109c6fe404980c6006c0d48057000601940b1807702b20cec05582a90091058e0018057047a01220b0c057166e1ea20aec55f0edd056e0d080750239016617d8026805300a402c4005805200120aac0290561054e014829680ff00a403f40278052009a0a8c0290461052e0148206829300a40e040138052004a02dc02900b501260148048812f00a404b40f5805203d20a2c02910d1050e01481ce827300a4125413780520c6a09ac02905bd0036014800c826300a410b401d80520072095c0290425049e014837c813300a404c411f8052064a087c02907090436014818e821700a40be4107805253e2080c02902ed03fe0148a7c81fb00a45fd40f18052301a075c029174503a60148c1081cb00a45ed40b5805202d203ec02900f903860148c2481b300a45f6404580520112066c0291875030e0148be6817f00a453640bb80522ec205bc02917dd02a60148c2c814700a45f1409d805208e2039c2a30265015601481a2806b030c2438790805300a4054803500060152036c133024e019c086813c80ab075400c40238046097416787210316436201ac04b005300d40018028806b01540368153199200d2036c055199201b4001807305520022014c00900aa332401482a880db01546648029013a00a40d384772891015600480550146000ca108929281e193c0368073027e09cc1419337015f)) (q (ReplayFast.packedGroup 6 0x1c2c0084007800e012400e83db0031000600d83250001001600180468003000c03280050002532402880a500210016001827300c2010400a803900621a541508059000a50fc0d0935d047a010c0054059808252a40234015a5a20054002800103420a0a00ad2d1020a0104023870b02b6035400a400b801607a2024c3d90091001e003825e80af09d40a9401185520042028c6190021013e13a80ae809b09ec008404b84ea2ffa024c00712f5011e003825c808b0914008403d84ea047a01cc275122d00d613a810a806309d4657402f84ea0402016c007244900a600394ee804f1acc0084025800e3ff2011c27900210076003903a8033001c80a4017800e3f9a007c0170131001e026801d287e06f400e8019004600fc006800f25324d7400384a5004a00a420280271d5a3edc7d9809f1f3d009e006800f005e19040138215006200b41d289230f223d647ce8f9b0ffa5142018c5c1035a3a640418ea71d563a8c2ea83970cb639342fb859c805f06f47578f63197e3e847d58035005900a6012801d037a00640118007007e4a640068775005242ac7568fb3064202c42bd8087016900a60de800d003a00640118025005e00c4014802c806301e41ef8ea8805f304c7d383df1f6d009600e81bd0032008c01f9299094a001c9ae80b3001a003c1678025080a00bc2e2951f00623b948788fb301de4392018c7950ec21e645378ee100f6438a017cee721e632fc07790e6804b0034167801d037a006401180070166003c01285c52a3e1e643b880291dca3ecca49832080531e543b0801d037a006401f800725321724059800f02a219049d8894b004e185c35386db005e0dec08a81e91276090a012cc1321fe0f7c876402380520bf200cc01d008a003c0de800d007a006432083a100620b1c16a8f5f0d520e9474c401d8166003400781bd003a046401c8063004616cc01287950ec2237402484a51fb6378425983e6804700740de8119001a00e4011801f00a6018c0048115023609b4009c83503d2011c1d886f50025011e46880d700b2034a01cc01d037a0024015cb6917ca50cc18f885a803b011400e802b15ca06f40898117001203e40608075007602cc0078415082e00e446e84a501f61b440638429015500e6006800f00620b1c86d90d71dbe43643548641074900ae0de801d0226045c00480f900ea00ec022801b25a201840ac928100020dec624802b044a245a00ec045001a06f401e801d0032190402381bd001a00f42e280b3001e00e48ec87950ec20126059800f0c2e237436d946c808f00344458030803b0074022c1bd0087198c06f809102b60a0a012c1bd18260f74848401d801e1a9c05981bd001a00f42e2803923b24ec400cc1bd116e3052007c1fb008e014400780ad00d200ec00c800d062a051c16b8099013604e42218cb0803306f41d8805703f6012c1548066801f011c00e81fb037a014412d8a6903ea09cc00c8225001e07b200ec1fb037a057a008c025001a0074008873f00860ec40228317054604c40a1951d0f9e1f3442c884d08c6039c2f483e1090a01cc0934045803a0402021c01d008601b45f44043801a009418b80110e7e050ca8e87d1105e01bc0854025803a015c012812500e22faa012c057003a017c085401d808600740928024803b010c0008045003a032429a80e2808b010c022804900020044228819f0032500c41987d3003a032407180950616003404980d10d32042400ac0010029012600880b3054612f2022c043000201da012c02500ed010e00882a3001a02e4021800100b61d2c008873f166e015c976817b01c614fc06d81970912039a021c00100922faa00ec2a30023004405b8001002202dc1d880c3001a011406c801d06a2332a00ec011016e003400e817b0032010c05f8561014d010e06c8011016e0ec4061800d008a0d8c665401d802202dc1d880c3003a02fc06e800101b100760088125016d004636d801d00e2030c02b80bf06d6004405d801900e2030c06c8045001a010c18b80e5024e0aaa00ec019002202ec18f86db02961c5403f8699018601dc0848015800608f40f440118db601140cd801100e2036406183130d1a01f402b817b017e52fc3e6884d001a20ec23184f90146078407240118db60064192807f01021d2c0d48b390022054c170800d06f6013c22b40118352006419282e102964a04006830d00d6004413b80152a9a1f22008cecf00320c940bd8011003a13c407240818db601fc05f80450186114c04a830d001901fe012805700ee030a03ec6db0d4e062403880bf00ae030a03bc077016e0a8c064407782a601dc03e8045017e114c80d407d8546054c0718451203501de0a9801900ee011415c800d02f61144146407782a601dc0bd8075005d01de1ac819d0d82114c29892ff10522134311407383c205ea036c0d9054601b2038c06d00be0a8c05b406d80e200340228737062e01b4071951d0fa220bc037c50111d101b602f81250191017e02f8071001a0c5ca5980e706564fac071405f80be0a8c06c405f80da1b6c229800d00be32c2036c06f105621642f4806c80df140492a406d8a0201b439986ab0d621a34345830b023e0434088815a80db01b415180be80db00346ba810080cf07ec00c405f86ca02da02dc36501910166288916480ab0a7415180268027) (q (ReplayFast.packedGroup 3 0x13e4081400b801e001e0058007287e0012005c0030016001c02e803b0232044c08b80f9129e071c06280330e16008a005c003044e001e0018007001600a49ae800104e607642e4826d007e252c01b860904d6004401693c9026d00460008d8d008a012c4684007800e002e008800d04da09cc005800126ba1724a2482fd022a046c18f8061106a07a406b8947076219cc1b88181004e00bc01e8057006a0a9c2808016802309b4139800b000200140298115023600ac009400b801604fc01f8041000209cc136802126ba172417e894703d201345a781df009d002e020800104e600149e18ba9082a378437a84bf02ba) (ReplayFast.packedGroup 0 0x24003805501320004006808b0016000c00f8025064e001400e8e65015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34157 : (runProg 6 (evenMask 217) (s34157,get4 s34157 0) p34157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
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
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34157 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,Z7238,(R u1 Z4 1)⟩,⟨Z974,Z4836,Z974,Z974⟩,⟨Z1913,(R Z5525 u90 90),Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z6536,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3918 u90 90),Z7426,(R Z270 u38 38)⟩,⟨(R Z1177 u88 88),(R Z5114 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2104,Z5833,Z2104,Z2104⟩,⟨(R u122 (R Z3014 u90 90) 122),(R (R Z6683 u108 108) u118 118),(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4300,Z7633,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1388,Z5255,Z1388,Z1388⟩,⟨(R u36 Z2259 36),(R (R Z6091 u70 70) u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3237 63),(R Z6986 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4720,(R Z7727 u116 116),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5405,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,Z6256,Z2478,Z2478⟩,⟨Z3452,Z7124,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3746,Z7261,(R u65 Z27 65)⟩,⟨Z1048,Z4885,Z1048,Z1048⟩,⟨Z2001,(R Z5572 u90 90),Z2001,Z2001⟩,⟨(R u63 Z2815 63),(R Z6564 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4022,(R Z7458 u116 116),(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),Z5175,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2134,Z5853,Z2134,Z2134⟩,⟨(R u127 Z3062 127),(R Z6892 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4404 u90 90),(R Z7655 u108 108),(R u15 Z621 15)⟩,⟨Z1429,Z5305,Z1429,Z1429⟩,⟨Z2347,Z6135,Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R (R Z7017 u70 70) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4769,(R (R Z7760 u108 108) u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1712,(R Z5427 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R Z6338 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3506,(R Z7150 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R Z7288 u118 118),(R u65 Z69 65)⟩,⟨Z1076,Z4902,Z1076,Z1076⟩,⟨Z2029,Z5633,Z2029,Z2029⟩,⟨(R u24 Z2872 24),(R Z6610 u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z424 1),Z4164,Z7574,(R u1 Z424 1)⟩,⟨(R Z1286 u90 90),(R Z5194 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2169,Z5869,Z2169,Z2169⟩,⟨(R u63 Z3128 63),(R Z6911 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4624,(R Z7678 u108 108),Z689⟩,⟨Z1482,Z5324,Z1482,Z1482⟩,⟨Z2377,(R Z6160 u116 116),Z2377,Z2377⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7045,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z886,Z4792,(R (R Z7825 u108 108) u118 118),Z886⟩,⟨Z1811,Z5453,Z1811,Z1811⟩,⟨(R u49 Z2545 49),(R Z6432 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3591,Z7180,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3864,(R Z7357 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1094,Z5085,Z1094,Z1094⟩,⟨Z2065,Z5694,Z2065,Z2065⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6644 u116 116),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z482 u12 12),Z4232,(R Z7602 u116 116),(R Z482 u12 12)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨Z2229,(R Z6056 u70 70),Z2229,Z2229⟩,⟨(R Z3200 u58 58),(R Z6963 u70 70),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z722 u70 70),Z4678,Z7701,(R Z722 u70 70)⟩,⟨(R u32 Z1511 32),Z5356,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2393,(R Z6214 u108 108),Z2393,Z2393⟩,⟨Z3326,(R Z7104 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z941,Z4812,Z941,Z941⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5499,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u113 Z2636 113),(R Z6484 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,Z7218,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z7244,(R u1 Z8 1)⟩,⟨(R u24 Z981 24),Z4846,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1955 102),(R Z5530 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2745 113),Z6543,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3986,(R Z7432 u118 118),Z300⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5126,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2109,Z5840,Z2109,Z2109⟩,⟨Z3018,(R Z6692 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4304,Z7639,(R u79 Z550 79)⟩,⟨Z1393,Z5290,Z1393,Z1393⟩,⟨Z2304,(R (R Z6096 u70 70) u118 118),Z2304,Z2304⟩,⟨(R u63 Z3244 63),(R (R Z6990 u70 70) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4753,Z7734,(R u79 Z752 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z5411,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R Z2502 u108 108),(R Z6276 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3462,Z7130,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7269 u116 116),(R u65 Z32 65)⟩,⟨Z1053,Z4889,Z1053,Z1053⟩,⟨Z2007,(R Z5576 u90 90),Z2007,Z2007⟩,⟨(R u127 Z2837 127),Z6580,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4030,(R Z7472 u118 118),(R u79 Z346 79)⟩,⟨Z1241,Z5181,Z1241,Z1241⟩,⟨Z2138,Z5857,Z2138,Z2138⟩,⟨Z3091,(R (R Z6896 u70 70) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),(R Z4416 u90 90),Z7663,(R u79 Z646 79)⟩,⟨Z1447,Z5309,Z1447,Z1447⟩,⟨Z2352,Z6140,Z2352,Z2352⟩,⟨(R u127 Z3262 127),(R (R Z7027 u70 70) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4776,Z7776,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1756 102),Z5431,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2530 113),Z6407,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3524,Z7159,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,Z7332,(R u1 Z104 1)⟩,⟨(R u24 Z1080 24),Z5066,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 Z2037 36),Z5638,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2880,(R Z6618 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z440 65),Z4173,(R Z7583 u108 108),(R u65 Z440 65)⟩,⟨Z1291,Z5201,Z1291,Z1291⟩,⟨(R u122 Z2179 122),Z5911,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3152 127),(R (R Z6915 u70 70) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,Z4638,(R Z7683 u118 118),Z695⟩,⟨Z1495,(R Z5328 u90 90),Z1495,Z1495⟩,⟨Z2381,Z6186,Z2381,Z2381⟩,⟨(R u127 Z3295 127),Z7049,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z902,Z4797,(R (R Z7835 u108 108) u118 118),Z902⟩,⟨(R Z1815 u100 100),Z5486,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6442 u118 118),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3613,(R Z7185 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3874,(R Z7367 u116 116),(R (R u68 Z190 68) u100 100)⟩,⟨(R (R Z1123 u70 70) u88 88),Z5089,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u102 Z2072 102),Z5818,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2955 113),(R Z6655 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4240,Z7614,(R u76 Z486 76)⟩,⟨Z1351,Z5220,Z1351,Z1351⟩,⟨(R Z2238 u108 108),(R Z6063 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z3209 122),(R Z6971 u70 70),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z728 15),Z4684,(R Z7707 u108 108),(R u15 Z728 15)⟩,⟨(R u32 Z1515 32),Z5392,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6223 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3347,Z7110,Z3347,Z3347⟩⟩,⟨⟨Z951,(R Z4819 u90 90),Z951,Z951⟩,⟨(R Z1892 u38 38),Z5504,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u36 Z2664 36),Z6500,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3665,(R Z7224 u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,Z7250,(R u65 Z19 65)⟩,⟨Z998,Z4877,Z998,Z998⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z5563 u90 90),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2768,(R Z6551 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z315 15),(R Z3993 u90 90),(R Z7442 u118 118),(R u15 Z315 15)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5135,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2115,Z5844,Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R (R Z6703 u116 116) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4348,Z7644,(R u79 Z557 79)⟩,⟨(R u32 Z1399 32),Z5295,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2326,Z6112,Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R (R Z6996 u70 70) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4761,(R Z7743 u108 108),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5415,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z6310,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,(R Z7134 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7276 u118 118),(R u1 Z41 1)⟩,⟨Z1063,Z4893,Z1063,Z1063⟩,⟨Z2015,(R Z5580 u90 90),Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z6587,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4038,(R (R Z7486 u116 116) u118 118),(R u24 Z369 24)⟩,⟨Z1260,Z5185,Z1260,Z1260⟩,⟨Z2145,Z5861,Z2145,Z2145⟩,⟨(R Z3095 u58 58),(R Z6901 u70 70),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u79 Z657 79),Z4448,(R Z7668 u108 108),(R u79 Z657 79)⟩,⟨(R Z1468 u31 31),(R Z5313 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2360,Z6148,Z2360,Z2360⟩,⟨(R u63 Z3266 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4780,(R Z7782 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1771 36),Z5440,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2534 113),Z6414,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,(R (R Z7165 u108 108) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R Z7340 u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1086,Z5071,Z1086,Z1086⟩,⟨(R u36 Z2047 36),Z5650,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6623 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4190,Z7588,(R u65 Z449 65)⟩,⟨Z1299,Z5205,Z1299,Z1299⟩,⟨(R Z2184 u108 108),(R Z6034 u70 70),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,Z4658,Z7691,Z704⟩,⟨Z1500,(R Z5336 u90 90),Z1500,Z1500⟩,⟨(R u102 Z2385 102),Z6196,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3317,Z7073,Z3317,Z3317⟩⟩,⟨⟨Z913,Z4801,Z913,Z913⟩,⟨(R u36 Z1821 36),Z5490,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2595 49),Z6458,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3618,Z7193,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3878,(R Z7380 u116 116),(R u1 Z213 1)⟩,⟨(R (R Z1127 u70 70) u118 118),Z5101,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2084,Z5823,Z2084,Z2084⟩,⟨(R u122 Z2994 122),(R Z6667 u118 118),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u76 Z498 76),Z4252,(R Z7620 u116 116),(R u76 Z498 76)⟩,⟨(R Z1363 u31 31),(R Z5231 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u36 Z2244 36),(R Z6075 u70 70),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u122 Z3216 122),(R Z6976 u70 70),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z735 15),Z4694,Z7714,(R u15 Z735 15)⟩,⟨Z1535,Z5397,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6234,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,Z7114,Z3378,Z3378⟩⟩,⟨⟨Z964,(R Z4823 u90 90),Z964,Z964⟩,⟨Z1897,Z5508,Z1897,Z1897⟩,⟨Z2669,(R Z6515 u108 108),Z2669,Z2669⟩,⟨Z3680,Z7229,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R Z7254 u116 116),(R u65 Z23 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4881,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1977,(R Z5568 u90 90),Z1977,Z1977⟩,⟨(R Z2778 u38 38),(R Z6559 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3998,(R Z7448 u108 108),(R u79 Z328 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5168,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2128,Z5848,Z2128,Z2128⟩,⟨(R u127 Z3051 127),(R Z6888 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4368,(R Z7649 u116 116),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1409,Z5300,Z1409,Z1409⟩,⟨Z2342,Z6127,Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R (R Z7004 u70 70) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4765,(R Z7754 u108 108),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5419 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2519 49),Z6316,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3495,(R Z7142 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R Z7283 u108 108),(R u1 Z45 1)⟩,⟨Z1071,Z4898,Z1071,Z1071⟩,⟨Z2024,(R Z5584 u90 90),Z2024,Z2024⟩,⟨Z2855,(R Z6596 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4046,Z7570,(R (R Z403 u70 70) u88 88)⟩,⟨Z1280,Z5190,Z1280,Z1280⟩,⟨Z2154,Z5865,Z2154,Z2154⟩,⟨(R u122 Z3110 122),(R Z6907 u70 70),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z669,Z4468,(R Z7673 u108 108),Z669⟩,⟨Z1478,Z5320,Z1478,Z1478⟩,⟨(R Z2370 u38 38),Z6155,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3270 63),Z7041,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4784,(R (R Z7794 u116 116) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1783,Z5448,Z1783,Z1783⟩,⟨(R u113 Z2540 113),Z6422,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3579,Z7176,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R Z7350 u116 116),(R u65 Z128 65)⟩,⟨(R u24 Z1090 24),Z5076,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u102 Z2058 102),Z5689,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2927 49),(R Z6635 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z4228,(R Z7594 u116 116),Z459⟩,⟨(R Z1310 u58 58),Z5209,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2193,(R Z6042 u70 70),Z2193,Z2193⟩,⟨Z3175,(R (R Z6941 u70 70) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z718 u70 70),Z4664,Z7697,(R Z718 u70 70)⟩,⟨(R u32 Z1504 32),Z5345,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u102 Z2389 102),Z6203,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3322,Z7099,Z3322,Z3322⟩⟩,⟨⟨Z936,Z4808,Z936,Z936⟩,⟨(R u36 Z1829 36),Z5495,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2632 113),(R Z6475 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3635,(R Z7199 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3882,(R (R Z7389 u108 108) u116 116),(R u65 Z238 65)⟩,⟨Z1167,(R Z5109 u90 90),Z1167,Z1167⟩,⟨Z2090,Z5828,Z2090,Z2090⟩,⟨(R u122 Z3005 122),(R (R Z6678 u108 108) u116 116),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z512,Z4282,(R (R Z7625 u108 108) u118 118),Z512⟩,⟨Z1371,Z5240,Z1371,Z1371⟩,⟨(R u36 Z2250 36),(R (R Z6083 u70 70) u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3232 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4710,(R Z7720 u116 116),(R u79 Z744 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5401,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2454,Z6248,Z2454,Z2454⟩,⟨Z3417,Z7120,Z3417,Z3417⟩⟩,⟨⟨Z969,Z4832,Z969,Z969⟩,⟨(R u102 Z1905 102),(R Z5516 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2707 49),(R Z6524 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,(R Z7233 u108 108),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,Z7239,(R u1 Z5 1)⟩,⟨(R u24 Z975 24),Z4841,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1923,(R Z5526 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6538,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3958,Z7427,(R Z271 u38 38)⟩,⟨(R Z1179 u88 88),Z5115,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2105,Z5834,Z2105,Z2105⟩,⟨(R u122 (R Z3015 u90 90) 122),(R (R Z6684 u108 108) u118 118),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4301,Z7635,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1389,Z5256,Z1389,Z1389⟩,⟨Z2295,(R (R Z6092 u70 70) u116 116),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R (R Z6987 u70 70) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4728,(R Z7728 u118 118),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5406,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2479,Z6260,Z2479,Z2479⟩,⟨Z3456,(R Z7125 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3747,(R Z7262 u116 116),(R u65 Z28 65)⟩,⟨Z1049,Z4886,Z1049,Z1049⟩,⟨Z2002,(R Z5573 u90 90),Z2002,Z2002⟩,⟨(R u63 Z2823 63),Z6570,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4024,(R Z7459 u118 118),(R u79 Z341 79)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5176,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2135,Z5854,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6893 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4408 u90 90),(R Z7657 u116 116),(R u15 Z622 15)⟩,⟨(R u76 Z1430 76),Z5306,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2348,Z6136,Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z7018 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4770 u90 90),(R (R Z7761 u108 108) u118 118),(R u79 Z786 79)⟩,⟨(R u36 Z1726 36),(R Z5428 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2527 113),(R Z6342 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,Z7154,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R (R Z7290 u116 116) u118 118),(R u65 Z70 65)⟩,⟨(R u24 Z1077 24),Z4903,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2030,Z5634,Z2030,Z2030⟩,⟨(R u24 Z2874 24),(R Z6611 u108 108),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z426 1),Z4168,(R Z7575 u116 116),(R u1 Z426 1)⟩,⟨Z1287,Z5195,Z1287,Z1287⟩,⟨(R u122 Z2170 122),Z5870,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3136 63),(R (R Z6912 u70 70) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z690,Z4628,(R (R Z7679 u108 108) u116 116),Z690⟩,⟨Z1483,Z5325,Z1483,Z1483⟩,⟨Z2378,(R Z6163 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3291 127),Z7046,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z887,Z4793,(R Z7827 u116 116),Z887⟩,⟨(R Z1812 u100 100),Z5481,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2547 49),(R Z6438 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3593,Z7181,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3866,(R Z7359 u116 116),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1095,Z5086,Z1095,Z1095⟩,⟨Z2066,Z5698,Z2066,Z2066⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6646 u118 118),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z483 u12 12),Z4234,Z7608,(R Z483 u12 12)⟩,⟨Z1343,Z5217,Z1343,Z1343⟩,⟨Z2230,(R Z6058 u70 70),Z2230,Z2230⟩,⟨Z3201,(R Z6964 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R Z723 u70 70),Z4680,(R Z7702 u116 116),(R Z723 u70 70)⟩,⟨(R u32 Z1512 32),Z5360,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u102 Z2394 102),(R Z6216 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3327,(R Z7105 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z948,(R Z4813 u90 90),Z948,Z948⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5500,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R Z2645 u116 116),(R Z6488 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3656,Z7220,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7245 u116 116),(R u1 Z9 1)⟩,⟨(R u24 Z983 24),Z4847,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u102 Z1961 102),(R Z5531 u90 90),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2750 u118 118),Z6544,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3988,Z7436,(R u15 Z305 15)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5131,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2110,Z5841,Z2110,Z2110⟩,⟨(R u63 Z3024 63),(R Z6695 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4316 u90 90),(R Z7640 u116 116),(R u79 Z551 79)⟩,⟨Z1394,Z5292,Z1394,Z1394⟩,⟨Z2313,Z6103,Z2313,Z2313⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6992 u70 70),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4754 u90 90),(R Z7736 u108 108),(R u79 Z753 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5412,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R Z2503 u108 108),Z6278,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3464,Z7131,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R Z7273 u108 108),(R u65 Z34 65)⟩,⟨Z1057,Z4890,Z1057,Z1057⟩,⟨Z2009,(R Z5577 u90 90),Z2009,Z2009⟩,⟨(R u127 Z2840 127),(R Z6582 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z4032,(R Z7479 u108 108),Z349⟩,⟨Z1242,Z5182,Z1242,Z1242⟩,⟨Z2140,Z5858,Z2140,Z2140⟩,⟨(R Z3092 u58 58),(R Z6897 u70 70),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4418 u90 90),(R Z7664 u116 116),(R u79 Z647 79)⟩,⟨Z1452,Z5310,Z1452,Z1452⟩,⟨Z2354,Z6143,Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R (R (R Z7028 u70 70) u108 108) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4777,(R Z7777 u108 108),(R u79 Z793 79)⟩,⟨(R Z1762 u100 100),Z5436,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2531 113),Z6410,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,(R Z7161 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3817,Z7334,(R Z113 u4 4)⟩,⟨Z1082,Z5068,Z1082,Z1082⟩,⟨Z2038,Z5639,Z2038,Z2038⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6619 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4174,Z7584,(R u65 Z441 65)⟩,⟨Z1293,Z5202,Z1293,Z1293⟩,⟨Z2180,(R Z6030 u70 70),Z2180,Z2180⟩,⟨(R u127 Z3153 127),(R Z6919 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z696,Z4651,(R (R Z7685 u116 116) u118 118),Z696⟩,⟨Z1496,(R Z5333 u90 90),Z1496,Z1496⟩,⟨(R u102 Z2382 102),Z6190,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3296 127),(R Z7050 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z903,Z4798,(R (R Z7843 u108 108) u116 116),Z903⟩,⟨Z1817,Z5487,Z1817,Z1817⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6443 u118 118),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3614,(R Z7186 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3875,(R Z7374 u116 116),Z194⟩,⟨(R (R Z1124 u88 88) u118 118),Z5090,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2076,Z5819,Z2076,Z2076⟩,⟨(R u113 Z2956 113),(R Z6656 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4242,(R Z7615 u116 116),(R u76 Z489 76)⟩,⟨Z1355,Z5221,Z1355,Z1355⟩,⟨(R Z2240 u108 108),(R Z6068 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3210 122),(R Z6973 u70 70),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u15 Z730 15),Z4686,Z7708,(R u15 Z730 15)⟩,⟨(R u32 Z1516 32),Z5393,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6224 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,Z7111,Z3372,Z3372⟩⟩,⟨⟨Z952,(R Z4820 u90 90),Z952,Z952⟩,⟨(R Z1893 u38 38),Z5505,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2665,Z6503,Z2665,Z2665⟩,⟨Z3666,(R Z7225 u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7251,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4878,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z5564 u90 90),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨Z2775,(R Z6552 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z317 15),(R Z3994 u90 90),Z7444,(R u15 Z317 15)⟩,⟨(R u24 Z1192 24),Z5137,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2119,Z5845,Z2119,Z2119⟩,⟨(R u127 Z3045 127),(R (R Z6704 u116 116) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4356,Z7645,(R u76 (R u68 Z593 68) 76)⟩,⟨(R u32 Z1401 32),Z5296,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2327,Z6118,Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,Z4762,(R Z7749 u108 108),Z758⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5416,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3489,(R Z7135 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7278 u108 108),(R u1 Z42 1)⟩,⟨Z1064,Z4894,Z1064,Z1064⟩,⟨Z2016,(R Z5581 u90 90),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6588,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z375 u4 4),Z4040,Z7567,(R Z375 u4 4)⟩,⟨Z1273,Z5187,Z1273,Z1273⟩,⟨Z2147,Z5862,Z2147,Z2147⟩,⟨Z3096,(R Z6902 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z658 79),Z4452,Z7669,(R u79 Z658 79)⟩,⟨(R Z1469 u31 31),Z5314,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2361,(R Z6150 u108 108),Z2361,Z2361⟩,⟨(R u63 Z3267 63),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4781,(R Z7787 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1772 36),Z5441,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2535 113),Z6416,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3574,(R Z7167 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,Z7345,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1087 24),Z5072,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u36 Z2048 36),Z5681,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6624 u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4192,Z7590,(R u65 Z450 65)⟩,⟨Z1300,Z5206,Z1300,Z1300⟩,⟨Z2189,(R Z6036 u70 70),Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z6934 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z707,Z4660,(R Z7692 u108 108),Z707⟩,⟨(R u32 Z1501 32),(R Z5337 u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2386,Z6198,Z2386,Z2386⟩,⟨Z3318,Z7076,Z3318,Z3318⟩⟩,⟨⟨(R Z914 u90 90),Z4805,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z1823 36),Z5491,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2597 49),Z6460,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3619,Z7195,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3879,(R Z7383 u108 108),(R u65 Z232 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z5102 u90 90),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2086,Z5824,Z2086,Z2086⟩,⟨(R u122 Z2997 122),(R Z6674 u108 108),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u76 Z500 76),Z4254,(R Z7621 u118 118),(R u76 Z500 76)⟩,⟨(R Z1364 u31 31),(R Z5232 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2245,(R Z6079 u70 70),Z2245,Z2245⟩,⟨Z3219,(R (R Z6977 u70 70) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4696,(R Z7715 u116 116),(R (R u15 Z741 15) u31 31)⟩,⟨Z1536,Z5398,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6242,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,(R Z7115 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z965,(R Z4824 u90 90),Z965,Z965⟩,⟨(R u102 Z1899 102),(R Z5509 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,Z6518,Z2700,Z2700⟩,⟨Z3682,Z7230,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3742,(R Z7255 u118 118),(R u65 Z24 65)⟩,⟨Z1023,Z4882,Z1023,Z1023⟩,⟨Z1978,(R Z5569 u90 90),Z1978,Z1978⟩,⟨(R Z2779 u38 38),(R Z6560 u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z4000,(R Z7450 u116 116),(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5169,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2130,Z5849,Z2130,Z2130⟩,⟨(R u127 Z3056 127),(R Z6889 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4392 u90 90),(R Z7650 u118 118),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u32 Z1412 32),Z5301,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2343,Z6130,Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R (R Z7006 u70 70) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4766,Z7755,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5423 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2520 49),Z6322,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3496,Z7146,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3773,(R (R Z7284 u108 108) u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1072,Z4899,Z1072,Z1072⟩,⟨Z2025,(R Z5585 u90 90),Z2025,Z2025⟩,⟨Z2859,Z6602,Z2859,Z2859⟩⟩,⟨⟨Z406,Z4048,Z7571,Z406⟩,⟨(R Z1282 u90 90),Z5191,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2159 u58 58),Z5866,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6908 u70 70),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z671,Z4492,Z7674,Z671⟩,⟨Z1479,Z5321,Z1479,Z1479⟩,⟨(R Z2372 u38 38),Z6156,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7042,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4785 u90 90),(R Z7803 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,Z5450,Z1791,Z1791⟩,⟨Z2541,Z6428,Z2541,Z2541⟩,⟨Z3585,Z7177,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R Z7351 u118 118),(R u65 Z129 65)⟩,⟨(R u24 Z1091 24),Z5081,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u102 Z2059 102),Z5690,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2932 49),(R Z6636 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,Z4229,(R Z7595 u118 118),Z478⟩,⟨(R Z1311 u58 58),Z5210,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2198,(R Z6044 u70 70),Z2198,Z2198⟩,⟨Z3177,(R (R Z6943 u70 70) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R Z719 u70 70),Z4668,Z7698,(R Z719 u70 70)⟩,⟨Z1506,Z5347,Z1506,Z1506⟩,⟨Z2390,Z6204,Z2390,Z2390⟩,⟨Z3323,Z7100,Z3323,Z3323⟩⟩,⟨⟨Z937,Z4809,Z937,Z937⟩,⟨(R u36 Z1830 36),Z5496,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2633 113),(R Z6476 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3637,(R Z7200 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3884,(R Z7392 u116 116),(R u65 Z239 65)⟩,⟨Z1168,(R Z5111 u90 90),Z1168,Z1168⟩,⟨Z2093,Z5829,Z2093,Z2093⟩,⟨(R u122 Z3008 122),(R (R Z6679 u108 108) u116 116),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4286,(R Z7627 u116 116),(R u15 Z524 15)⟩,⟨Z1376,Z5241,Z1376,Z1376⟩,⟨(R u36 Z2253 36),(R (R Z6084 u70 70) u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3233 63),(R Z6982 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4712,(R Z7723 u108 108),(R u79 Z745 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5402,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2465,Z6250,Z2465,Z2465⟩,⟨Z3418,Z7121,Z3418,Z3418⟩⟩,⟨⟨Z970,Z4833,Z970,Z970⟩,⟨(R u102 Z1906 102),(R Z5518 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2712 49),(R Z6527 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3688,Z7234,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3706,Z7241,(R u1 Z6 1)⟩,⟨(R u24 Z977 24),Z4843,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1951 102),(R Z5528 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2743 113),Z6539,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3978,(R Z7429 u108 108),(R Z272 u38 38)⟩,⟨(R Z1180 u88 88),Z5120,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2107,Z5838,Z2107,Z2107⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z6690 u116 116),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4302,Z7636,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1390,Z5286,Z1390,Z1390⟩,⟨Z2300,(R (R Z6094 u70 70) u118 118),Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R Z6988 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4751,(R (R Z7730 u116 116) u118 118),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5408,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2495,Z6272,Z2495,Z2495⟩,⟨Z3458,(R Z7126 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7263 u118 118),(R u65 Z30 65)⟩,⟨Z1051,Z4887,Z1051,Z1051⟩,⟨Z2004,(R Z5574 u90 90),Z2004,Z2004⟩,⟨(R u63 Z2826 63),Z6572,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4026,(R Z7469 u108 108),(R u79 Z343 79)⟩,⟨Z1235,Z5178,Z1235,Z1235⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨Z3068,(R Z6894 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),(R Z4410 u90 90),Z7661,(R u15 Z634 15)⟩,⟨(R u76 Z1440 76),Z5307,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2349,Z6138,Z2349,Z2349⟩,⟨(R u127 Z3260 127),(R (R Z7019 u70 70) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4771,(R (R Z7766 u116 116) u118 118),(R u79 Z788 79)⟩,⟨(R Z1737 u38 38),(R Z5429 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2528 113),(R Z6344 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3519,(R Z7155 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R Z7304 u116 116),(R u65 Z71 65)⟩,⟨(R u24 Z1078 24),Z5057,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u36 Z2035 36),Z5635,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u24 Z2875 24),(R Z6612 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R Z7576 u118 118),(R u65 Z434 65)⟩,⟨Z1289,Z5196,Z1289,Z1289⟩,⟨Z2171,Z5871,Z2171,Z2171⟩,⟨(R u63 Z3140 63),(R Z6913 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4634,(R (R Z7680 u108 108) u118 118),Z691⟩,⟨Z1490,Z5326,Z1490,Z1490⟩,⟨(R u102 Z2379 102),(R Z6164 u118 118),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3292 127),Z7047,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z888,Z4795,(R (R Z7830 u116 116) u118 118),Z888⟩,⟨(R Z1813 u100 100),Z5484,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2548 49),(R Z6439 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3595,(R Z7183 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3868,Z7363,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1096,Z5087,Z1096,Z1096⟩,⟨(R u102 Z2070 102),Z5704,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2952 113),(R Z6648 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z484,Z4236,(R Z7609 u116 116),Z484⟩,⟨Z1344,Z5218,Z1344,Z1344⟩,⟨(R Z2236 u108 108),(R Z6060 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3202 u58 58),(R (R Z6968 u70 70) u116 116),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z726 15),Z4681,(R Z7703 u118 118),(R u15 Z726 15)⟩,⟨(R u32 Z1513 32),Z5361,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2397,Z6220,Z2397,Z2397⟩,⟨Z3328,Z7107,Z3328,Z3328⟩⟩,⟨⟨Z949,(R Z4814 u90 90),Z949,Z949⟩,⟨Z1871,Z5502,Z1871,Z1871⟩,⟨(R u36 Z2653 36),Z6494,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3661,Z7221,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R Z7246 u118 118),(R u1 Z12 1)⟩,⟨Z985,Z4848,Z985,Z985⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5561 u90 90),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2755,Z6547,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z308 15),Z3990,Z7437,(R u15 Z308 15)⟩,⟨(R u24 Z1189 24),Z5132,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2112,Z5842,Z2112,Z2112⟩,⟨(R u63 Z3025 63),(R Z6696 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4320,(R Z7641 u118 118),(R u79 Z555 79)⟩,⟨(R u32 Z1395 32),Z5293,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2318,Z6104,Z2318,Z2318⟩,⟨(R u127 Z3248 127),(R Z6994 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4755,(R Z7738 u116 116),(R u79 Z754 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5413,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2504,(R Z6282 u116 116),Z2504,Z2504⟩,⟨Z3465,(R Z7132 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z7274,Z35⟩,⟨Z1058,Z4891,Z1058,Z1058⟩,⟨Z2010,(R Z5578 u90 90),Z2010,Z2010⟩,⟨(R u127 Z2841 127),(R Z6583 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z4034,(R (R Z7480 u108 108) u116 116),Z353⟩,⟨Z1248,Z5183,Z1248,Z1248⟩,⟨Z2141,Z5859,Z2141,Z2141⟩,⟨(R Z3093 u58 58),(R (R Z6898 u70 70) u116 116),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4420 u90 90),(R Z7665 u118 118),(R u79 Z648 79)⟩,⟨Z1464,Z5311,Z1464,Z1464⟩,⟨Z2355,Z6144,Z2355,Z2355⟩,⟨Z3264,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4778,(R Z7779 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5437,Z1765,Z1765⟩,⟨(R u113 Z2532 113),Z6411,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3566,(R Z7163 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R Z7338 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1083,Z5069,Z1083,Z1083⟩,⟨Z2039,Z5643,Z2039,Z2039⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6620 u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R Z7585 u116 116),(R u65 Z446 65)⟩,⟨Z1294,Z5203,Z1294,Z1294⟩,⟨(R u122 Z2181 122),(R Z6031 u70 70),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3154 127),(R Z6921 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,Z4652,Z7688,Z697⟩,⟨Z1497,(R Z5334 u90 90),Z1497,Z1497⟩,⟨(R u102 Z2383 102),Z6194,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3298 127),(R Z7051 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4799 u90 90),(R (R (R Z7846 u108 108) u116 116) u118 118),(R Z911 u90 90)⟩,⟨(R u36 Z1819 36),Z5488,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2577 113),Z6454,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3615,Z7191,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3876,(R Z7378 u108 108),(R u1 Z200 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z5099,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R Z2081 u100 100),Z5820,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2958 113),Z6659,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,Z4246,(R Z7616 u118 118),Z492⟩,⟨Z1356,(R Z5222 u90 90),Z1356,Z1356⟩,⟨Z2241,(R Z6070 u70 70),Z2241,Z2241⟩,⟨Z3213,(R Z6974 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z731 15),Z4688,(R Z7709 u116 116),(R u15 Z731 15)⟩,⟨Z1519,Z5394,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6227 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,Z7112,Z3375,Z3375⟩⟩,⟨⟨Z960,(R Z4821 u90 90),Z960,Z960⟩,⟨(R Z1894 u38 38),Z5506,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2666 36),Z6504,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3668,Z7227,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7252 u108 108),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z4879,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z5565 u90 90),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R Z2776 u38 38),Z6555,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3995 u90 90),Z7446,(R u15 Z318 15)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5166,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2121,Z5846,Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R Z6884 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4360,Z7646,(R u76 (R u68 Z599 68) 76)⟩,⟨(R u32 Z1405 32),Z5297,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2328,Z6119,Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4763,(R Z7751 u116 116),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5417,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),Z6312,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,Z7137,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R Z7280 u116 116),(R u1 Z43 1)⟩,⟨Z1065,Z4895,Z1065,Z1065⟩,⟨Z2019,(R Z5582 u90 90),Z2019,Z2019⟩,⟨(R u127 Z2850 127),(R Z6592 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u68 Z386 68),Z4042,Z7568,(R u68 Z386 68)⟩,⟨Z1274,Z5188,Z1274,Z1274⟩,⟨Z2149,Z5863,Z2149,Z2149⟩,⟨(R Z3097 u58 58),(R Z6905 u70 70),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u79 Z659 79),Z4456,(R Z7670 u116 116),(R u79 Z659 79)⟩,⟨(R Z1470 u31 31),Z5315,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2364,(R Z6151 u108 108),Z2364,Z2364⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7037,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4782,(R (R Z7788 u108 108) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1773 36),Z5442,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2537 113),Z6418,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,(R Z7168 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7346,(R u65 Z126 65)⟩,⟨(R u24 Z1088 24),Z5073,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u36 Z2049 36),Z5683,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6631,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4194,Z7591,(R u65 Z452 65)⟩,⟨Z1302,Z5207,Z1302,Z1302⟩,⟨Z2191,(R Z6038 u70 70),Z2191,Z2191⟩,⟨(R u127 Z3165 127),(R Z6936 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,Z4661,(R Z7694 u116 116),Z710⟩,⟨(R u32 Z1502 32),(R Z5338 u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2387,Z6200,Z2387,Z2387⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩,⟨⟨(R Z915 u90 90),Z4806,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1824 36),Z5492,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2598 49),Z6464,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3620,Z7196,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,(R Z7385 u116 116),(R u65 Z233 65)⟩,⟨Z1129,(R Z5103 u90 90),Z1129,Z1129⟩,⟨Z2087,Z5825,Z2087,Z2087⟩,⟨(R u122 Z3002 122),(R Z6675 u108 108),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z503,Z4256,(R Z7623 u108 108),Z503⟩,⟨(R Z1366 u31 31),(R Z5233 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u36 Z2247 36),(R Z6080 u70 70),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u122 Z3222 122),(R Z6978 u70 70),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u79 Z742 79),Z4698,(R Z7716 u118 118),(R u79 Z742 79)⟩,⟨Z1546,Z5399,Z1546,Z1546⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6244,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,(R Z7116 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z966,(R Z4825 u90 90),Z966,Z966⟩,⟨(R u102 Z1900 102),(R Z5514 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2705 49),Z6519,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3683,Z7231,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3743,Z7257,(R u65 Z25 65)⟩,⟨Z1044,Z4883,Z1044,Z1044⟩,⟨Z1990,(R Z5570 u90 90),Z1990,Z1990⟩,⟨Z2806,(R Z6562 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z4002,(R Z7451 u118 118),(R u79 Z334 79)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5172,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2131,Z5850,Z2131,Z2131⟩,⟨(R u127 Z3057 127),(R Z6890 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4396 u90 90),Z7652,(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1418 u12 12),Z5303,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2344,Z6131,Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4767,(R Z7757 u118 118),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5424 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6330 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7147 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3774,(R (R Z7285 u108 108) u118 118),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1074,Z4900,Z1074,Z1074⟩,⟨Z2027,(R Z5586 u90 90),Z2027,Z2027⟩,⟨(R u24 Z2863 24),Z6607,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4136 u90 90),Z7572,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),Z5192,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2167,Z5867,Z2167,Z2167⟩,⟨(R u63 Z3126 63),(R Z6909 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z682,Z4500,(R Z7675 u116 116),Z682⟩,⟨Z1480,Z5322,Z1480,Z1480⟩,⟨Z2375,(R Z6158 u116 116),Z2375,Z2375⟩,⟨(R u63 Z3272 63),Z7043,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z864,Z4786,(R (R Z7809 u108 108) u116 116),Z864⟩,⟨Z1808,Z5451,Z1808,Z1808⟩,⟨(R u49 Z2542 49),(R Z6430 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3587,Z7178,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,Z7353,(R u65 Z130 65)⟩,⟨(R u24 Z1092 24),Z5083,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 Z2060 102),Z5692,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6639,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z480 u12 12),Z4230,Z7598,(R Z480 u12 12)⟩,⟨(R Z1313 u58 58),Z5214,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2212,(R Z6050 u70 70),Z2212,Z2212⟩,⟨Z3197,(R (R Z6944 u70 70) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z720,Z4672,Z7699,Z720⟩,⟨Z1507,Z5349,Z1507,Z1507⟩,⟨(R u102 Z2391 102),Z6208,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩,⟨⟨Z939,Z4810,Z939,Z939⟩,⟨(R u36 Z1832 36),Z5497,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2634 113),(R Z6482 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,Z7215,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3885,(R (R Z7395 u116 116) u118 118),(R Z244 u70 70)⟩,⟨Z1171,(R Z5112 u90 90),Z1171,Z1171⟩,⟨Z2095,Z5831,Z2095,Z2095⟩,⟨(R u122 Z3012 122),(R (R Z6680 u108 108) u116 116),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u15 Z529 15),Z4290,(R Z7628 u118 118),(R u15 Z529 15)⟩,⟨Z1382,Z5244,Z1382,Z1382⟩,⟨Z2254,(R Z6088 u70 70),Z2254,Z2254⟩,⟨(R u63 Z3234 63),(R Z6984 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4714,(R (R Z7724 u108 108) u116 116),(R u79 Z746 79)⟩,⟨(R Z1550 u96 96),Z5403,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2475,Z6254,Z2475,Z2475⟩,⟨Z3420,Z7122,Z3420,Z3420⟩⟩,⟨⟨(R u24 Z971 24),Z4834,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1907 102),(R Z5519 u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2717 49),(R Z6528 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3697,(R Z7235 u116 116),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7243 u108 108),(R u1 Z7 1)⟩,⟨Z979,Z4845,Z979,Z979⟩,⟨(R u102 Z1952 102),(R Z5529 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2744 113),Z6540,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3980,Z7430,(R Z273 u38 38)⟩,⟨Z1181,Z5124,Z1181,Z1181⟩,⟨Z2108,Z5839,Z2108,Z2108⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z6691 u116 116),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4303,(R Z7638 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1392,Z5289,Z1392,Z1392⟩,⟨Z2303,(R (R Z6095 u70 70) u118 118),Z2303,Z2303⟩,⟨(R u63 Z3242 63),(R (R Z6989 u70 70) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4752,Z7733,(R u79 Z751 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5409,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2501 u108 108),(R Z6274 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3460,Z7128,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7267 u108 108),(R u65 Z31 65)⟩,⟨Z1052,Z4888,Z1052,Z1052⟩,⟨Z2006,(R Z5575 u90 90),Z2006,Z2006⟩,⟨(R u127 Z2834 127),Z6576,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4028,(R Z7471 u116 116),(R u79 Z344 79)⟩,⟨Z1236,Z5179,Z1236,Z1236⟩,⟨Z2137,Z5856,Z2137,Z2137⟩,⟨Z3071,(R Z6895 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),(R Z4414 u90 90),(R Z7662 u108 108),(R u79 Z645 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5308,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2351,Z6139,Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R (R Z7020 u70 70) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4772,(R Z7771 u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1755 102),(R Z5430 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2529 113),Z6402,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3522,(R Z7156 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3814,(R Z7329 u116 116),Z88⟩,⟨(R u24 Z1079 24),Z5058,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2036 36),Z5637,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u24 Z2878 24),Z6615,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4172,Z7581,(R u65 Z437 65)⟩,⟨Z1290,Z5200,Z1290,Z1290⟩,⟨(R u122 Z2172 122),Z5883,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3151 127),(R (R Z6914 u70 70) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,Z4636,(R Z7682 u116 116),Z694⟩,⟨Z1494,(R Z5327 u90 90),Z1494,Z1494⟩,⟨Z2380,Z6170,Z2380,Z2380⟩,⟨(R u127 Z3293 127),(R Z7048 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z889,Z4796,(R (R Z7834 u108 108) u116 116),Z889⟩,⟨(R Z1814 u100 100),Z5485,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2551 49),(R Z6440 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3596,Z7184,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z3873,(R Z7365 u108 108),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1107,(R Z5088 u90 90),Z1107,Z1107⟩,⟨(R u102 Z2071 102),Z5817,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2953 113),(R Z6654 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4238,(R Z7610 u118 118),(R Z485 u12 12)⟩,⟨Z1345,Z5219,Z1345,Z1345⟩,⟨(R Z2237 u108 108),(R Z6062 u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3203 u58 58),(R (R Z6969 u70 70) u118 118),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z727 15),Z4682,Z7706,(R u15 Z727 15)⟩,⟨(R u32 Z1514 32),Z5362,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2401,(R Z6222 u116 116),Z2401,Z2401⟩,⟨Z3345,Z7108,Z3345,Z3345⟩⟩,⟨⟨Z950,(R Z4818 u90 90),Z950,Z950⟩,⟨Z1891,Z5503,Z1891,Z1891⟩,⟨(R u36 Z2663 36),Z6495,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3663,(R Z7222 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7248,(R u1 Z18 1)⟩,⟨(R u24 Z988 24),Z4876,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5562 u90 90),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨Z2764,Z6548,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z309 15),Z3992,(R Z7441 u116 116),(R u15 Z309 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5134,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2113,Z5843,Z2113,Z2113⟩,⟨(R u63 Z3036 63),(R (R Z6702 u116 116) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4324,Z7643,(R u79 Z556 79)⟩,⟨Z1398,Z5294,Z1398,Z1398⟩,⟨Z2319,Z6106,Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R Z6995 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4756,Z7742,(R u79 Z755 79)⟩,⟨Z1659,Z5414,Z1659,Z1659⟩,⟨(R Z2505 u108 108),(R Z6286 u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3467,Z7133,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7275 u116 116),(R u1 Z40 1)⟩,⟨Z1059,Z4892,Z1059,Z1059⟩,⟨Z2013,(R Z5579 u90 90),Z2013,Z2013⟩,⟨(R u127 Z2846 127),(R Z6584 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4036,(R (R Z7481 u108 108) u118 118),(R u24 Z356 24)⟩,⟨Z1259,Z5184,Z1259,Z1259⟩,⟨Z2143,Z5860,Z2143,Z2143⟩,⟨(R Z3094 u58 58),(R (R Z6899 u70 70) u118 118),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u79 Z656 79),Z4444,Z7667,(R u79 Z656 79)⟩,⟨Z1465,Z5312,Z1465,Z1465⟩,⟨Z2358,Z6147,Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R (R Z7031 u70 70) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4779,(R Z7780 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1770 36),Z5439,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2533 113),Z6412,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3570,(R (R Z7164 u108 108) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,Z7339,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1085,Z5070,Z1085,Z1085⟩,⟨Z2040,Z5646,Z2040,Z2040⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6622 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R Z7586 u118 118),(R u65 Z447 65)⟩,⟨Z1296,Z5204,Z1296,Z1296⟩,⟨(R u122 Z2182 122),(R Z6032 u70 70),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3162 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z703,Z4656,Z7690,Z703⟩,⟨Z1499,(R Z5335 u90 90),Z1499,Z1499⟩,⟨Z2384,Z6195,Z2384,Z2384⟩,⟨(R Z3316 u96 96),(R Z7065 u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z912 u90 90),Z4800,(R (R Z7849 u116 116) u118 118),(R Z912 u90 90)⟩,⟨(R u36 Z1820 36),Z5489,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2594,Z6455,Z2594,Z2594⟩,⟨Z3616,Z7192,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3877,Z7379,(R u1 Z201 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5100,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,⟨(R u122 Z2992 122),(R Z6664 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u76 Z496 76),Z4250,(R Z7618 u108 108),(R u76 Z496 76)⟩,⟨(R Z1362 u31 31),(R Z5228 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2243,(R Z6071 u70 70),Z2243,Z2243⟩,⟨(R u122 Z3215 122),(R Z6975 u70 70),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z734 15),Z4692,(R Z7713 u108 108),(R u15 Z734 15)⟩,⟨Z1534,Z5396,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6228 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3376,(R Z7113 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z961,(R Z4822 u90 90),Z961,Z961⟩,⟨(R Z1896 u38 38),Z5507,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2667 36),(R Z6514 u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3670,Z7228,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7253,(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z4880,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R Z5567 u90 90),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R Z2777 u38 38),(R Z6558 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3996 u90 90),Z7447,(R u15 Z320 15)⟩,⟨(R u24 Z1194 24),Z5167,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2122,Z5847,Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R Z6885 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4364,(R Z7647 u108 108),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u32 Z1407 32),Z5299,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2339,Z6122,Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R Z7002 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4764,(R Z7752 u118 118),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5418 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6314,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3493,(R Z7140 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R Z7281 u118 118),(R u1 Z44 1)⟩,⟨Z1070,Z4897,Z1070,Z1070⟩,⟨Z2022,(R Z5583 u90 90),Z2022,Z2022⟩,⟨(R u127 Z2852 127),(R Z6594 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u68 Z397 68),Z4044,Z7569,(R u68 Z397 68)⟩,⟨Z1277,Z5189,Z1277,Z1277⟩,⟨Z2151,Z5864,Z2151,Z2151⟩,⟨(R u122 Z3101 122),(R Z6906 u70 70),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4458,(R Z7671 u118 118),(R u79 Z660 79)⟩,⟨(R Z1471 u31 31),Z5319,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2367,(R Z6152 u108 108),Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z7040,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4783,(R (R Z7789 u108 108) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1774 36),Z5447,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2538 113),Z6419,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3578,(R (R Z7170 u116 116) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,Z7349,(R u65 Z127 65)⟩,⟨(R u24 Z1089 24),(R Z5074 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2050,Z5688,Z2050,Z2050⟩,⟨Z2912,Z6632,Z2912,Z2912⟩⟩,⟨⟨Z455,(R Z4198 u90 90),(R Z7592 u108 108),Z455⟩,⟨Z1305,(R Z5208 u90 90),Z1305,Z1305⟩,⟨Z2192,(R Z6040 u70 70),Z2192,Z2192⟩,⟨(R u127 Z3166 127),(R Z6937 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,Z4662,(R Z7695 u118 118),Z716⟩,⟨(R u32 Z1503 32),(R Z5339 u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u102 Z2388 102),Z6202,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3321,Z7098,Z3321,Z3321⟩⟩,⟨⟨Z917,Z4807,Z917,Z917⟩,⟨(R u36 Z1826 36),Z5493,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2610 49),(R Z6474 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,(R Z7197 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3881,(R Z7388 u108 108),(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),(R Z5108 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2089,Z5827,Z2089,Z2089⟩,⟨(R u122 Z3003 122),(R Z6676 u108 108),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R Z510 u90 90),Z4262,(R (R Z7624 u108 108) u116 116),(R Z510 u90 90)⟩,⟨Z1369,(R Z5234 u90 90),Z1369,Z1369⟩,⟨Z2248,(R (R Z6082 u70 70) u108 108),Z2248,Z2248⟩,⟨(R Z3227 u118 118),(R (R Z6979 u70 70) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4708,(R Z7718 u108 108),(R u79 Z743 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5400,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6246,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,Z7118,Z3412,Z3412⟩⟩,⟨⟨Z967,Z4831,Z967,Z967⟩,⟨(R u102 Z1901 102),(R Z5515 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2706 49),(R Z6522 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3684,Z7232,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,(R Z7260 u108 108),(R u65 Z26 65)⟩,⟨Z1046,Z4884,Z1046,Z1046⟩,⟨Z1999,(R Z5571 u90 90),Z1999,Z1999⟩,⟨(R u63 Z2814 63),(R Z6563 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4018,Z7454,(R u79 Z335 79)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5174,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2133,Z5851,Z2133,Z2133⟩,⟨(R u127 Z3061 127),(R Z6891 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R Z4400 u90 90),Z7653,Z618⟩,⟨(R u76 Z1428 76),Z5304,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2345,Z6132,Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R Z7016 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4768,(R Z7759 u108 108),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5425 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6336,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,(R Z7149 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3794,(R Z7287 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1075,Z4901,Z1075,Z1075⟩,⟨Z2028,Z5628,Z2028,Z2028⟩,⟨Z2871,Z6608,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R Z7573 u108 108),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),Z5193,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u122 Z2168 122),Z5868,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3127 63),(R Z6910 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,Z4502,(R Z7676 u118 118),Z688⟩,⟨Z1481,Z5323,Z1481,Z1481⟩,⟨(R u102 Z2376 102),(R Z6159 u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7044,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z885,Z4791,(R (R Z7824 u108 108) u116 116),Z885⟩,⟨Z1810,Z5452,Z1810,Z1810⟩,⟨(R u49 Z2544 49),(R Z6431 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3589,Z7179,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3863,Z7355,(R u76 (R u68 Z172 68) 76)⟩,⟨Z1093,Z5084,Z1093,Z1093⟩,⟨Z2064,Z5693,Z2064,Z2064⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6643 u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z481 u12 12),Z4231,(R Z7600 u108 108),(R Z481 u12 12)⟩,⟨(R Z1314 u58 58),Z5215,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2214,(R Z6052 u70 70),Z2214,Z2214⟩,⟨(R Z3198 u58 58),(R Z6961 u70 70),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z721 u70 70),Z4676,(R Z7700 u108 108),(R Z721 u70 70)⟩,⟨Z1510,Z5350,Z1510,Z1510⟩,⟨(R u102 Z2392 102),Z6212,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3325,(R Z7102 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z940,Z4811,Z940,Z940⟩,⟨(R u36 Z1835 36),Z5498,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2635 113),(R Z6483 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3641,Z7216,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z261,Z3886,Z7425,Z261⟩,⟨(R Z1176 u88 88),(R Z5113 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2096,Z5832,Z2096,Z2096⟩,⟨(R u122 (R Z3013 u90 90) 122),(R (R Z6682 u108 108) u118 118),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4298,(R (R Z7630 u116 116) u118 118),(R u15 Z531 15)⟩,⟨Z1383,Z5245,Z1383,Z1383⟩,⟨(R u36 Z2256 36),(R (R Z6090 u70 70) u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3235 63),(R Z6985 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R (R Z7725 u108 108) u118 118),(R u79 Z747 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5404,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2477,Z6255,Z2477,Z2477⟩,⟨Z3451,(R Z7123 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z972,Z4835,Z972,Z972⟩,⟨Z1911,(R Z5520 u90 90),Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6535,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3701,(R Z7236 u118 118),Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34157 ok34157)
