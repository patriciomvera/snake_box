import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 828739304229896204) (lf 57349)) (node (lf 1826971) (lf 900805697044971536) (lf 1826971) (lf 1826971)) (node (lf 13490495621) (lf 963880283634581558) (lf 13490495621) (lf 13490495621)) (node (lf 16175194319) (lf 1004410480183771174) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 3449251) (lf 882786897804951572) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 864774695634173976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 925775) (lf 1117010368754810966) (lf 925775) (lf 925775)) (node (lf 9150697582724241866934) (lf 107758515585092) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 927831143905607708) (lf 846767995316830246) (lf 14161436819)) (node (lf 16443220153) (lf 109961632120860) (lf 16443220153) (lf 16443220153)) (node (lf 121510733439179) (lf 107764957872136) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 129757136805980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107389979) (lf 1008913531800387648) (lf 909828285704781880) (lf 6107389979)) (node (lf 103916399583387) (lf 1080966172666970156) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 1004396185324437524) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 129754720567304) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3293523) (lf 1062958373106401292) (lf 1204363)) (node (lf 6509830161) (lf 7600842263873569800208) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 927851486883987514) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679219) (lf 846770194809847850) (lf 7852679219) (lf 7852679219))) (node (node (lf 3020136461) (lf 3539327) (lf 91265370996772) (lf 3020136461)) (node (lf 1351112876580175884) (lf 7600878297068635340824) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14698602707) (lf 9298122896727891165262) (lf 14698602707) (lf 14698602707)) (node (lf 140754200477940) (lf 1004418178912763974) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10537345173) (lf 105564055535660) (lf 7231952432688632627242) (lf 10537345173)) (node (lf 93696104730989123407757334) (lf 7600896313666168111132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 6980100104) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 882782497342062600) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 131954818441328) (lf 1062958376327626812) (lf 18143888187405)) (node (lf 35738221912093) (lf 138551887888428) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547845) (lf 122605479460884) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 15838412808) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 846758097832935444) (lf 4630814725)) (node (lf 352291) (lf 981894679593959440) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 927851487286640704) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 1004423675128807474) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 1134996725959720976) (lf 990895278289027108) (lf 5301985295)) (node (lf 131403384971407) (lf 8855301930079440338968) (lf 131403384971407) (lf 131403384971407)) (node (lf 134155184259268) (lf 9150666042126304673878) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980599019) (lf 122609103339594) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893319) (lf 864786796906020910) (lf 129753781436458) (lf 10268893319)) (node (lf 1405158271937331224) (lf 1135017067730141212) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1826911) (lf 860280996711710732) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 129752304353288) (lf 8658034801) (lf 8658034801))) (node (node (lf 88521223348365) (lf 1080981569252753494) (lf 1062958376864497732) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 1117024657037197356) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044900) (lf 107758515421220) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 765688905285795852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 7231952420594004721684) (lf 13355901063)) (node (lf 12282355879) (lf 9150566924451595370512) (lf 12282355879) (lf 12282355879)) (node (lf 565261) (lf 8265123235300205346880) (lf 565261) (lf 565261)) (node (lf 16980549861) (lf 105015977639996) (lf 16980549861) (lf 16980549861))) (node (node (lf 87970662170764) (lf 1008895936929988632) (lf 129757136781348) (lf 87970662170764)) (node (lf 11289920815357025861650) (lf 8855401009271242670104) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553951382) (lf 12818571352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088513050675216444) (lf 1098993765584724050) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 84626873552489231146975240) (lf 864793393975787578) (lf 7305757431078695960632) (lf 84626873552489231146975240)) (node (lf 2039993) (lf 9298275991627431346204) (lf 2039993) (lf 2039993)) (node (lf 140752589668512) (lf 105012756414476) (lf 140752589668512) (lf 140752589668512)) (node (lf 9482761497348356702400) (lf 801734195516096520) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 270359) (lf 1135043458626453624) (lf 1062964974337015882) (lf 270359)) (node (lf 12953559225) (lf 8265069182209072152622) (lf 12953559225) (lf 12953559225)) (node (lf 9224444023324234301610) (lf 12818645028) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211577) (lf 9002758782482003574796) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 7453331359479384997900) (lf 155655)) (node (lf 1564815) (lf 783705503087034384) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 1135017069474971702) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911023) (lf 945860936248999974) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3219847) (lf 9002920916466635718676) (lf 11476787339)) (node (lf 129205167022219) (lf 981868287690637336) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583948817) (lf 1117012567778066522) (lf 7583948817) (lf 7583948817)) (node (lf 66528440295481) (lf 1004423676336767044) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182728842672787832836) (lf 1008895937198424092) (lf 882796792335859750) (lf 10182728842672787832836)) (node (lf 134153036562610) (lf 1008892084880769052) (lf 134153036562610) (lf 134153036562610)) (node (lf 9224371956933029675210) (lf 111057050353672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 15839256680) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 1135012670153392192) (lf 990893079266000952) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 927847081589604396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 882810540257738772) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 990895278289027080) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3424599) (lf 9002920912068589207564) (lf 1597587)) (node (lf 12953329821) (lf 900819990696345616) (lf 12953329821) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 1135017069743407162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846332147) (lf 105014769680426) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 734172510832263184) (lf 93464394285092) (lf 702640716170477700)) (node (lf 61026049810447) (lf 7084387477402337886232) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698569875) (lf 9298140911126400680014) (lf 14698569875) (lf 14698569875)) (node (lf 140754200477880) (lf 1004423676470984774) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1253525) (lf 113260637044780) (lf 8117414162626811232298) (lf 1253525)) (node (lf 135801968418983) (lf 9297996768450533867548) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861148) (lf 134148203733000) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056383) (lf 1098955282677071880) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 136352865214584) (lf 1062964973397491772) (lf 51131384569869)) (node (lf 11658900734477227884572) (lf 1080977167783411756) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7986815079) (lf 1098959680724262932) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 15838543880) (lf 3195173) (lf 3195173)))) (node (node (node (lf 107762072780933) (lf 3408225) (lf 1098959680723779604) (lf 107762072780933)) (node (lf 1466531) (lf 1135017066924834832) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 1080973874617516096) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104933028083) (lf 1099000916571226162) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 783715955561054232) (lf 107758045659172) (lf 13892722831)) (node (lf 1974447) (lf 963880281621315608) (lf 1974447) (lf 1974447)) (node (lf 1098999269451923604) (lf 9298167939321234718810) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846315707) (lf 1098989367538212938) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 927837191689322542) (lf 9002839868166017318962) (lf 14429642899)) (node (lf 12953526455) (lf 8855364982673246896156) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 860290892316508172) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 101158828146696) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719763613) (lf 1008926174237950042) (lf 1062964973934362692) (lf 121508719763613)) (node (lf 516151) (lf 8043600166933097791534) (lf 516151) (lf 516151)) (node (lf 1621361844068098148) (lf 111063492804644) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3506479) (lf 76971719819276) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 8117396136133673811988) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 702645107706527768) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 9298167925027583557696) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 129755191410748) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 1116976278524944408) (lf 6567806593440074252326) (lf 3422724115)) (node (lf 12550824083) (lf 8855419023669752184856) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 105013292728328) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067180221) (lf 122610311200856) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107194376) (lf 963872585778118714) (lf 8117414170323392626744) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 1080959575597105196) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 990868890211549196) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 909820588183601160) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 7084234350616960499728) (lf 120953259130968) (lf 221199)) (node (lf 9445602264933595545760) (lf 9150593962542034059310) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1135039063399416036) (lf 134153237332004) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391803) (lf 765688908372852748) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1062952875548180492) (lf 1138821)) (node (lf 2214830105) (lf 109960826814480) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 9150593966940080570422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211049) (lf 990896932522786854) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624500363) (lf 3441021) (lf 1062970468271357972) (lf 13624500363)) (node (lf 1053944578863022218) (lf 1134990677302935576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7584096273) (lf 1135030264822464608) (lf 7584096273) (lf 7584096273)) (node (lf 66528306077753) (lf 129755526979652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243008891726479364) (lf 1134996726765027356) (lf 129753512869926) (lf 1243008891726479364)) (node (lf 134153036562580) (lf 6715398554930970476572) (lf 134153036562580) (lf 134153036562580)) (node (lf 9224371956382669815962) (lf 122609640030216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 134156257845364) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 117661167542358) (lf 990893080071340088) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1116998268757737516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 1004413777510744084) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 107758045659144) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 76972793987084) (lf 1409359877)) (node (lf 15100813465) (lf 9297996761853464100880) (lf 15100813465) (lf 15100813465)) (node (lf 13490503876) (lf 8265123232001670463546) (lf 13490503876) (lf 13490503876)) (node (lf 16577880243) (lf 129757338746922) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771571798148) (lf 837759150552727568) (lf 1098976173398310948) (lf 85771571798148)) (node (lf 11142328850567594819598) (lf 8855274908481676066840) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832787605) (lf 9150666037728258162766) (lf 14832787605) (lf 14832787605)) (node (lf 8389615723) (lf 1098987173548294214) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237015) (lf 123151745310764) (lf 882798991359115306) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8855301932278463594524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 860268902083624972) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 828743699054886920) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 1008919577168183374) (lf 1098981670956761148) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 1080981565829988396) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 105014769303588) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 6124985642184786214924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 1062940781456965652) (lf 2617319431)) (node (lf 1315106069256880132) (lf 8855364976076177129488) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 8043708263219759530048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549875) (lf 1004418177973239864) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 109961363611672) (lf 129755660206116) (lf 13892706439)) (node (lf 1974465) (lf 1117002668952191000) (lf 1974465) (lf 1974465)) (node (lf 48934106488855) (lf 9298240000213807661152) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298289549712696230074) (lf 122609640079442) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7896026202252887867526) (lf 1135002774548742190) (lf 9002893911361545863218) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 8265123215508996046876) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 1004410478438940684) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 111055640756232) (lf 17249050849) (lf 17249050849))) (node (node (lf 121508719730829) (lf 1080987066810892384) (lf 1062970471492583492) (lf 121508719730829)) (node (lf 1564855) (lf 8265006131814288850990) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 115455096930340) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 1098955282677268492) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1188963496839159812) (lf 3178869) (lf 7453331363877431509012) (lf 1188963496839159812)) (node (lf 1400875) (lf 900805697581842456) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 981897981886939214) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130791) (lf 909834889686761540) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 1062942981688213542) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 9298167903037351002136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549291054346977304) (lf 14965571592) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 141304224653501) (lf 15839256664) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101165338640532) (lf 1080966176089964602) (lf 7453367412465659838520) (lf 101165338640532)) (node (lf 67623924949035) (lf 1008906378532012076) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 129751768096780) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 846774590507466760) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 8043465042451602014224) (lf 129757136879708) (lf 1319067)) (node (lf 680003) (lf 9150422830154240180278) (lf 680003) (lf 680003)) (node (lf 138554573168868) (lf 1004396186532397094) (lf 138554573168868) (lf 138554573168868)) (node (lf 3277117) (lf 6936777489418304241676) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1062957273594757132) (lf 1138823)) (node (lf 2214797329) (lf 1008885487811002384) (lf 2214797329) (lf 2214797329)) (node (lf 113812943986823) (lf 8265006138411358617658) (lf 113812943986823) (lf 113812943986823)) (node (lf 17248952557) (lf 129757338714150) (lf 17248952557) (lf 17248952557))) (node (node (lf 24740957921293) (lf 3383707) (lf 1099008061383540756) (lf 24740957921293)) (node (lf 33538124898317) (lf 8264925054926368129048) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512453668972421186) (lf 8043744299713359953998) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950812216) (lf 1099000917779185732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312403) (lf 100066497314860) (lf 6789203553321033809962) (lf 10537312403)) (node (lf 31339772698647) (lf 8264961085922410414108) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555816989) (lf 14965997576) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 76968229961736) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 123158725419104) (lf 7453367414664683094076) (lf 1286173)) (node (lf 68723839311931) (lf 119860189937708) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 122605479329812) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 1098989367538040840) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 129751768170508) (lf 2483134469)) (node (lf 8265006124671490523280) (lf 9150449830861283524624) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1663051) (lf 9298167921729048674362) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 891817741525762098) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239499) (lf 927831143100301328) (lf 129754720567332) (lf 3154239499)) (node (lf 11745419407) (lf 7600923333064909127704) (lf 11745419407) (lf 11745419407)) (node (lf 16443482309) (lf 9150566962934502342742) (lf 16443482309) (lf 16443482309)) (node (lf 8255266907) (lf 111057050468426) (lf 8255266907) (lf 8255266907))) (node (node (lf 3691175943) (lf 136347495456812) (lf 93465468403754) (lf 3691175943)) (node (lf 35737953558553) (lf 981894680399265820) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 76972189581324) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 909808493555515400) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 1117005970372755534) (lf 129754989396028) (lf 121506572230805)) (node (lf 12953559197) (lf 1080983764853276716) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 122607894986788) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 666609717644263436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 1062942980480253972) (lf 4765048839)) (node (lf 56628540203047) (lf 8855401004873196158992) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738821) (lf 8043744292016778559552) (lf 6241738821) (lf 6241738821)) (node (lf 16712114405) (lf 105015709335608) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140957193) (lf 927848735823216664) (lf 120952453791780) (lf 1140957193)) (node (lf 32439284424723) (lf 8265069170114444247064) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 12818571300) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227619420) (lf 115455701016658) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 31337759285257) (lf 109964250497078) (lf 129754318307378) (lf 31337759285257)) (node (lf 1581241) (lf 9150593952646429409308) (lf 1581241) (lf 1581241)) (node (lf 140752589668572) (lf 1004413776973873164) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018049) (lf 15837986824) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939724) (lf 1135030264486920288) (lf 1062960576022003782) (lf 8117414157133615939724)) (node (lf 11806492703664705601592) (lf 1008916279371497518) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 14965997604) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 7748380185467472363532) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885804043) (lf 3342709) (lf 846758100785922068) (lf 2885804043)) (node (lf 32438613270539) (lf 9150287705672744402968) (lf 32438613270539) (lf 32438613270539)) (node (lf 1071978770998050958) (lf 1135020369217814606) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 945863680263340100) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 6936804525309719674918) (lf 12013723795)) (node (lf 12685041813) (lf 783712100156801052) (lf 12685041813) (lf 12685041813)) (node (lf 67626072694811) (lf 105015306240008) (lf 67626072694811) (lf 67626072694811)) (node (lf 139104664395965) (lf 134148203995224) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959660571) (lf 927848738507571264) (lf 1062957276547547192) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 864793387331960876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 105013292859412) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 846777889042399240) (lf 3260681) (lf 3260681))) (node (node (lf 1826977) (lf 9297843639466133225488) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 7449960527) (lf 1004403883113906214) (lf 7449960527) (lf 7449960527)) (node (lf 3440961) (lf 6936804511016068513804) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 1062950676524892172) (lf 155653)) (node (lf 1237135) (lf 7895909104260166680592) (lf 1237135) (lf 1237135)) (node (lf 15369543813) (lf 1008916279908368438) (lf 15369543813) (lf 15369543813)) (node (lf 16040943823) (lf 1004411579695415334) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 3506553) (lf 1062957274131628052) (lf 10403029131)) (node (lf 90068884532267569981440010) (lf 109961363685400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 647185) (lf 1135024767264325718) (lf 647185) (lf 647185)) (node (lf 2039929) (lf 122608700555332) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 8117414160427787976742) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 927827290380140572) (lf 16443187349) (lf 16443187349)) (node (lf 138003542139083) (lf 107758515421192) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 129757339156572) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85232590957988797898440714) (lf 1080969474624847936) (lf 8117477220718175928376) (lf 85232590957988797898440714)) (node (lf 138001394393259) (lf 1116994970222805036) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 1004400583371014164) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 882808885621522440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3342675) (lf 7748542315054057996300) (lf 1335435)) (node (lf 6510092321) (lf 8264925050528321617936) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 1008916280176803898) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255332435) (lf 882810541734133802) (lf 8255332435) (lf 8255332435))) (node (node (lf 86321394720907) (lf 89620667195420) (lf 129753512460324) (lf 86321394720907)) (node (lf 1433647) (lf 8043600154838469885976) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 8265123242996786741326) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410315284664) (lf 108864469663814) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537345173) (lf 105557613084716) (lf 828755795830571050) (lf 10537345173)) (node (lf 93696104730988573316399126) (lf 8264979100320919928860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321693) (lf 14966128648) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 76971719622664) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 131954818023491) (lf 8117477222917199183932) (lf 33537050976269)) (node (lf 68723839311917) (lf 963883575726948396) (lf 68723839311917) (lf 68723839311917)) (node (lf 134156258156740) (lf 129752304967700) (lf 134156258156740) (lf 134156258156740)) (node (lf 3473695) (lf 134148203937800) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3244381) (lf 882786895388770324) (lf 10000375941)) (node (lf 417827) (lf 1008916277358231568) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 963880284305670208) (lf 120410416439435) (lf 120410416439435)) (node (lf 1675405039932162148) (lf 105015306682418) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9731956875) (lf 734172511369134104) (lf 103361072824356) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 9150449835259330035736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960373522580) (lf 9298276023513268551766) (lf 120960373522580) (lf 120960373522580)) (node (lf 16980599003) (lf 129755929632842) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282175639) (lf 864786790463569966) (lf 1099008062859935786) (lf 12282175639)) (node (lf 1405189058732695606) (lf 7896134290838605381660) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 794719) (lf 765688908842614796) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 1098959680723648520) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 1117010366271782998) (lf 909834883848290372) (lf 121506840682645)) (node (lf 1564735) (lf 1135039055815114796) (lf 1564735) (lf 1564735)) (node (lf 1621357445551800420) (lf 122608700391460) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408175) (lf 801717702841630732) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 7305739396888977145876) (lf 13356032135)) (node (lf 11745419399) (lf 8855446040869469945872) (lf 11745419399) (lf 11745419399)) (node (lf 761869) (lf 9150566950839874437184) (lf 761869) (lf 761869)) (node (lf 2072821) (lf 122608163684412) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 1008889885857701912) (lf 15838543908) (lf 1204243)) (node (lf 12550856883) (lf 9150548914451132366872) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553853078) (lf 15839256671) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025498824769596) (lf 1099000918718709842) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 84628054252200188107210772) (lf 109963645575226) (lf 7453331383668640809016) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 819750793317302316) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 76972190007308) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 846770192460890120) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 5756068777307456864272) (lf 129755928789066) (lf 270351)) (node (lf 12953559201) (lf 8265105211006091182126) (lf 12953559201) (lf 12953559201)) (node (lf 139104396091627) (lf 15839256612) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277113) (lf 6567806579146423091212) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 846753701665669132) (lf 155659)) (node (lf 1826959) (lf 819734300642869264) (lf 1826959) (lf 1826959)) (node (lf 56630687883271) (lf 9150512902146787754038) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 3375485) (lf 990873288056700948) (lf 13624270987)) (node (lf 837765199679471754) (lf 1008889885857513496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925793) (lf 1135026966287581274) (lf 925793) (lf 925793)) (node (lf 70926621122665) (lf 107764958167108) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182728842672787832836) (lf 1008913529384468508) (lf 1062957275339587622) (lf 10182728842672787832836)) (node (lf 1098981675520901268) (lf 1080949679992438812) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8191345281055680184474) (lf 122609103093768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 15838543967) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 1135012667535679552) (lf 101162049798200) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 963875879145439276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 1004410478975811604) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 103361072824328) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 945832894541742092) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 9150404794865009737744) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 8265069188806141919290) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 122606955724842) (lf 16443662547) (lf 16443662547))) (node (node (lf 79174300680324) (lf 89619861700624) (lf 990885382684229668) (lf 79174300680324)) (node (lf 11142112669538808283150) (lf 900822190256504856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929206034056095482002) (lf 8855446074954330406990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200461496) (lf 108864469794886) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10537312389) (lf 117658683621420) (lf 846770195413827626) (lf 10537312389)) (node (lf 135801968320663) (lf 900825489059872796) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 134153237331976) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 81366276538376) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 138551888207996) (lf 990895278289256508) (lf 85835946946058649289785356)) (node (lf 11658900736126696652828) (lf 1117005965339246636) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7047274567) (lf 1099000914557960212) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 134148204068872) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3440993) (lf 6936723450620822208532) (lf 1105927)) (node (lf 1315075282931302404) (lf 7896134284241535614992) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 981897982089117834) (lf 1117002671636545600) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712114419) (lf 882810542673657912) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222795) (lf 878301993096364056) (lf 107759119400996) (lf 11745222795)) (node (lf 12953444497) (lf 981894680130830360) (lf 12953444497) (lf 12953444497)) (node (lf 134155184144532) (lf 9150666044325327929434) (lf 134155184144532) (lf 134155184144532)) (node (lf 16846250203) (lf 1099000918181838922) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 963865988708352046) (lf 8117414167024857743410) (lf 12282159239)) (node (lf 1515703) (lf 8043744272225569259548) (lf 1515703) (lf 1515703)) (node (lf 1843423) (lf 846753702135431180) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 103358119837704) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386137229) (lf 1008926176385433690) (lf 107759119564868) (lf 103914386137229)) (node (lf 516143) (lf 8264961095818015064110) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 111057050353700) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 990868890009763852) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188959098322862084) (lf 3457393) (lf 828743702276407316) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 6715317487938654404632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 9150666030031676768320) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 1099000917242314812) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 1116982327987077144) (lf 6789167522324991524902) (lf 5570207763)) (node (lf 16308986035) (lf 9150566928849641881624) (lf 16308986035) (lf 16308986035)) (node (lf 66526426882073) (lf 122605478772744) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067049149) (lf 12818645080) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 828750302635278484) (lf 981886984287633466) (lf 846777891995222072) (lf 828750302635278484)) (node (lf 33539064487979) (lf 837769590141796396) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 1004423672578670604) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 93464394285064) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 900803498021683216) (lf 129757136781400) (lf 778267)) (node (lf 565315) (lf 9150666020136072118318) (lf 565315) (lf 565315)) (node (lf 131957302051044) (lf 134148203995172) (lf 131957302051044) (lf 131957302051044)) (node (lf 3440955) (lf 8117333081340843999244) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 9002857861673805905932) (lf 1204357)) (node (lf 2214830097) (lf 927820693310373904) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 9150666024534118629430) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8657969257) (lf 1004423674323501094) (lf 8657969257) (lf 8657969257))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 9003001981259928535060) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 7084333434206809341976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890732048) (lf 1117024662405972080) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 66528305946681) (lf 129755526193220) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243008891927830532) (lf 1135014318951071772) (lf 1062970469479317542) (lf 1243008891927830532)) (node (lf 1499191) (lf 8264925057125391384604) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 5906096136) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 134156257230943) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 119860190535770) (lf 1062970470687277112) (lf 14698111115)) (node (lf 1548349) (lf 1135012667535654956) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 945837291984273428) (lf 7047258181) (lf 7047258181)) (node (lf 3162395) (lf 129755525971976) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3227993) (lf 129751768039436) (lf 2483101701)) (node (lf 12953329809) (lf 900825488254566416) (lf 12953329809) (lf 12953329809)) (node (lf 13490503876) (lf 9150566947541339553850) (lf 13490503876) (lf 13490503876)) (node (lf 16846315731) (lf 1004403883919212594) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 864780748316999696) (lf 846777889042399268) (lf 1171471)) (node (lf 11745452199) (lf 9150422813661565763608) (lf 11745452199) (lf 11745452199)) (node (lf 16443400389) (lf 9298239990318203011150) (lf 16443400389) (lf 16443400389)) (node (lf 8389615707) (lf 1099000917913403462) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 123158389325868) (lf 1062957275608023082) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 9150449837458353291292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 666609717040283660) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 846758097832804360) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 1008919579315667022) (lf 990895279094595644) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 1117010363385823276) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 105015306240036) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 6789068428839538032652) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 9002758786880050085908) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 9150512881256066826256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614469) (lf 8265069192104676802624) (lf 614469) (lf 614469)) (node (lf 2007283) (lf 105015709204536) (lf 2007283) (lf 2007283))) (node (node (lf 13892968591) (lf 109962102767640) (lf 111056580591652) (lf 13892968591)) (node (lf 1974417) (lf 1135017067461705752) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151126) (lf 9298276029010826690656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 990907373118521426) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 837769597188259894) (lf 9002920932959310135346) (lf 1253401)) (node (lf 106115288719513) (lf 9150566931048665137180) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 1004411577950584844) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 5905874952) (lf 17249050817) (lf 17249050817))) (node (node (lf 6936696433977169445004) (lf 1117015863829921888) (lf 129755526266948) (lf 6936696433977169445004)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 122609640030244) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 6272640659568023879692) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1138699) (lf 3195253) (lf 7748479269057321205780) (lf 1138699)) (node (lf 32438747504683) (lf 8043483061248158040088) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 1008919579651211342) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130775) (lf 909834883244310596) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 89620667007004) (lf 6936777503711955402790) (lf 10403094675)) (node (lf 12685090995) (lf 9150666008041444212760) (lf 12685090995) (lf 12685090995)) (node (lf 1549304248956297240) (lf 105014500835336) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 141304224522429) (lf 15838470232) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 101165808427158) (lf 1116994973108994106) (lf 882806687940509752) (lf 101165808427158)) (node (lf 94902964506261946789871642) (lf 1080963973643681836) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 129757338501132) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 97862440861704) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 8264825971336519286800) (lf 134156257230952) (lf 1319063)) (node (lf 1614019) (lf 900825490804703286) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 860285396503117862) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 801717705391882252) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 9002893890470824935436) (lf 1204359)) (node (lf 4362346521) (lf 1080943082922672144) (lf 4362346521) (lf 4362346521)) (node (lf 127008023060679) (lf 8855301948771138011194) (lf 127008023060679) (lf 127008023060679)) (node (lf 140753663541484) (lf 1098983323579875366) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1946296333) (lf 3408255) (lf 765703198936973348) (lf 1946296333)) (node (lf 33538124849165) (lf 8855220865286147522584) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470404365078690807826) (lf 8265105228598277226574) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445145505848) (lf 909835989198389318) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312403) (lf 100060054863916) (lf 6936777505910978658346) (lf 10537312403)) (node (lf 30239992635415) (lf 9150404801462079504412) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369947) (lf 120952655151112) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 765688905285599240) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 123158724870211) (lf 882808886963765308) (lf 15944730714125)) (node (lf 33539064438813) (lf 123158724870188) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 1004423673115541524) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 129756465610760) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 1098955282677825548) (lf 4630618117)) (node (lf 1335331) (lf 9298023783451228373008) (lf 1335331) (lf 1335331)) (node (lf 6107553867) (lf 9150666026733141884986) (lf 6107553867) (lf 6107553867)) (node (lf 2007157) (lf 1004411580500721714) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 981874338628845584) (lf 882808885621522468) (lf 5301723147)) (node (lf 16040452263) (lf 7896071238244798824472) (lf 16040452263) (lf 16040452263)) (node (lf 14832672917) (lf 9298140915524447191126) (lf 14832672917) (lf 14832672917)) (node (lf 8255266875) (lf 122609103208522) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838659591) (lf 136352529055788) (lf 129753781305386) (lf 5838659591)) (node (lf 66524816023607) (lf 1008916278163537948) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218653) (lf 122604942032908) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 81369766199304) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 1135020366734786638) (lf 1098981670956892220) (lf 103914386186381)) (node (lf 16980123837) (lf 1080987063388209196) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 105015977410596) (lf 15503777959) (lf 15503777959)) (node (lf 3375405) (lf 1062930885315297292) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 9002776801278559600660) (lf 11208351879)) (node (lf 10847144912193109418018) (lf 9150548910053085855760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5033730061) (lf 8265105220901695832128) (lf 5033730061) (lf 5033730061)) (node (lf 16712114405) (lf 1098983324787834936) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035172900632860393480) (lf 963859940656201752) (lf 6980042788) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 8855364980474223640600) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 105014501302310) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619388) (lf 129756465717330) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 48929945329673) (lf 981884785264377910) (lf 1098976173398753330) (lf 48929945329673)) (node (lf 12953526425) (lf 9298167905236374257692) (lf 12953526425) (lf 12953526425)) (node (lf 123709958095008) (lf 945860934504169484) (lf 123709958095008) (lf 123709958095008)) (node (lf 17248952545) (lf 134148203511816) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414155484147122316) (lf 1117024659922944112) (lf 129755660353606) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 1080973873409556526) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 120959097602084) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 747674509863337996) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885902347) (lf 3252619) (lf 1062952876085051412) (lf 2885902347)) (node (lf 58827831877675) (lf 9297861658262689251352) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998018190) (lf 981902379933450326) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 828753596807315494) (lf 14161207443)) (node (lf 16443220147) (lf 819740897712635932) (lf 16443220147) (lf 16443220147)) (node (lf 104575551798932480008470554) (lf 122607492284424) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104127525053) (lf 134155384815704) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107144219) (lf 981890282822516800) (lf 9002893914660080746552) (lf 6107144219)) (node (lf 103916399648939) (lf 109963645501484) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 122605478903828) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 882806686598234120) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 702640709660016656) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 8855301946572114755638) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 860290894061338662) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 7231952416195958210572) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 9002839847275296391180) (lf 286725)) (node (lf 1564823) (lf 9150287701274697891856) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 1080973873946427446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943791) (lf 909832139229970470) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 3539321) (lf 9002893894868871446548) (lf 11476770955)) (node (lf 102816082649227) (lf 927825091356885016) (lf 102816082649227) (lf 102816082649227)) (node (lf 7584096335) (lf 1008926176720978010) (lf 7584096335) (lf 7584096335)) (node (lf 66528440393833) (lf 990899682979577924) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 981874339434151964) (lf 1062952877293010982) (lf 1220629)) (node (lf 16443220117) (lf 963856087935975452) (lf 16443220117) (lf 16443220117)) (node (lf 138003407855819) (lf 122608700391432) (lf 138003407855819) (lf 138003407855819)) (node (lf 9335178535360133824700) (lf 1098999263142862940) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537361555) (lf 1080971125838446656) (lf 1062960575082479672) (lf 10537361555)) (node (lf 138001260109995) (lf 1135009369000722476) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 1004403881905946644) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 909830483788398600) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3359063) (lf 909804097522712588) (lf 1597579)) (node (lf 10805813401) (lf 9150368766067990708240) (lf 10805813401) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 1080973874214862906) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7718199347) (lf 882798991828877354) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720901) (lf 95668450910254) (lf 846770192460890148) (lf 86321394720901)) (node (lf 25841409253391) (lf 8264961083723387158552) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 8855419053356566134862) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284664) (lf 122608834773062) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268876933) (lf 13423108140) (lf 1062950678538158122) (lf 10268876933)) (node (lf 101717107957927) (lf 8855274910680699322396) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 15839256584) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 990868890009567240) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 131954818703472) (lf 909830485801779260) (lf 51129237020685)) (node (lf 68723839311901) (lf 981897974504865836) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 129757338566676) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 129757136781320) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 81369766330388) (lf 13221601413)) (node (lf 1368227) (lf 1080973871396290576) (lf 1368227) (lf 1368227)) (node (lf 129206509461643) (lf 981894682815184960) (lf 129206509461643) (lf 129206509461643)) (node (lf 1675407238955417700) (lf 129757338812466) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9731956871) (lf 89620398571544) (lf 129754989035556) (lf 9731956871)) (node (lf 1581231) (lf 9298023787849274884120) (lf 1581231) (lf 1581231)) (node (lf 134155184259220) (lf 8855446081551400173658) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980598971) (lf 129755928846410) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429659287) (lf 109962841055278) (lf 6936804531906789441586) (lf 14429659287)) (node (lf 1405189058262908952) (lf 8043708243428550230044) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778331) (lf 860285394758287372) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 93461307228168) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638221) (lf 1117010368419266646) (lf 1062960575887786052) (lf 103914654638221)) (node (lf 532543) (lf 1135043453861691436) (lf 532543) (lf 532543)) (node (lf 1621361843598311524) (lf 108864469516324) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440943) (lf 846753699786424332) (lf 3440943) (lf 3440943)))) (node (node (node (lf 891803995751956615) (lf 3342697) (lf 7453313349478921994260) (lf 891803995751956615)) (node (lf 15503581351) (lf 9150593946049359642640) (lf 15503581351) (lf 15503581351)) (node (lf 6241689613) (lf 8855446067257749012544) (lf 6241689613) (lf 6241689613)) (node (lf 2007269) (lf 990895278490615868) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 134148204068900) (lf 1543675923)) (node (lf 12282388627) (lf 9298122867041077215256) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 105012755791880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 120959097602136) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252196339615170568) (lf 109964250529850) (lf 7748479288848530505784) (lf 84628054252196339615170568)) (node (lf 16711688377) (lf 837765192095219756) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 122604942458892) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 882798990016725000) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 684626311150501904) (lf 1062970471895236682) (lf 778273)) (node (lf 17248559293) (lf 9150548926545760272430) (lf 17248559293) (lf 17248559293)) (node (lf 139104396091621) (lf 15838470180) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326265) (lf 6936741460621285212172) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 8117414146134136815628) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 837748699420786704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 8265105215404137693238) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8855513644349823500462) (lf 105014501244966) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3391869) (lf 81370840498196) (lf 11476885643)) (node (lf 1053944579064422562) (lf 1080947480969183256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 794641) (lf 1080987069293920352) (lf 794641) (lf 794641)) (node (lf 70926621122649) (lf 107759119622212) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1243008891927830546) (lf 1080953531236483100) (lf 1062958374851231782) (lf 1243008891927830546)) (node (lf 134152768077972) (lf 1116978477548273692) (lf 134152768077972) (lf 134152768077972)) (node (lf 9224371956933029675162) (lf 115461539381256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 15839518824) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 1135014321366990912) (lf 129754720829496) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 1008911876090232876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 1004411578487455764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 129754989035528) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3539287) (lf 1062964970176266252) (lf 1089541)) (node (lf 10805780625) (lf 7084387473004291375120) (lf 10805780625) (lf 10805780625)) (node (lf 13490503876) (lf 8265105217603160948794) (lf 13490503876) (lf 13490503876)) (node (lf 16443662515) (lf 1004423674591936554) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771571798154) (lf 783715955024183312) (lf 93465468026916) (lf 85771571798154)) (node (lf 11142328850567594852390) (lf 8043618169236979400728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832787653) (lf 9150593980134220103758) (lf 14832787653) (lf 14832787653)) (node (lf 2056315) (lf 129755661197382) (lf 2056315) (lf 2056315))) (node (node (lf 1286293) (lf 119857706909740) (lf 1062952877561446442) (lf 1286293)) (node (lf 7010591510958326464662) (lf 7600923335263932383260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 134148203995144) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 765693303332175880) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 138551888470140) (lf 103361073053756) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 1135020364117164076) (lf 12953559227) (lf 12953559227)) (node (lf 7047274535) (lf 105014500835364) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 134156257230856) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 747678907909849108) (lf 1006706695)) (node (lf 1315106069726666786) (lf 8043708236831480463376) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1053955576127045770) (lf 1135017070146060352) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712114419) (lf 1004410481391730744) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 837759151089598488) (lf 129755525972004) (lf 13892706443)) (node (lf 16174669969) (lf 1008916277895102488) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 9298276025712291807322) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 115461539430482) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 1008901984982138926) (lf 9002857882564526833714) (lf 14429642887)) (node (lf 12416639129) (lf 8265105201110486532124) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 882810539720867852) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 107756703219720) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572181645) (lf 1135026963804553306) (lf 129755526135876) (lf 121506572181645)) (node (lf 1581247) (lf 900822191732899886) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 122609103093796) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 76972793561100) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 1062950677061763092) (lf 1188963496369373188)) (node (lf 1515687) (lf 6862891440528599253016) (lf 1515687) (lf 1515687)) (node (lf 100949364644899552838074382) (lf 9298239982621621616704) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 891820491177246788) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 1116999920173121560) (lf 6936741474914936373286) (lf 3422740499)) (node (lf 133603213631667) (lf 8855446045267516456984) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769369) (lf 12818087944) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224719085) (lf 6980100184) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87971199107220) (lf 1008908582051905594) (lf 1062952878500970552) (lf 87971199107220)) (node (lf 67624059232299) (lf 864791188308672556) (lf 67624059232299) (lf 67624059232299)) (node (lf 942187) (lf 105012756545548) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 129753780928520) (lf 3293443) (lf 3293443))) (node (node (lf 516111) (lf 7600743184681767469072) (lf 15838543960) (lf 516111)) (node (lf 581699) (lf 7084387493895012302902) (lf 581699) (lf 581699)) (node (lf 138554573168874) (lf 134155384815652) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473723) (lf 765688909446594572) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 882782498684698636) (lf 1335429)) (node (lf 4362346525) (lf 963849490866208784) (lf 4362346525) (lf 4362346525)) (node (lf 118211393167559) (lf 900825491073138746) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657395039200723048) (lf 105014501376038) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1155085) (lf 3539325) (lf 129752305041428) (lf 1155085)) (node (lf 33538124898341) (lf 900815593186639896) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 1135039060915486832) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 1098986074036666436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86321931657363) (lf 95668450738220) (lf 129753513000998) (lf 86321931657363)) (node (lf 31339772796967) (lf 7084369465202851627036) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321755) (lf 12818513928) (lf 6510321755) (lf 6510321755)) (node (lf 909407) (lf 134156258107508) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 119860190797914) (lf 129754720960568) (lf 14698373275)) (node (lf 35738222026797) (lf 113263120072748) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258149) (lf 1004418175557320724) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 108857557303304) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 1098955282677694476) (lf 4630585349)) (node (lf 15100813457) (lf 7600923328666862616592) (lf 15100813457) (lf 15100813457)) (node (lf 1646790) (lf 8855446063959214129210) (lf 1646790) (lf 1646790)) (node (lf 16846315699) (lf 882810542271004722) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 101160975794212) (lf 3154255887)) (node (lf 11745452175) (lf 9297996766251510611992) (lf 11745452175) (lf 11745452175)) (node (lf 14161584277) (lf 8265123247394833252438) (lf 14161584277) (lf 14161584277)) (node (lf 8389615675) (lf 1004418179181199434) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 131952334995500) (lf 1062958375119667242) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 9298023790048298139676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 1004384090159480844) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 882786895388639240) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 1080977171206242382) (lf 1062970470955712572) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 1135024762163740716) (lf 16980091067) (lf 16980091067)) (node (lf 16040911015) (lf 122607492284452) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 6936642381429482881036) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 6936741465019331723284) (lf 2617368583)) (node (lf 1368103) (lf 8043744265628499492880) (lf 1368103) (lf 1368103)) (node (lf 761931) (lf 8855365002464456196160) (lf 761931) (lf 761931)) (node (lf 16980582645) (lf 122607895248952) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842263877932630150) (lf 109964250251288) (lf 129755928674340) (lf 7600842263877932630150)) (node (lf 131954281660560) (lf 7896134288639582126104) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215052822) (lf 9298276037806919712880) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084829) (lf 1004423677276291154) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13745439023113) (lf 864791194952532022) (lf 129754318176306) (lf 13745439023113)) (node (lf 136902151184567) (lf 9298140883638609985564) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321753) (lf 909832137485139980) (lf 6510321753) (lf 6510321753)) (node (lf 17249018097) (lf 120952453365768) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117288054694580748428) (lf 1117015865977405536) (lf 1098986069003403332) (lf 8117288054694580748428)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 12818513956) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 6936723446222775697420) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2885787659) (lf 3277173) (lf 846758099712180244) (lf 2885787659)) (node (lf 25841543503883) (lf 8264843990133075312664) (lf 25841543503883) (lf 25841543503883)) (node (lf 1071978770998051014) (lf 1080977173689270350) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 1004413780731969604) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 1062947379734790182) (lf 12013707411)) (node (lf 12416606357) (lf 9298239960631389061144) (lf 12416606357) (lf 12416606357)) (node (lf 1794139) (lf 122606686879752) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 15839518808) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101165808427156) (lf 1135009371618508858) (lf 8117450199120411656248) (lf 101165808427156)) (node (lf 94905178124558541550665770) (lf 1116992771199516716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 1098983321835044876) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 129754317864968) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 8855121781696298680336) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 7600923349557583544374) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 1004400584578973734) (lf 7584211023) (lf 7584211023)) (node (lf 3375425) (lf 1062947377989959692) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 7453376395475658784780) (lf 1335431)) (node (lf 6509830169) (lf 1116971880478507024) (lf 6509830169) (lf 6509830169)) (node (lf 118210990497927) (lf 9150449853951027707962) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990771) (lf 1099000915765919782) (lf 1990771) (lf 1990771))) (node (node (lf 3020038157) (lf 3441023) (lf 846767993437601828) (lf 3020038157)) (node (lf 1351112876580225060) (lf 9150368770466037219352) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12470512451469747699730) (lf 8855401038958056620110) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554745) (lf 1004413780866187334) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220755) (lf 102265520603180) (lf 9002812842170206535722) (lf 1220755)) (node (lf 65424633258023) (lf 7084387479601361141788) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869853) (lf 122610311200776) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 828739301008310280) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025429) (lf 123158725681248) (lf 882808888037507132) (lf 33537051025429)) (node (lf 68723570860077) (lf 131954818023468) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443613413) (lf 105013293416468) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 120952453791752) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 1099008060846669836) (lf 2483200005)) (node (lf 303139) (lf 927851484065415184) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 9298239979323086733370) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867123) (lf 1004418177570586674) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239495) (lf 1008895936393117712) (lf 945859281344233508) (lf 3154239495)) (node (lf 96218744414351) (lf 8043645190834743672856) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482261) (lf 8855446079352376918102) (lf 16443482261) (lf 16443482261)) (node (lf 8255135803) (lf 1004423676739420234) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 138549404860460) (lf 1098971775352111146) (lf 5838921751)) (node (lf 66524279136281) (lf 1080973872201596956) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353181) (lf 860278797688422412) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 990873288056143880) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230797) (lf 1008923975214694486) (lf 1099008064067895356) (lf 121506572230797)) (node (lf 139101174472861) (lf 1117015860944044076) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108016365720617126) (lf 122608163455012) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391789) (lf 9002677717688710758412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 9002812830075578630164) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 9298122862643030704144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6241738765) (lf 8855401031261475225664) (lf 6241738765) (lf 6241738765)) (node (lf 2040053) (lf 1099000916973879352) (lf 2040053) (lf 2040053))) (node (node (lf 9731956877) (lf 963877532842246168) (lf 15838412836) (lf 9731956877)) (node (lf 11289920815357227327522) (lf 9150512885654113337368) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108007568553951430) (lf 107764958093380) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658288700) (lf 129757339074642) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48932092846101) (lf 1116999922186387510) (lf 1099008063396806706) (lf 48932092846101)) (node (lf 16711688377) (lf 9150666010240467468316) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 945832893937762316) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 846767993437601800) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615890572) (lf 1135039058432458864) (lf 1062970471626801222) (lf 8117414157133615890572)) (node (lf 11806492703664705601568) (lf 1117002670428586030) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 120952655151140) (lf 16846250155) (lf 16846250155)) (node (lf 3506487) (lf 8117315066942334484492) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033517067) (lf 3375481) (lf 9002857866071852417044) (lf 5033517067)) (node (lf 58827831894059) (lf 819738698689380376) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 1008923977697722454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 107758045659199) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 878307490923020316) (lf 7453331373773036159014) (lf 12013756563)) (node (lf 16443138197) (lf 837755296490553372) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357961242) (lf 122607894986760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131228) (lf 120953259155548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959644179) (lf 981891934036115520) (lf 891813887195267128) (lf 3959644179)) (node (lf 103916399648923) (lf 927843783054671916) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 860278798225293332) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 101160975794184) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 6862891436130552741904) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 9298023804341949300790) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 882810541465698342) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 828739303156154380) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 7231970430594467725324) (lf 90119)) (node (lf 1826967) (lf 9297861653864642740240) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1117002670965456950) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 1004413778718703654) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 3187075) (lf 9002902902068126203924) (lf 13624254603)) (node (lf 129205167055019) (lf 963853888912719896) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510206993) (lf 1080983770759037018) (lf 6510206993) (lf 6510206993)) (node (lf 66528440295513) (lf 990899676537126980) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15944596496403) (lf 981891931620196380) (lf 9002857875967457067046) (lf 15944596496403)) (node (lf 103366442500244) (lf 981870486713892892) (lf 103366442500244) (lf 103366442500244)) (node (lf 120410684874907) (lf 122608834625544) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872510601273245884) (lf 1099000919389798492) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361547) (lf 1116999922857476160) (lf 945857082723811384) (lf 10537361547)) (node (lf 138001260044443) (lf 109964048203820) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 1004406080929234964) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 103359999082504) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1062960572129689612) (lf 1335443)) (node (lf 10805813393) (lf 7084369458605781860368) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 1117002671233892410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577896691) (lf 1004411579963850794) (lf 16577896691) (lf 16577896691))) (node (node (lf 702640716170477700) (lf 138549404860483) (lf 882798990016725028) (lf 702640716170477700)) (node (lf 61026049810471) (lf 8855256894083166552088) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309248211) (lf 9150566958536455831630) (lf 16309248211) (lf 16309248211)) (node (lf 136905708437688) (lf 990900776048754758) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10268876933) (lf 13423370284) (lf 846770194340085802) (lf 10268876933)) (node (lf 100617327796375) (lf 9150422815860589019164) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 15838470152) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 129751767416840) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 136352864952440) (lf 945859282820808764) (lf 51131384569877)) (node (lf 68723570745373) (lf 1008919572671741996) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449944167) (lf 1098983322371915796) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 1098999263142838280) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 129752304484372) (lf 13221666949)) (node (lf 1400995) (lf 1117002668415320080) (lf 1400995) (lf 1400995)) (node (lf 129207314768011) (lf 1008916280579457088) (lf 129207314768011) (lf 129207314768011)) (node (lf 1675407239156768868) (lf 1098983324385181746) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 11745239183) (lf 83567380365336) (lf 1098981670956531748) (lf 11745239183)) (node (lf 1433745) (lf 927851484602286104) (lf 1433745) (lf 1433745)) (node (lf 134154513055892) (lf 9150593986731289870426) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315739) (lf 129757339009098) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 109964250431534) (lf 828760193877082162) (lf 12282159251)) (node (lf 1405189058732695576) (lf 8265069172313467502620) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778327) (lf 801717705861644300) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 97859890610184) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682637) (lf 1135024766928781398) (lf 945863679793578052) (lf 121506840682637)) (node (lf 516155) (lf 7084369475098456277038) (lf 516155) (lf 516155)) (node (lf 1621361844068098150) (lf 122608834625572) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3457327) (lf 882782497342259212) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 828743701202665492) (lf 13745036271621)) (node (lf 12282290311) (lf 9150666003643397701648) (lf 12282290311) (lf 12282290311)) (node (lf 1495245658788495372) (lf 9150593972437638709312) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 2023543) (lf 1004423675799896124) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1080953530968047640) (lf 134156257230884) (lf 1812111379)) (node (lf 16308953267) (lf 8265123213309972791320) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769431) (lf 76972189384712) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067180253) (lf 120952655151192) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 84628054252200188107210760) (lf 927843788759089210) (lf 846777890921480248) (lf 84628054252200188107210760)) (node (lf 136902151184537) (lf 864786790262095916) (lf 136902151184537) (lf 136902151184537)) (node (lf 827459) (lf 990896930777956364) (lf 827459) (lf 827459)) (node (lf 3195139) (lf 891806189405683720) (lf 3195139) (lf 3195139))) (node (node (lf 221207) (lf 6715299469142098378768) (lf 129755928920138) (lf 221207)) (node (lf 17248559289) (lf 8855446057362144362542) (lf 17248559289) (lf 17248559289)) (node (lf 1135039063399416036) (lf 15839518756) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 7231889365801174908940) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 846753702739410956) (lf 1106053)) (node (lf 1318945) (lf 864770297587662864) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 8855401025763917086774) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974385) (lf 122606687289382) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3416479) (lf 129752304910356) (lf 13624369291)) (node (lf 1053937981793255562) (lf 1116976278525018136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 925713) (lf 1117015866312949856) (lf 925713) (lf 925713)) (node (lf 66528306077785) (lf 122608700686404) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1243006692703223812) (lf 1116982328255512604) (lf 990883183661350950) (lf 1243006692703223812)) (node (lf 134153036513428) (lf 1134992876326191132) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029609626) (lf 115455096930312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 134153237332072) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 113263121031246) (lf 1098979471933505592) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 1080969471201902636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 909808494965243924) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 1098981670956531720) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3178841) (lf 990868890010189836) (lf 872488965)) (node (lf 12953329817) (lf 9150422809263519252496) (lf 12953329817) (lf 12953329817)) (node (lf 13490503876) (lf 9150548933142830039098) (lf 13490503876) (lf 13490503876)) (node (lf 16577880275) (lf 105014769811498) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771370446980) (lf 819744752043212816) (lf 129753780928548) (lf 85771370446980)) (node (lf 11142328850567594852366) (lf 8264979098121896673304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482323) (lf 9298167932724164952142) (lf 16443482323) (lf 16443482323)) (node (lf 8389615731) (lf 129757338976326) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220741) (lf 123156241842220) (lf 9002857878166480322602) (lf 1220741)) (node (lf 9076653869361651925158) (lf 8265006121918684200988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 134155384815624) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 801722100888010760) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 981897979403911246) (lf 129754989264956) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 1008923970718318636) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449927719) (lf 122606686879780) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 666609713080860684) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 8117315071340380995604) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 8265069165716397735952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 7896134310629814681664) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980549875) (lf 1004411580903374904) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222791) (lf 878307490654584856) (lf 1098986069003108388) (lf 11745222791)) (node (lf 1581201) (lf 1080973871933161496) (lf 1581201) (lf 1581201)) (node (lf 48934106587207) (lf 9150666047623862812768) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 115455096979538) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 1080959579020197934) (lf 1062957276144894002) (lf 14429905047)) (node (lf 16711622839) (lf 8855401011470265925660) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 882782499154460684) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 108856349065224) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730837) (lf 1135026965952036954) (lf 1098986069003272260) (lf 121508719730837)) (node (lf 1564859) (lf 900825490267832366) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 115461539381284) (lf 16040960235) (lf 16040960235)) (node (lf 3195187) (lf 129751767613452) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1188963496839159814) (lf 3539313) (lf 7231970434992514236436) (lf 1188963496839159814)) (node (lf 1507494) (lf 7084252369413516525592) (lf 1507494) (lf 1507494)) (node (lf 131405532717255) (lf 9298276011418640646208) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130803) (lf 1004411581708681284) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 1134996726496591896) (lf 765703202024013862) (lf 5570453523)) (node (lf 133603213598867) (lf 9150593950447406153752) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248956297302) (lf 6375637000) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141304224653533) (lf 14966128728) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828750302635278484) (lf 1008913531397734458) (lf 9002857885863061717048) (lf 828750302635278484)) (node (lf 32439015923739) (lf 109963377033260) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 122604942589964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1098971775351734280) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 7895891089861657165840) (lf 134156257230936) (lf 86441664369572614215221262)) (node (lf 614467) (lf 8264979114614571089974) (lf 614467) (lf 614467)) (node (lf 138554371817700) (lf 860280998456541222) (lf 138554371817700) (lf 138554371817700)) (node (lf 3506491) (lf 1062942979943383052) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 882782499758440460) (lf 1597573)) (node (lf 6509830173) (lf 981863889644126224) (lf 6509830173) (lf 6509830173)) (node (lf 127007486189767) (lf 7600923351756606799930) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194349) (lf 129755191230502) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946263563) (lf 3359103) (lf 1098959680724336660) (lf 1946263563)) (node (lf 24741897609229) (lf 7895990173451506008088) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618214931) (lf 1135043458961997944) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950943288) (lf 1098986069003329604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268876947) (lf 95662008287276) (lf 1099008062591500326) (lf 10268876947)) (node (lf 31339772796951) (lf 900819991501651996) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057755) (lf 6376062984) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 666609712007053320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 123158724870179) (lf 1099008063799459896) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 117661166649388) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 105013293285396) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 129755660206088) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3293529) (lf 1062970467734487052) (lf 1409392645)) (node (lf 15101075617) (lf 8265006115321614434320) (lf 15101075617) (lf 15101075617)) (node (lf 1646788) (lf 9150593969139103825978) (lf 1646788) (lf 1646788)) (node (lf 16309182643) (lf 1004410480989077554) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 109964250185744) (lf 990893079265738788) (lf 5301739535)) (node (lf 16040452267) (lf 900825488791437336) (lf 16040452267) (lf 16040452267)) (node (lf 16443400341) (lf 8855419057754612645974) (lf 16443400341) (lf 16443400341)) (node (lf 8255332411) (lf 111063492919370) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691175955) (lf 136350381572140) (lf 990885382684606506) (lf 3691175955)) (node (lf 1515577) (lf 927851484870721564) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 105012755988492) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 891794094777597960) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 1117005968225271886) (lf 9003002003250161090620) (lf 86322065875085)) (node (lf 139100906021021) (lf 1008926169741606956) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 105015708942372) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 666609716570521612) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 7231889370199221420052) (lf 4764852231)) (node (lf 30239724199943) (lf 8265105194513416765456) (lf 30239724199943) (lf 30239724199943)) (node (lf 614413) (lf 9150512907644345892928) (lf 614413) (lf 614413)) (node (lf 16980582645) (lf 1004423675531460664) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187857) (lf 927831143637172248) (lf 129756465610788) (lf 1187857)) (node (lf 1466419) (lf 8043708241229526974488) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 105012756471820) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 115461539561554) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143619751945) (lf 878307492667850806) (lf 1098976173398622258) (lf 18143619751945)) (node (lf 16711622839) (lf 8855446047466539712540) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471084095537184) (lf 909804096918732812) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018081) (lf 6979616776) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414157133615939732) (lf 1135030262339436640) (lf 1099008064604766276) (lf 8117414157133615939732)) (node (lf 11806208975238779568160) (lf 927851486078681134) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 6376063012) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 7231871351402665394188) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033271307) (lf 3309941) (lf 8117414150532183326740) (lf 5033271307)) (node (lf 58827026571307) (lf 8855139800492854706200) (lf 58827026571307) (lf 58827026571307)) (node (lf 999912930287337614) (lf 1117005970708299854) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 945863686705791044) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 9002812839971183280166) (lf 14161191059)) (node (lf 16443187379) (lf 9298275989428408090648) (lf 16443187379) (lf 16443187379)) (node (lf 51133398278219) (lf 105014769303560) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 134153237332056) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269787) (lf 927847087293972544) (lf 882806689014251576) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1135007169977434156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 1098955282677751820) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 1098976173398310920) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 9150269686876188377104) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 8043645207327418089526) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 860288695038050342) (lf 7584210991) (lf 7584210991)) (node (lf 3408193) (lf 9002812825677532119052) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 891789697939456012) (lf 1597575)) (node (lf 4362346513) (lf 1134986279256424464) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 9298023806540972556346) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679251) (lf 860290894329774122) (lf 7852679251) (lf 7852679251))) (node (node (lf 24740957888517) (lf 3506559) (lf 891803990382395428) (lf 24740957888517)) (node (lf 1351112876580225036) (lf 900819991233216536) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12470512453668770955282) (lf 9150548944137946316878) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283577) (lf 945864779774967878) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86321931657349) (lf 102259078152236) (lf 6936804527508742930474) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 900822190524940316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 12818645000) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 846753699786227720) (lf 2105567) (lf 2105567))) (node (node (lf 51129237069845) (lf 131954818023459) (lf 1062957276815982652) (lf 51129237069845)) (node (lf 68723570860061) (lf 136352864600108) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 81370840555540) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 6980042760) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 828743699055018004) (lf 4630683653)) (node (lf 319523) (lf 963880281084444688) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 9298276008120105762874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681444) (lf 105015306551346) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301723143) (lf 1080953530431176720) (lf 103359999082532) (lf 5301723143)) (node (lf 131403384971431) (lf 8265006119719660945432) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443285653) (lf 9298167937122211463254) (lf 16443285653) (lf 16443285653)) (node (lf 16980599027) (lf 111063493050442) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893331) (lf 837765199141748782) (lf 1062970469747753002) (lf 10268893331)) (node (lf 66524816023577) (lf 1117002669220626460) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232520860) (lf 1004393985764278284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 81370839941128) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730843) (lf 1008923977362178134) (lf 891820484265033796) (lf 121508719730843)) (node (lf 16980091037) (lf 1135030259721961516) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642341) (lf 107764957872164) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457325) (lf 747674506507878412) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 6936804515414115024916) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 8265123208911926280208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 761925) (lf 9150548936441364922432) (lf 761925) (lf 761925)) (node (lf 16980549861) (lf 882810542942093372) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715085) (lf 1008889885857439768) (lf 134148203937828) (lf 10805715085)) (node (lf 11289920813158002606098) (lf 8265105198911463276568) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 999917328870719638) (lf 122609640030271) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227422780) (lf 1098993770618060882) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 48932092846089) (lf 1135007172595253302) (lf 7231970454783723536440) (lf 48932092846089)) (node (lf 1515673) (lf 9298239962830412316700) (lf 1515673) (lf 1515673)) (node (lf 1153045214564941984) (lf 1004418175020449804) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248821441) (lf 129753512460296) (lf 17248821441) (lf 17248821441))) (node (node (lf 270363) (lf 1135043456478969976) (lf 129755660484678) (lf 270363)) (node (lf 11806492703664705568800) (lf 1135017068938100782) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 122610311200804) (lf 15772246187) (lf 15772246187)) (node (lf 3522871) (lf 1062940780920094732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 80396297311661228071944203) (lf 3424633) (lf 882786896731209748) (lf 80396297311661228071944203)) (node (lf 90068884478223274941366282) (lf 837753097467297816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 794703) (lf 1080981571735781462) (lf 794703) (lf 794703)) (node (lf 16577650871) (lf 107764958036036) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 109964250284060) (lf 7748479278952925855782) (lf 14161240211)) (node (lf 12685090965) (lf 864776894657429532) (lf 12685090965) (lf 12685090965)) (node (lf 104576584825608357357895706) (lf 122608163454984) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131196) (lf 122610311299164) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959644171) (lf 1008911880586788928) (lf 1062958376059191352) (lf 3959644171)) (node (lf 138001394393267) (lf 1008908577555300396) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 1004393986301149204) (lf 1892547) (lf 1892547)) (node (lf 3522827) (lf 990893079265738760) (lf 3522827) (lf 3522827))) (node (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 15369576645) (lf 927851486615552054) (lf 15369576645) (lf 15369576645)) (node (lf 16175194343) (lf 882796792805621798) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 8117396131735627300876) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p32683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14d490442c387a60b0a23ec55108f90a2e123828a851f091c147428d848e0a32202c3f3080914262a6850888a30fdc228444b87ee112a224c3f7089111de2a8847688eb154423a447b8aa211ea197c3d1065d0cce1e88332866b0f4419a4391879e0e421c5c3cf07150e261e7838884d709141354291848e0a42901c089240512ae1fc84aa88530fd421444e58a9e1392271c54f09c513862a784e0865b0f44196433187a20cc2178c24905e10a4e123829288570fd4215442787ea109a211c3f5084510961fa8424889b0fdc226444f87ee113a26ec54f09b9137e2a784de87d30f341f445118a9a1442286c54d0a19142e2a6850a8a1f1534287520187ee48022adc54b0ab515662a585588abf152c2af52c587ea4b12949c247252548c62a79230a4730f4491c52dd85be49b408852db90961e3e440878ea5b3048c0b6479f8f3e07ba96bc03f07f94b5607592b29057213c41547db91021f6a969c05b04194b4632183fd101221da967c0e925654b360d18fdea5970ad4044828ea5931e2443b52c78bc617942c652c580c616ec21540cf84921b1435f82f08197033c065802a87fb0fac1fe52c38a861d2c2ab455d8a6e1572960c6c30a6a1c0295fc215072e05e40d752bd835e1e6e400879aa55b088c95652bb8d8a0e2a826d04d2202068c7ed52b98bfe17f42c652b787a2050c1964f3d909621fe440887e9e4b4adc79281a703523c5a792cf3d03463c9295bcf331e3e06947c452b585660a32959c3eb007e043c93c83fca5630fe41f984c6a09f413c5998b27072a2c32957c54f0cf6106c27152ad8a861d2c2ab924707b94a961fb85df0b19413e9528b91072e2e0a7eed04f1fba068c881438d879e0e32955c1f1255307ec0b5523da47a08940fd81d6a54f16e42da873485bf090c16f52a587360e8460e52a38d8a0e32920c74f24814a863a983e8a53f16ac02985c5253b01b494dc8630ef721143bd5299879a08bc1dd83e8a52f02d4158438f879e0e3a94ac3cf0d8a0e3a949c5df01220a42948c5930b894a3e30486050b194a361208075050115863ad8560a5174a2c9468a3f013a2e5a946c4eb167e02845cf528b93d60274541528989d613a46475287a50e057c0ad8fb2a50f3ff40ac8fb6a50b164c1fe52838e461c643545281828a138293fc24100fa0a02404c845101149f60f881fb02e549ee075803d246648ac0874789908a1e2293cc80b0f171fcc3c552778ae615d436844798a96032423c5275879a1d7c11b83e8a4e71d7c2af52718bee0f2c05a82aea4df1cfc1ed526d8f9a1e0a932c75f24c949ae0af815b20c149a60ad810ea4cf01f413f47cd910e1f32932c54b046e1582931c22d23af03240704175a19a16648eb417182e207cc0ba5261820212aa18fc3c9063d497e3b78804a48b0f14922525d810e112a92dc18b030e112a92cc54f0be200ac0c2820ca4af1fd43e0c8990f8149560fb820901c11e5e4478796a4a71b0435f858c8163175c30640ad815a00440585251810e1132927c17b09fd48662a880d324314936043844ea4971b1c253850ca493174c2f552478ffa2136427884ca48b088c1ef4353828608bc1a98172a4871af40c08376a48317f439a523b8a9614e42ae52378a9a0f3c3678734a45f011c20241dd8caa1c020edc1db03e20772128c59504a14876127918780d61dde3d4876f91121dda3b2d2411efa42d411e91870b1e09447be9173230e1d948c083ef0b1e1eb43b7880907f9217e40183fc8ed320143b4885f24391aae36287348d4f1aac38d86a6a31f07440575187806642d23b2c76507d6461a3b2c765230f49048b95067847a09423b2c76508be46223b2d23b231e48dc7be9243100a1da43bb88030eca207492284f50a0248bc8c390670c3e127c00484611ffa010c0e680a901ae01aa922d2370aee15cc22752438b1e0ff291bcf7d0b1e021c7fe802f248245cc1f583fd1efa021c7fe802f0122448c91b858f10121dbc3d6824f216949062cf918ca47f1bec2f64253847a0a54129523d844a05ba91dc59d23191dae3b588750c8948e633f814f066148de14b90b4a46b03ac08852338b32094a918c67f029e1382917c4f50a02461c1f8861f01d6127a916c11124571eac3c3c8670f0d48a60f7883d111e1e7a913c0450809489609a866902ce1a6c441c791109e220a911c6c30a1948862a58560a43f0fdc2ef8091089948762b585c4a4371b341c547e5810a0acc14740f181e603c410640058b5a00142e287b18fca1ec290cc60b08f11c1e2a8860b08f91c1638287190e0d485e030802aa42b154423c480f8f6a21144074813910e204a406c7651019001600280010b5a0972909c80d0fcb221c42e47b7910e1eda3b9c7730fc9207e3b5881ea42316ac208520f8ed2217a3e9c76b0fa51ece44487b2a41b221c3d847b990f61ee2905c5ad0b8917c60a4814d005517b62f885730bd905060a58147005504fe0a0813f00554826361818b0a1907b60f681e90d6a0de436f92078fce226444543dd878a0f72902c09901b5480e12282bd051548060c3818b089d47fe0fa81fd03b1093e11e824e85db09142be82ed04d547f6390871903120e328fdcc8d091a29128fcc48b090231ca8fbc05b00be08327d7d1f723f200bc0198faea3f347dc79580391e2d47de0188037007a3c628fac22307b5) (ReplayFast.packedGroup 6 0x1af498a53b7891a4b2a9dac5350aa2482496084b703b549a636283b724d14b2e29d82d10592299463392cb2767120c65652cb8a762fa405a821f177a1d3c300861b0bc602749d993b1186e1b14934c189252a4b2c934828ea76309cc1ca93b0a7670e4c1db8c3704e64ec614f87bb0f7e1f043fd82af0e160f729d7cc8f148e121c63b53ad88fe123451e53aba75629942458a66a75712342478ccea7531fd41ef52cb83fa4b2c1c7538f82f21af428c812786f24e3c0d84117822e049c01553a7894213829d2c05104bd4e8e35986dea743053c27141ed84e607b29cfc4a10e4614329cec3f907ee142a9cdc18903ad4e66336831ea72f1c6438e93958a1e4e4e0fe921498671ad43598c32a7231e6c0d8538f8f321fba933c0510b5a499a9c6c1fd0a1d4e2e2509230a713089c8eb5387a01a03647c4533f84564cfa9c2c22b0ab54d5e1e79356a70708d42ad538187424d9a9bfc78f0ff20f7a9bec5df24294dee11a8560a6f31d3c2ac53778eb615629bac41908ed4dce0a1816ea6e308d49a2536f85a617b29b6c82910954dae20c847aa6d31fcc27f536787ba06c49b2c7990ff94cae99583fc8c6318c43405259814a49629b1c185030e00aa9b0c13302cd4d7e0c49294a6bb061408d81d68e071c6c3918702a6b74b0425b81d6a6b319dc39a53578d920e349aac6310e694d4e2fd82aea6a317149a7d20f0f514d36366838ea6971b0c2968702a6931d8c9a3c7a7049d4d163a8855ca68705e41cb81b0a61f0e94987531d873e4c729a0c1790d6a0de299fc75b0abd4cf62ea828ca6771d6c91d53398e7e4cde1ee93358dbe4cce43387f6a663047c08a802aa65f09cc1bc453b8ea214ea996c12302e14cae3d7880aa653080c0b553278d7a10ec27f532587b61e440b353238d9e1442990c4a10a214c7e336813d09a94c760bc8525042e21243cb809b03614c6e0a18330a633010c05442ef8d9206341778390a60b1cec293817b0d6610ec36f930509fd1e7e3cb879e8f371e6c44a531783021af41bc52f58f821f9c97a82aea62b060427f5313882e1632988c13502cd4c3e39f83dca61b062c287530b8b7610a2984c1fd01c14c1e11585390ab54c163f98892a607089409181d4a5bf21a43e087e725be0aba0f6c6b50dbe07b444587c1055d4c060ca86cf0a1d4bfe20a8476a5fb105423d872b09c54bee10a92f98e920f7297bc23524414bd63878378a5e71e043fe453b8a764b82150c3dd05424bc63df87faa5df1d2c1ee52ed82f206c2975c087015d4ba6361850ea5cf1c241ee486f8ffe21ba972c2350abd4b8e11a855ca5c308ac2af47918f221ff296fc1e906f14b66118855ea56b17ec1585297903e201a942c6b309f949ee43386dea4e708c4910526f811249a60489214a4cf1db43ce524f83de215a920c60108f548ce2cb92d0a44b12c4918521d844a4b62908c6010c35481620a84e290db1acc43651f58e7a22862928556913f219c371485f8b2e217a44ec0332439226e2759224913300c49344897842648122aec54b0ab9223e01a92848d831b04920488d848a4ad2444c3cb252d221e2a5927291030f14937487b847a49ea43ac5cd24cd21b62a2924e909f0fb49084845807a48ca129c59904a5094611e8250907f19c435041dd8e9a07723f2c2470fc9092e11e824a87bf0f141ef42af87960aba140c24105010a0e120828284ff090413f443f87de10fa206c3ed0819104e1f6841286430f24190425f847e097a12dc23f04b5097611f825c85630f2c15842ab87960aaa191c3c906450dd61e38374855b0f2c156424d847a0932170c24305c10b7612182dc90030f148fa43db878a0f6a1ecc3c507b10f5e1e283d6893b0fc424e440f87da103a208c3ed082112661f8849889370fc424d44fb8a8a13ea27fc54509fd01fe400807e8fff20043ff47df90021f7a3e5c8010f9507be42781ee8f33213c3cc4815909e205240bc84f102d1fce427883e8f03213c3c04791909e1e42006c7f300191ebe3f987ae8efb1fcc3be47d78fe61f5a3b6c8450ed920de422883690432114410486b90da21aa3e3c86d0f8d1efe43687be905322044144867911e223241ec88f10791fa644787e88f7b223c3de48539132214a3b8c8990ee120ee44c883a904b226441247e791321f9a3ecc8990fb1216e4338874906b219c41a47f190ce1fc23f1c8670fc5210e43d8842903721ec40d4831911220c240cc88910311f8644487e08f47221c3d14183910e060a3b1c8870ec52076443881c8e2f228438b485991361c5a42bc89f0e2d215644e871690a7225c38b456f90ae15ba3d2c8550add1e8e429856e8f43216c2b7479d90b215ba0f7c7a503dd1e4e3d181ee8eff1e840f747718f3a07ba0c1c793030501fe3bf807e801b1dc4006476d8eda00323b3c76700191d8e3b1800c86e70f1c1b94377878e0dda1bcc3c706f113f62a284fc89a7151c26944d58a8e1352236c54908d9127e1f8849e8aaf150c2ab52cb848e4b2a961c22325854aee1e792baa447153491145618a961582950c3cd25414a062a79280a54b091c95252a3879e4a8a94cc35b253149163a59244a4ff173493f525b87ee496a92ec3f724b9498631b9260a49b0fdc926523b845648ea921c3c7248549461fb9250a45f0fcc917522787e6489a925c54d2495486e1e7921aa413)) (q (ReplayFast.packedGroup 6 0x25c0884dfd8eda1eb26fbc2090e6637cc23d872103ee37dc022840124aa48846fdd3ad18e6120c5214df7880a10d46f9c3d107a636b62dd806304d535f66be8dad1dee1a447754dad8d2a1a4c7874d7d9ca639643478e5a9a7b15ec00c826a97fb174c926404d8e5207fc0268d7d17fa38446d68dfd08c6115470b8d3d1c0a021c2e9844f096a14326f7c019015136b65fe845f1c2133ce3d7906697fb2ff46fe804d1afa11842298d3d1c0a336e02181cd25d52ff602684bb1af92f560af806c978f4cac12747dd8b56103213cc50124990136a1f87dd0f4e1f343d5885b1b5a00f43d687890222043c5e3804d04f2386a026c04d042a50d43228643074a1cfc19f8dfb07b637dc3fc82f30fb637cc9ed82de84f336b401e943f04f238443ee87ad0f12043c08887a70f9a0134706815d1bee0c0417b8dfb1be60e5c1708625095e38225e3cdad04f238442cd85991bfa12e470d498b8df607441e042799b5a00f413c8e1b0b32419c13c8e1b286a36b42cc943f007a1eb43d5878910b6262a13cd43f1b5a00f467987dd0f5a1e24088810f034e056413c47dd9b5a00f43ee8dad0b2a38523eed0671b5909e66fd83011bed01366d68e150b2a0134a18803d287e093c3d6878904f237ec3ee8e1b060237dca20810e9317044432286d31315250e34786428fbb50d46d68e150b2a0134a18803d049e1eac42d86430d1e3832345c199286d09e602683cf079a2de46d68e150b2a0134a18803d049e1eb43c4943f022209e470d8dad1c2a16540269431007a093c3d6839f0fb909e61c98dad1c2a16540269431007a093c3d5885b0f5a1e2408283cf079a18eca1a830f287a382491a864502af0e7c5bc413987a20f4c1e68bc7067a2a4a026ce15079e1c8439783d3079a50aca178dfb1bde01346be82ff060a37dc70d86a30d2230741398bd2809b50fc6d6803d285e37bca158dfb1c2a165411e8cdb07860f4c1e68cf320ce1e9c3e6826f06020bcc70d8df3286a0b8416f836f06e209e4139827b12860d7c1b087a30ec62a4c5e985a70b52013409c81570d16493a4c5c199079e0f340d383c11bf51f763c48dad007a50fc088810f042208f466d83cf07860f441e983cd0cba198c637898b183e2ff45ea93db02f204cc3ee81ef017a02e43b6544182ba3832a1ac621286a37caa1fc0eb01d238246f9943d879e0f44a1dc1010c6e0bc2a1cc5d30bcd50de36983c0a86b0f3c1e8861d0c3e0bc40808e08a86335f470b943105f237cc1828e1b0c4236b42cc83cf079a50dca1a94291bde0a5c69e81cb07821b4ca19d43320cd50d6a1b9431060a386c6d68599049e1eac42d82f91be618841e783cd0c8a1b4c09683c0a86336b41e783d11bf650aca188df305ea0bf407a8df71c360bc42cc861d286e093c3d5885b286a190aa1bcdad006633caa1ac6931c1950ce3b587aaa86337eca18942b9b5a0a54a155431879e0f345bc8dfb06d650aaa17d4291c2d2fee635833d17f51f2e3e58716a85b0f3c1e9942496eb2e4419c8b74a857385c6f79429879e0f4c99e52c9a592043aa13c10f2592190aa12c0850515508e087922b04a150862d580530825507e01e941d821e48ac83352918b564a42a0dc62501de1272a0cc15d021d505e42d87aa86c70d8c094816ea7d313ac9f45415878e1ad442954138fb21fd29aad35518e6122452153558922121451e46358c6a4d52a08c6b50dbd503e01e824aa81b026c10981b0a817168491354098e36138aa03c1f5242950160fd8510a80705140b65401806616649ffc06d0eee419a90bc20d01f6485a9fec40708614fee0ca86cf0a194fe63a686550d494fde3ab86a4a7eb030c062802aa7e714e43ab92e0a5e74bcc1ef488782f21ad41bb4237846e221a9f8c75724414fbe336813d06414fb61d3827326814fae29281b0a7d304d433484d2a7cf0b5c9f2c63b061d4f8e2cd83fc8fbf1f7c42853e189da13a466153df890a2cf29eec4ed09ce13745644aad82f62ab29c7c217271d4f6e19e81330cd60c829ecd3d9232a1a4c8f953d98d1e1a548cb53d7959a4a269448c7c9f6f069c0d48fb6a7ab053c27253d3843a059a9e8d3cf190213b456453cf89ce13a456840ff8cd21a6207dc0ff01f608325aac5210a4614545aa53cd894213729d9c1890766074a517d3b3145e29929d9c48d27654f2e39f86b30a364cda9e4c3cf031208329e3c52f0abd4dae068860126d54bbe0c4838e944b14ec51292ef27554f16114835925414d7e13082c2a5df289429d935f199e2f049e280c9058e0b3c5f5938918d60254051822326fa49a461d8273072a4bc4977535f858e122c29d93c7019228949c4809501460b3c9af926926fb0a3c301937ca78f14ec9e38cad890232b29e3c48b278b14ec51293c3999e11fc65853c18c16034c23d5399827a4e629dfc39504e64c5a9dec379276e0f729ddc223277309cc1ca86bd03024bbc1bc93b78fd21fda9dac0850f7d4bc6978829ea6bf319c6678bbd17d21eec61b47bf8baa0a3a3ddc5f7072a09cc14f87bb0f7e1f043fd82af03c64be2512c2d314494b2e92b82aea4d30edc9af4a6184464bba512d2cb276e2894517c47f14a5289696582d1276e28e4164874f0c02186c3008223144a28743a785e324d228bc139839525de1ff43fb87f30f7a0a7c04a846308ae0efc9da8a61262b) (ReplayFast.packedGroup 6 0x1f440968dbb06d636dc1818729079e1c840fb84b11bb61c042af8b290a4630e23e8c6d70962376a3dcc36b0c420b843ea87d10f9a20843dc88710c8a1b4c36b8de31bb6073457e927f1b922ff427a8501093e373a03ccdbb1b6604141878079033200fc07481110f061e1c3e68807285a36c41b582e10aca0ff23ebc2e10fae1e825f8c7450d3222143ff83de97db1d141ef40799b7650b46d8836b00f2198c57ec3cf079a2bf459483a316392bf61e783cd07420e9c60f4079879e0f3457e8b790cc601561d28b84801b159c6d98dbf027236dc69b83cf079a0bfc1808d791bd203a401f862100aa21dc3c48111033200341e040558b2e0f3c1e686450da60f040e89416801b37a43108597007e03a41c983eb1a6e336402583c30da61914a16887110ee21e46d887cd0f120b7c1708111021e04cc1b78211001a1dc43ca845f0361003611f807900aa003209ccdb300960c5469b872903fe38e42b285971bc637a45f8813917da35e425b8dcf097a03bc6ed850d05be2ff43ea8dc9104213dc24f4bed81d200fc087926d05bd04e6a348db100960c541e783d1079a054c19f813917da09cc5b64bf1a8d236c41e783cd17e20dac6dd86f707820c140cc8d7901d200fc96e4bf1879e0f4432e8bf09c7336cc71c8d7900960c54a1b8de91dae51fc6e74ed78c42012c18a80ef1dad51fe6f483370e4207dc1e8872f0962376c2af8dd50d4a1a4c2aa8c109daf0b7c3e688711dad50de25e941788be376a76bc6430d26375271ccdb301d2505c9594567879e0f4471c85671b7e34dc76b8de905fa18b417d82f100260084a3f80a70096035ca1b8ceca8ff378c2ce81f703fe075c37a85ef0ba651faa3ed42d1b613b5e71c943d1b9e187c2b38d371b7e3b5ca228d79079e0f44178801301c6008401f947f1bc62ff427a849f10461e2ca3e547f88a63722a3ec111033202ba76bd43d1b9e187c1f585831dae36c46f1947f29021914438881d093e13d49268dc90b9a51f2a41c7630f0551fe6f1943d28a635e42c18dcf0c3e0faca3f864529031b4ca36547f90e2010c76b8db10e5207fca3e85cd1b92021c5fe850d039a02baa3ec04b047e1e8c2d68de09dbf483412e45678ace16442cb8e8a8acf38e4a1e83cf07a236fc2c98f0f0c5a0bc417e80e31b9e35e401f85650ace012c11f82f71a6e378c6db94691b623b7c3c1881d093e13d45fe8dc900fa1d8c0288cec9dbf505c0874e399c72166c2cc8d4d1d2a3a4417b82fb05fa51a47258e5f1b12388c01e8edf052a503c3d68789021e057473f547b802600840555479803202aaa3bc199015951d694b849c9dbf038c76f54738026008405754718df617baa1bc051289d38e671c943684fb096413e87a2a8df33cc43c546d8aea160c2f74ed7879e0f4c76b546b80a201b2a24c6910c8538e69d68d4d1c720944126803d1b1250b417c94489c7334043d4920f0f5a1dec02585ad07a60f3402880331c7151a61e783d30baa3b5a761c5ab00a63b0aa2fc05328bd519e1e983cd05a95196035929b0b85518e6a682971c45518634a85c4a8bf11ac208545d8b56170aa2dc03d285633a2a2cc0eb021d515e0e580aea8ab2fcc19e8c4a9dbf03ac1e783d1287a0bc43168edea8a703a40758db3287a373aa28c07500ee388c6fb8e70a89f00d41fe925f00d5512e19e833f16d937ce2bd85ee9a7b0f3c1e883d3009b0a3469e828a8097012c0268dc59b8a16542c98dbe9b8b3a2c2cd8de0809b012c0268dc51be650dea188e8a9d5b1f6c3bf4e6d8af6179a6f9c04d009637147568df3286237126f9c04b28961ea4907804d1be6012c73685ab286e1712a26c5710af617aaa1bd43700993ab6026804b1b8a3ab4a18804b1d2a198c0268df3009639b42d5944b0f52483c2e1860f0bd9512ea239066a893388c14a8e5ea88f00cc6805445879e0f4407a82f09107220c0b14dc59b7e37146f054438dae1912751c5d324a137166f98dc519da16ac02983eb111e200c4068411100a483c405877d006a3a8aa1ac041286a419aa20c05300d950fe01e815927fd50de348826d1c9550d63d4920f252150c6020942fa656419aa0bc15919d94eb6020932b04a13ab67568f089daf02141494ead9a4a37cc7568de30b56014c01982510f4e1eb43d4880d0ef6483c761c84f1d4701ac24485c29c7301ac2e180d70c1e0b526fbc3cf07a632062ef80910525012e6fb83ff009a37cc6fb858f0b42167c1e983d10ae209ac1e78573003215d400d82f11a4a012c6408eeb1d460f3c1e982931c5237540198ef7048216ac1f68e3904a21e9c40687a3109e1734234844d1d8538e63108e3e990334946f9872f040a138c71c93ad190138569a785c299031c8439786a11902133ca0b8de11dae390c01984b51b3a056c70a54179e2216ac2e2886110b6505c7068db2a82f16ac2e28eb190ca1ebc755c03304a138e67558dc51c723ac401986210d1e190ca0b8250a85700cc0188d78a8471e9c83353a98fb24ea26fbcdf7009938362c88e0ca75b09b46be4413882615ac24e53518b2a4d441284e5b89d2331a532c4eb09da295a52dca5b13ee13a45324e598eee093a70dc5910d1e4a7a70bc549018207ba70ac0e900da1de43c3810e93cf279c19d89e89c2303a4a114e0d8c42250a704c15b15a138162cc8f0e812f1e9c3d687630f12))) (q (q (ReplayFast.packedGroup 6 0x15347b7843b1ec13dbe2a585511edd3d6e797871f0a961cb42a88f5a9ee31cc438f854b0c363dc423f848115d93dc62a5855115b202fe2458ada817702ec05f87629eb71a847ad843b1edf2b642738adc9eb7152c2a68ae71e5e1c7c3968eef0d423d6a7b4d3330db53d9e2a7854d1a253d865738f5b89ce2baa539ca750a2a29ca7abc6630e013d5628e8ae69ea30cc419982e704d216327a7c0c126a53d1e93c810a9e7f20c44024f2f9e5e0b4c79b4f3b818217ec9654f0d94ca3c3279bc54b0a9e154479b8a5708fe292a79bc48d0a96153c2a8848319353cbe797854b0a9e154479b8f398902326a79bc48b1e5f152c2a78551197a11fc64e4e598e920f626a9ce5900e134fe094816c9a531a0c2a5854f09da4a22689c3f924c133ce6a992c51a7d29962a6855114b7174c22448918d9e06541c7487b874a0e7c55447d58e7e1acc99b47a180c64c2a355c3b5254516be9ef8b3683431d54354413b8e9e1aaa04bc1f12611015e02b813b012e06847ac456d94ca296a0d0c1a110ee187c7a98f57080716444a141a1808e3cac201802d0f12525c91a8f4b034a51c47aa4057805a15b409d85990f42523411e861f07e216bc422887b0f4e1eb43d5881d0f12216c24f849d246a19143218545026a06840cd81a50e721acc44d86690dbe224444988290fe6135427f80770eda015c68981ee8b5f16bc016856d027616643d0948d012e187c201801119e616643d688770c8a1b4c2f78d29293a3e323c6c23527e116be016856d027616643d080970c3e100c02380110b5e0a5c3c687d50c8621dc679c789014248d23eac599291a187c24a84c511361eb43ea88770c8a1b4c67985ef05c234a4796c369052133ce7b88f7529363d8244dc7891042043c275849c8f1b3dcc7b5829106d20b843e688710c8a1b4c2f78fa08b5f00b42cc948d047a187c422887b0f4e1eb43d5920d0f9a20743c4885b093e127491a86450c86151409a81a103361acc39c866909d63dcc17082df078e0cf40b3878d0fb21f9c412877110a64fbc9a084d5054a16bc02c825c8f4304ec2cc80970c3e100c023802d00221e8412787ab10b6190c79d868f1e7d1e8614b8f411e5a17ac164828e8adb025c09d8011008e03ac0778f2f0f42166430f8403005a15b412747a185360a5c799949d1e5915b62cc87ab10b6191436985ef1e81025e09d80471e9e025c07584571e71025e09d8f4f0c3e1004023802d001e025c7958f39047a166403b87a10f4e15b23d0c57b0b960fc440e87a30ec61274266840b1e6d15b61278f41052e1754796409782763d3c04b84571ea1025e09d8599012e090c2e5861f005a0fc42b6884510f61e9c3d687ab0f9a20743d1878910b60b7c24e92350c8a190c19e8f4703421ce42d5889a8adb00b409d8599012e0a5c2b68fa128de38347d4456d82763d3c2ea84571ed1025e679856d0b323dbc2e5861f005a0fc441188790f4212743218f470816025c8334f478802003c2bd84cd08523e5c2ea8f67052e3e54275887a99e700b42b6859919e515b62bd861f005a3d1c2b688230f16525c7ad456d8802003c24e856d1ea53dbe11e82411eb217547a24f5b9e960bcc0878f5b1e913d3e2e98f4f1eb13d6e0ae8f529e9f011c2e98f4f01d63d027a7c599001e00b4200861f0ba6177c694823d0b960fc43d387a3103a15ec24e84cd08523db47cb807508161d8a694c24f0c470a5c7b6456d899a133c2148f4e82773eb422b8f991eb608f40238f4301d634a46968403005a00441f884950ba6113c27a8fa70f6e207424f8cd9093615b42b28f77291a3e3ca4f94a71ede01d4946827f0ec602f409d8fab291e1eb43c481110342066c0f787ef0c453e9e7ad80471e8603ac201802d0f4e1e0c08881a51f4e522412546238c4618941bb54a7852e3eb47b785d52939523614d948c9e6f10a479b54a58eaa1a84a51c72b0c35528614d824ea93f1754a4d93fb052152761bd8290a9371beca4a54998d1e13baa4bc1a3246952562ea85eea92717542f5549185661efaa44c297291217547b7548f8b2a093aa46c1a3245a093aa45c5d30899522614d85ef0df63e3aa43c5df089d4d3e9a7824ea90b16b4028825ca90316ac0298410a8bf16aca2f547f8b5a4e92a3ec5ab0b8951a633086fea86f023c048838ea7ab19fc9ea5417807200cc7904ddb81de0b846ed824ea75b376c8335367873e1912345c68b25bb0034936ced70b3601048334ed78b3601049954afd8e8a0f6c03c869893170f3c1e6898a8d1700342b3804b1c6a35346c48afd062a392c76b80e906023a54310868a9daf362472f8ed71d2251a47118295281d3b5e71a8d8901d200f43d68789021e39fc0ad8d0095fb03a401e8e391d2a39fc76b8e5f24da2bf4125526d81d21e9c3d687cd0f120b7c0888625034e39dc2578e849daf00f40748e391d2a371483387ad0f12043c0ae83011c9538e62cc862120ce0b7c6edc7cd0f4d1a2e01e85990d16419a6e7c7710fe90b6e10a936684b70b6c12d468b879e0f343d687ab0f12216c088868b0c8936de2cd93ac9b671bdc3dc4cd981de33626d8c59b0082093a66cc625093d2bf614a942d1c451f460ad806c8017002c17047b98b3a04e62e985ee80f31ffc442400d8ace36fc69b8139001a36cc03c8d7928fa36dc1818de90b2e36ec3dc80ef1b9e) (ReplayFast.packedGroup 6 0x15347418e0b020a3414219816d02b62b245658acd099e4f3c73d8655095e2b4c28b8e889c234ff42284e0b9d061144203856f096e39ec26784bd1d1210cc2a5854f0aaa31f2703c03d245a419a701c37b066137c607f8daf904a21f267ac08505660a2a539c15b14e533ce32a86a088a31144438c54f0aa236ba228c59510e215bc2288dc7096a50c4705445190e2125c6798cf50066165411e816f07e238446d0861f1be2380c2288d078f46508a228c5cb08a2341c74e4df19c22368430f83f110e215bc24b8cf30086165411e8cf502de1c9c38f854f0a9a15449628e1917fa381c70a87a30b9617346f880850522389c3d68809111e382c25d859f0bde02bc1db87009c4f3aac67a4e1599ea00cc2ca94229c2321c42a785510f9e3aba705c54f0aa23a3a438ce5b19ea00cc2ca815b1c2221c47b38dc701d65072700ce1520cd37e601e948c9a771bdc2f44d3583964c62683c5cd0fca389a666c03d20cd250e075941884871f3412187a305c2172c79648718a9e15446fc416f8b5616b40b78e5a89ef158ca17416f8b5616b44388da102de3a944a18d3a82df13dc2d585ad10e23684347872d0e3e1a840b7856f025212ec683416f89ee16ac2d688711b421a3c396871f0d4205bc666835f095a341e2a68aeb0a962bbc28a8f94999b16ac2d688711b421a3c2b1856b0c8621dc3c48dc701d6226467a44f79a0e16b42d58d351b8e1cb438f88710d423684347816f0e4e153424b856f19e634ec17f812d12863a9425d8f5b1f2a1c0475484f716a6149c66649438d1e158c2b589429a6b16ac2d688711b421a3c2b1856b1a0e15bc69d84b51c01341e2d585ad1a0d21c62d585ad10e2382c6838d349c1721c47058d3a9c631dbc3c24e0b8b5a16ac67a85630066419c3d687890ef601b40048d35007a043a683c15b19e921c67528563286234ea0b7c5ad0b56382c6e38d9502de34ec2b7849719e6158c2b594311d4a3d6c75484bf1b42341c4388879103a1ebc8338003093e13dc25d8f949c1705bc69d856f0b5a16ac6ca8e5b0d2a158c2b584b7096a3684700cea512870104968416f8b5a16ac6ca8e5b0d2a1cb438f86a9040e153c0fc854d0aa204140ae816f11da250c07580e91b8e49846fcce3b258a37d24a1c20703f204140b785ab0b5a396c6ca815d0e5a1c7c35486950a962bbc2a78ae30a9a2bac2b1856b0aa24acc7528f610a2a3aa47ca925d097233cc6d080372592250a6e3c54f0aa2382c9628ea09a0f158c2b5944899eb153c2a88d07258a33d26cac54f0aa2393c9628df899e7153c2a88cf29b2300640574d8d85ea15ba69dc54f0aa2371a3e7c56f092e15343e78d3b17fa12fc25e8dcd1b8611646ef4d81810a0a3a65cc2fd0add20462ea87e48fa71df440847cf8cba363465c856f1a4612fc2ca84b71d4a39ec70083031c9a0bf471b862501de0c5416f87cf0fa61ecc3d5825f0002419a6a8c03300a24ffa65cc56f096e363465c84bf1cf532e62a8854f258a36346c0856f092e354425f8e4d097e39bc2a68bfd1cea348c25e8e8909ee3a0c2a7854d0d2a133c65c4d8d9b6e348a6c0c3030add34d625f856f892e348c69a8d7b1b4a15bc2ca8d812862362a6c0c54d17fa12e4718463f8b3e489a2b7cdab1b2a153424b8d351b4a2ff46c883ef1a4635ec2ca823d1b1a49e46c5859f008a36043d2856f241e216c6cc868f0b8218fc30786d30bd936062a684971a6a36945fe8d910b9617346c08085051e17ac16680aaa4f315345fe8fab88a63642228c54d0aa2021c2284f5b8a9a154492e4d958a9e153430f86211b0736546898d829e2b02140574d51897e354276ec12d015938c66cd84551b211f5e07786250fad379e16985e8892f125c5328e311bcd391630f86429c63125c6918fab1b4a39147188f5b1db939162a785510b5a16ac7574e318a9a154411e85951c6239142e584489c633dbc71880390b2a4d1a722c3f10f46189430f8e4505fa3c5244ec051113948d616a826d058538c614b8e309f57299424b4fa79d822012757ceaf258a386277fc56b0c85125e24b8eff0976118422b8e749b8f16b42d58daf9b5e4b146e34f9784461d2c1ef924725853bfe22b8d90892f125c77f4d8d8a9e15442d685ab1afe4b146c64eb3967e1464647449788c6125a754c54f0aa216b42d58e07258a3a72752c54f0aa216b42d58e8f9c024b147374e5b8a9e154470792c51d4938762198c849b43153c2a88e1d258a3aca24bcda11d7a01dc7cb8e8f1a463c1c2c8871f0e5a12d476a86a11dd21a3c7ca83ef0a96153c2a685511f4e133c75492c51c26347411f80510b8a217443187630ef6125c72d806c9f4f153c2a68551197210ec64f4f97805e34727cac54f0aa216b42d58e13258a3aa27b9c6f71ccd3cbe2ea85e89e1b00e41274da19b423bfe6cd845d1b21336627b8cd89d83483c2e04da1897e368475e8e8f88b63a226d0c4bf08ba119473a4d6f80b216c42084d239a463a3c78684531d81348e6918d6f08ae3dca691c54d0aa2497476084551dfe36846914eef89da327a6d0cf2f09763bbc0ad8da09ee73c347604df38ae237ca7b8c3e107813d6e2a7854d0aa2112c22480210b0612aa797cf2f1eb604a46d04f6f8a9a154404885df08a13d6e0828f2f040e07e40b64f2f9dde3cbc7b88a651d823d6c32e8f618a96)) (q (ReplayFast.packedGroup 6 0x53d6019918724ad53ce20a94de99ff181c67f54f185d60e32a77cb0b074a2f0aa76c017004a02baa75c4a71cdd193638e872b06c2193435154e987f20fd426e4b75a8962dd2a73c24907f218dc2c6493b926e24ec2c64933925e24cc2c654e5837a02ba173c2e70661538e19d930ea9c317c427154df89461372a6ec2310ac1536e0508862a9b329c455592ed15954e3e044828ea5db09cc050938e913f14440fd84e490932124050879725d91e6e359817b0dba06be3cd81ae91031ce41d1821b113e22021bac6b506e922061d1833f1101535e0758e06a9ab0e9458453478cbe4d1a9e3c361278d534e1a594ca944714d49864a21944211fc511488391061a62a68c37b0519533e246848317c1533604d8b00a9970b8c91c4335829e0cd2a64c71d0e561a82a63cbbd067a2dc21aac3550d451f4e3e9806aa98b07c4286519b8742466aa61c33f0672304aa60c2271c1552fe29283a5248d52f629e8700a9770d2c18854b985c61aaaa5bc1fb06690c7e099831ea5db085c1cd92eca96b19a426a54b38266058aa58c4ed15014e8e4409333274552be0a6826aa6d3014c9b4945ca95b03c40a854ab89da312aa54c66b067a1a6aa53c3ff0cca168a6a9c0331aa5527e07e820c913f227c3fb549d8d7a214aa4dc77b00d5525e0a783329dbf3b7c3d3548d806600e4793548983e648829fed3fd176551a610a83a51101078641e87f6836b05ec9c893a2836706cc0ef81b482d31c9438e946882cb05a40f0816483cf079c0d754838fb60c7a44cc0e9113151d66678af309d23302a38c3b3015d4c9610d932498ab319423f8c54a89313a463f5435832a0e42a18cacf285f324c2768c8ca7bb16b4a4287b18f62170a531c74504364f72528ca5108fe298aa0ec3db00f21a6a9a3c7250e3a4d1aa0cc4ed1925505e2768bbaa7ff19ac099924e9bdf003c6f74a879516139c54353fd89da13ac5d74bb3951e2ef42748bb2a62313ac98853ef810606ec05753eb85f248e29efcb9f067e2e1a9eed3db28260f6a9e7c33b14f94f1e38e872b0cb61a8a9e2c0311e994e860e880aca70314f40565247a586491c4005369a53601aa9a3c5370df94d0e34891eea68303ec255533782520c42993c26106654c3e335869aa6170bd40e942bf857e183243ec08501551f663ec887ca613520c08852d7871e4bbc0c880aea5a3089c0e952cb8c4203a4170487d90fa1a62964c08d051d4a664fd8a0d073e287a42fc3eb10bd2d0e39f8b428faf0fc43eb4ddb8c4a376a70ac21f1c2913de02084f6a523164ca1a528d842e4faa46ec21711b934ee2ce8d3aa513164c96b413b879e04ea93cc037292d385e1e58e16a4c306049934e278296389a92bc033291d48b60209416910f0e7c443520984564f1a7cac3b9278921d610a930e8483090443a4845847a2112400c74b10013d8606492409e5b1d4c94c4ee98a9a4822761c04525d53abe2cb83fc9d5314042274ea58cfe4e82747c5331d1d0c7e335831e9d4314bc99f4e8f894239be0c5850c9c9f1cac3928639257138ee02e820c9c4f099c199446d818217ec2364e1587ae495c4444e1181d2381a705c551019208326afc21b02c534a612283f50b76494a46ec5190aad236e46d88dd0b19344610a821f0436278a27dc4e709f5274e4e184e913a533fe301858c99f71c9490a4cdf842e1d2c9c04cb98e3a1c9437e4ba38e9a1a825a1c51b0d664e8c9e5889303be4da2539c22907d1234632e86a6911f2d0c2428b4e90c708549a145c186760ce457744fb8e8603fa22ec4ad1dd1042e08584fb0b82359425c8ee908ba3aec5328ef48b83042c25985c110c612e476a486388a2133c08584fb0b82153c0fc82010aa212e425f81d510c6223c23f8b42911f35ac2a78551014211fc5d148638a96153c2a68551193632d421d8ebd1013299478145c188a213ec085854b0a9e07e4100854d0a26170426784bf03aa2024291851d196920262a5854f0a9a2d2c28a8b4c8b83144c27d810b096607e41008d5f092e04140ea8105034a081c2a581f90a9a05b45398d1089f7042c228940b07db101c21a410b82161f3c1f68ef489a3497475d43ed89a2042c2b784b71c16170422883ed101236d46e984fb099e18940779474893b207424e48098b2601041fe8803101620743be94411a2233ec3c5c4cf283517062c9845107da3844694929110c6202427d804107f913ee4478cf089a3042c65c440d890a2e52204c0eb01d238f2085ce0b0b2600fc1fe880b0f5e1e2c082810b0812144c261840d20ce3762206c54d0c56153c25580e302ba056c67e8111034e0c0467f4409821610242578ee902b63472204c10b020a07e4103816d08a2101c2198e0b0b2600fc1fe8805241e202c3be8803101a152c2a7840d02b63444267840918f91036406803f0b2611447618d188813101c0b7872d27ba13a42e084850819042e08281f9040e05b422884070866382c2c9803f07fa202c3be878b1006152c2a7854d0aa22b245658ac7159a23442048e151c4e042c0758ed10cba4f3a085c40907da042c05d8763042e05ec21e84d11c323462268c54109a2133c66f922909f5389e08281f9040e05b42a58acd0aa22b1c01f83fd10161df42578d1d1c33121c0344e15820a153c2a685130a32130c085862b01c612aa705c451080e081c2a5854f03f2) (q (ReplayFast.packedGroup 6 0xb4c0a183bf0b9e17ac33087250e3a52f2591d22516460e5458455278e92185204fcbe9177a333c5ac8c370e92185413987bb055a0a7404f94d98b5a4d42a41c7490c2a21bc97c53eb87420e5c5c0522587420e5c5bf4b1396462d4458493bf16253d461a594f91ea146465ec827318453d5695d948325452c5e3a28b17067e079a116c29721b106b60f9820301c1050e16982c70b9e17aca9581ad045a498c1af826f028605aca938125015d06b62e782d30bd6167c9e392e3059e1cac0d68aad086e3d54647848b0a462d72556d56f155a0cdc8c89519209e298497c8ccea32329e46088a6107422dd45474f558ffa213464792c3091650bc5794aad87ae0f7c3a49572835b0b4c2e785eb0b3e10dc0d692e3058e0b4c2e785eb2a5603242cf86610e562ab437d8f55066e0cfc19d8a9f23220cc40f980e0a3230be42654f55955a0e4c1da8661278e0b1c9f5922527a255dc26584c105fe12848c8956b1eaa536454a556b89da14746425191a2ea42dc6db9190a44b19849128aacaaa3308c64293bf17b14faeabc922589960bfc3b24aad8e8a0b3cab786610e4a1c7439587010a262ab419b833f06760c4454f81052a3229c491283dd0ffa1e6458b81b3014255da912c3a1072e29fa58bc84d0f32155c55792bf14e92ab6392871d0cc21c0416382d32a5603249e38aad069652ec3b2922527a12ab63a282cf2ade0f7c392871d0e02144c5568b172af255dc1d080a125a73f148038db7201d2c5e3fe8799109a1d14aa885571736028459d4aad8e8a0b3cab783df0fee1ef43fc87db0e4a1c74380851301c207c494a92a304e20b5c58b92d3155a55da969c7f70f7a1ff442687450aae2e6c556c3a10e63028414f41ad8b9e0b4c2f5859f086e173c16985eb035a0cdc19d833f01be0b1ca9580c90b3e19842ba8a9f155a1bec26587330e4a1cc417c804301e248e405793ef0982021c28784aa835b037c2e782c71b020b3c971956f05a617aca9580c90b3e19849e385750ae206b437d92d3069610dc3b293d127d6132a969c0df058e132c17f804304de4fbc96955518e8a155caa4cb3b10c6308a0d6caad086e06b2556c34b297609bc1848043064e549c05741ad8e4a1c7438085130e8a0f7c3fe8799109a1fe43ed878f012a5524aa892bb061e041402180af2a4e04c4aba957910c606b4ab58aacaaf32cec2768a70aaeb1d142ab816317362bb454c87bb155d554639282d72aa20e3c0bb9575162e06c41d09577973613b454155758e8a155caba8b9b074206c2abaca75063e2c62971c71d25c555ce5ae83a117812c5e538831f162d55c61fa83f3085d55bea9a821b042a29d2ab6d56d07320e94591556d98720e5c5ad556b89da308aab4c101098d06be35a8179035d2c6e359817b0a3e13f20d7c1af0dbd29e658d833914f15546aa882f0aacf0bc41875565a74e14fa61fc7ff100130462e08c1092bb122c9e148ed92ba23b2593cc3f07320e945934c3f96c20e5c61f4767a41e1d9aab1c9fd1475558629886fc80b3016412f555f825a076a4ffc09b0a3a4032450c73909da22824fec9fd13fe0e7c516555d8a6e1c024c3c745130d54e6a7093d0a68f14dc9a3950b257127f61cc83a513f932ae2418caa80f301e407f5517843608444ff541d82620c82969c7330e6254e4969826a8287050ca9c4a39a6ca5532515c2e32a2e0e32513c66b067650724f3ca2b13ce0cfc19e8a26945728e44fb83391455556e2108064a9e71caca798cfe97cb13a45f24be389da13ac5f1456d82a615b207bc0f70981556620c8064aaaf12d431c5555933a11fc4c7489f8e4a1cac44f5553874a06d2535ca6f067629aa465c8cf0676232a4c3c73918d125764c3833912b953aea758acca6170624985838caaa31ccc39880f9293d553e2768998aa9b1d141ed554b965e30641cf8c68aa931c9438e85311ead55161cc8b1ea8eb51d4aa3954515d9551e27684eb197955162738ae0aa8716cc2155541819211daa9fc7430e8a31925a3c481168d50763a2941caa7b031403254c3954e0cec5604bfba9862feaa9dc033230e092aa9cc05f2a3954de6248c93067e2b3a607c6690cd6303aa9ac223042e08745374ea59d4a4f42a99cc65043a2b02211c5b3084554ae2b8952a98db31b4598839f18354f5e566833f191d4f469e893d6980304d40998c00a9c353a4a705531957e084459754e78c5a539aa97c9a9133a139c4c8552d8e92324a62acc5509161204629552b8ae6183265cc65f1971547639987250e621c74a8e55298bae1132a93c7330e62549604180810419548e02280a6aa431764147551f811a0832a8ed2a704d548f61af923caa3706dc057551985c61aaca8bc1fb066154561fc83f3098136460078d90a9cf539c2634f9f8d223e7aa89c98108fe25e2a88d07108aa41daa87c73909da14842ab48499092155aa86c5d9051920ae41587fcaa17194465c54eb890a2b1a4abc53329d5233e467833d12ad542633186feaa0f249c492858caa0b04a4a81c35f02e154060bb8390a4c315f42c1860c907b152493086bd1079079e10883db0ff21ff43c7879903cd220e3358882a5930e2c964838ca9070644147477fa9061dfaa7fc1fb244510ce2598432a9fb173c2f454fb83120ecc171838ca9f30914124832e83cf079c0b1483d907a2162a7bc5cf0bd5) (ReplayFast.packedGroup 6 0x4dac26e95db937a00aaaecc2811d2e011c0574cdb83964baa140c4531d92118422f8d7719b63c120bec7b700f60a040be87628c4b189416f55d78d2a1722aeac02f00d549be300926f0f7d1dfe1ea82d481cb039c07280e90efd574ea868c812429521e0489486ab97018cae55407a80e156aae8c2310ab5573e33986a2ab9b005401180aaa3ef47dc13554cd813a5332ae5c5bb084d572633d84e2ab8f149c28d8b4a8c6718cc3178734ab8b167c2025207a40e0de2ae1c6290c4e1cd203cc21f0e8a01e41ef55c184260e9c04c81b0ab7f087cadec3a307b94ad610f839507b9395606092b49ca73954729820ca4271fe441494b5090e5174909884eab7719c4337858cab734dfc0b155b78eb20d74ad546498eaa4b1c33786490d4556d633484eb0d3556ce29b8558ab6319cc35055af882a4814101847aa96b04d427594b4ab5b105421a55ab877229ca922c33f248913e62fd83cb0a8a1fe43fe87f51052385c42984f909a556a6011844e8d831d3c36087350d864932ad3c4d900c210a2038c67309c501be038800100dd56961d992eea6631d5c2ac411f8b6e1cd208ac11f022a0f4c065820d030e4cc2ad1c2450585568602e8424924f087c1ee47cb8a920f2c2fd87cb0561249649289270055567e35a81e2ab3b18b41784e6d8ae239b2acdc213074e02640da55998e4a1c6430d559786b249d2acac537046d4ef633187048f8719545d141e3872a09cc3a485f70f860abc0f181e927791f0e3e187c10fd21fd41bc81df25f1042e0858d22822708c49f8410d8226000c086556d847a01446fe824a96bf0e645af554baada552aac9c03107f90afe2ec82bea30f166c8c349878e86261a0a1c6c50285545e10c9516aa7f1d04a9f42e78cf20b9a18fc33d063d537e33b94de8abb08c42ae5591806a3aba4abc6c712ad288e3618a22a92f19fca4b521787ea485a44dc0eb1135563e18386f706194ff6331830c97671bec37a8310950f2ecc9fe8a8697df45e4230900293a71d0c2ab48eb97de2d62470c8e113a623aa470d58f11c213ac4de558f89da139c46d51c5891612044d84c19a1c6306481c5027a04e115c23091c4a04f406422990268f23430c80782972255059e0b3879107ad429e392872b09ca426e0fd850c9f7f3efc14c909a9fcf429c14a829b1fcd2f1e0208bc6ab1b08d48eb4bef872e30da58ccb19072e2fbaabdd57b18cd16d617192ba857f16d415f440d973a10345cd558b8b2a014c5f5556f825205c2ab5d0b920060a5c8924b23a27640cc14b90dc951f2c8c54754eba9d62b3aa9ac599182154ce9f58b8ea14f429c14c8fc6aa630a6c14a8fd2a24f402c85f8297224d54261b58dda9e370a5478d54b184660eec950549d85323d129e7c59f29ed3b5e76b8db0a1cb165c87253b989d23272192c311064a0c3a976c59523e5461e2c990e2a21b16542cd91d2a0ff0eec7ab5045806a48ca7cdc61f246533ce31086449997187c3224c63959a2a0c55b8aab152a4ee456546618b2a2272328c6610ca105a6392871d0dfe05a4328c651257129ae1cb8a6a98c3266424589a09877180c9269540986311fc63a4aa186762a8260cc2972281188e79386231eb130460288bea97eb41140ac90b497d700cc8c39066816311bc0584be7a0fe05648b94bd3a19a44cc14a919e827f04fc0b94bd1852a46ba5dbc05300a2443258bc0571f352c4e01e8f348df30c1c37c830c951f2a3c5974aad8cc2168a41ec3c7107929e653c8b2b170e0e6c60a4a9baade54c2549cb751501027e38e872b19e6027a547cc1907362e3253cca7907420e5c5bd4a7996020e5458f409faa0a027a535c17905b5218e19e8bf490932dd49e78a8e8337400c22b918482870ed41c7412794d629e204fd5871876198c1df83b507260b4c16382cf02861c9438e86fd0a26027c29883bf2a620ed41c9812703362124a588b90909321242768bd318c62ccc9768c1c90932a4c55e8aa925da29ba0cdc393076a0efca9881272ad6122c424412798c230645978bd1171a05ec35e80a104e6049a04fc71d0e4a050c37e8513058e0b4c16785310e5630443fd886b0fee1ef43fe87990fea55bc2f9819b013e122c5f584ed151a2ac454d93b915d1027e3f387c1078a2c4c5f388630e92028404f8615176e2dfc34385452939066e3958c110fea1f9c3fe87f30f3255bc55692ad16262c5c431819b01422edc5bf84570d7a13fa431c863036205ec6184be7998a30d45dd93bf17cd30ee0a1950897d7332c5e08c3b199e4ee45f55531aa6a54c2424cc652a6654fc4245589a02244b414b90c4955b17cc3958aad209e1fd43fb87fb255a1f043de886b013d561e38e92f6a7d74fac5858395164929ae19f8a6aab0b0cec19f8aa6ab07005401180aeab03122c64951f9a3f23232abfc2731e9d5426392871d2a113046ab78aad0e8a0f722e0c5c118220cfc55253dfa7be2a0a476c21b042a29c2465c8cb11d955f63a483deaaf7316c2758abe919f138c9e848cb91960cfc4674c05980a12145ff557584e60ab2ab9c24504dd54ae6238c49090a3102971c59f086d21265c78b312aea212460d414382860b4c16792e2a95754ac56194ab18cd54aea958ab6a5c7173c2f5859f25c655caabac523166155ce21b94bcaad731ac2458c66aa5713b462354bd989248962458c468287))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c52f8c7b18e2264c251847908f6107c2c685d31e15345e44f92650ab24bdc91d95b30a26343e2a281eb0e1a31146458b3914820e9404d82da94bf297c6434cd783ea48843ad89c38a9215144e18c710192297e2478a4093871514643489f8a8a150c64285430a8a27242a48ca30a8e32d41fc80071a0653cc23a847b04060324045920514be113c38d848f0ba6186c662486188ea11dc395820309c920e623a84770e4a4e3241ac5090a161c949c94823832a4c8a410c89f08e91b1e36386cb0b19206e30092148a03166436b8cca89df032423d449b8a8e150c63e443f8e5611bc27240f38a0213bc21f82810b2203cc28984ad09361a3c40d88351062218443985c50ad6100a24dcecf0932208c410849a8fbb034401540f387e6001c1408cd70d1e206c417881d093220e42628d5d0fba011c9178d171032343c20c8415082e270c2c686c724961424079808f0055343e64f92510a12142c39181fb09c120e61408cd7103620e43d7868f000e343c6738eab1a71343e1f98045244e10d46878d170952129c2508c9f083233fcaf0802a993f15242a38543193e4cc464d4d178a9215145fe8d030ab21c743ab9407194d343e2a485451386105425089ae9387151c2a189bd2662270a66bc3f3000e0a042a385431dce358c68b8045244e10d466b84551d722ff4043948b0952128420c802b137a4c1c2ad82350151335e7678499104620863d78eab1bad1f76406881d0fba126474f48198ba2174c284443f8a020a04231849b1032206c7738dd7095a3aac21f8ece903320bc41c881d0f5e126440c84ad1d56377240cceab1ba1126e68b8d1b103612b4417849b1a1d20161d293388d83174c2c644ef9de6349c14085470a861a3c27788390f5e3aac6f245018a021b041408591100a35dc01a8d26900b117c76d85911e0212c46d1803f100a3bca360c2810b22001c230845f08a6208436085911032201475c48198082372a360c5910a820fdc2e98bfd24a217ac2f786010e9e364c00a802d008635dc34586c119ae09e43198ddd0b1a16dc40c4cd78a623b4a410c5411aae335c6b485d30bd617bc3a786d30df61b9c6a58da91a8e20846f5c6170e69208630e862f1aba1264322882110ed36a63a78cd70a8217fc39a85b70cf636a423d808b1b8314c42274da98a92151c2a184490a5a326a6a3c3f7254a16346a1802304923aa469c8d471aba010414a95089b27021c77c4d038a9215142a38543196a10546514837a6e217b2409c2d3015914066e08d031d563a043d6883710360a02003c0070502204c2804d4f83a23b0a696c60119b71d5430d48438eaa56c2419c7572b61204e2cf8de50b1e3bcc40d88390f5e349c3f2c03320cd1406003859f1e15124e25d8d9e800f0a042808007092510fe24d87a6800f3a346e080071a9e163c4218cda800f340c6e08e8d0ae6163c2a485451d561e9c3d48813103a483c4198e73000e123c2e185690b5a10fc6ff807d0fca3892003ce8d1b823aac3d388130ae6163c2a4854518222fac6ff80070fca34b421f48438f5a20dc4214cdb8072419a419c57304f220ca421c81b1d0120ce24c8e789037151c2a19498892714042498e8c8c8f066406b80ac892714042498e808a53010c66d44938502151c2a1868f09de20cc418881b108621cc2808e8708aa39cc74984631a9e0a042c785490a8a150c32385290da617b4307849301ae363c26546478a4e191a6c7c0871a13010c0554cef810e02aa280c2811b2614042c7845f1bba010477388058a8e150c347880507f920660208ea70fba203442f450188c21404140858f103235dc01a8cee9033140469c85731ba209e42298dca900b3cfc27745019b260a042d1846108a6163c0208d770ae614042f6860f1032201405681cd1b1e01041fe880b0f5e3332402c58f00820ff427b8d63100a1a3c76048198c1e163c02085490a86035c2498819100a0ff2280c4530df6163c0208d771a1236a46ae8d4b0a02521c6a182951dad36a62c780411aee15cc13c8da91a1d34260208d091b534cac7554d939b520a026c7cd8f04f2364a16ec62105b936a66908da908be3bf26d4c58f006a35dc76c85470a8612c46cf83fd100e20d4aef8eec9aef0ff494b84989a5b173471244998c3e15142a384988937187c2a28547103a1262140c2811b5215142a38d2d1d2e00fc230845f08a635dc7828f131d92174c13c8ee101d6126c40f880707fa166c6f54ef985a602aa696c2811b5234b49248ef92bba3b84aec92272bc635da924cd2d050236a49248ee11df257762a3854302b613c4aee881d105d492692495d98b3e3c4a924cd2d07e60a046d485470a864924af18d77008a12b477c8f0502b611542788f131d9220cc2e98bfd24a2021c40d84a909425762af1c4632bc549263078f132492578e2568f04a49311549248ec8abb315242a385430926035c0549385197a26f4aec55e18102021c90a55df82b613c23eec5490a8e1f72aeec5450a8e03ac24d55db8eb64842aecd36b00550a0614095d91d910a061408e9708aa5772aecd5df1aee0a0474b804707e6151c2a180872bb23c4c31f948b082a1064057811b260e576aaefc2811d2e118caeec4bb1e0957661408e97008e0fcc2a38543010e57640e681b71e26167c5fe85d30c7e522c08d84b51dd2143498385e70e46) (ReplayFast.packedGroup 6 0x15040038433087e280c22083f7093616342d08470893700542bc840508e110fe315850d03f607fc21f95c288e310cc0038541094214340fd81ff087e570c238859d14b911c6219847b082a280c22083f71a1e150c5a544339a1e001c2a285470a8632d44df89bd1126255c65f864f0d86197c67f93950882163468d85430a8e343c4df89bd000e255c65f865f0c9e151465a88930d8633fc9ca81fd08e21434219849a92af343c2a3854312ae32f436988930a8a32d4003848f14ae03246718835096632da671cd0f0a86151c44989571a4e32f462d86d3137a26fc2a28cb5000e1504220846f19ce297467185a12b861632693c5430a8e32f42478a5701921b4c2a28cb5000e550423d84410e4a339c52e8f010966149c7378b4c99cf16742f34c5b8a86151c303848f18fa295c20b84ee92af1b4c4498d0f0a86151c4de89bf0a8a32d4003860119ce316c5a68957031633ec2bd80070c02339c2f792109a4318042a1854703ea346e23d841718f933ee363858d0882143a62dc8931a1e150c2a38c5b19f6345e68b85271cc9345e0cc86d305a20f0267dc5430a8e001c6878545196a1b4c300865319ce224c4de89bf27f64c0425984410b1a37cc52e48939a1e150c2a38545196a14c42998cbf169a224c62dc3a7175d224e0038d0f0a86151c2a28cb50a6214cc62d8b4d197e144c31d871103d61c3436e88930f32503452b80c919f5316e68785470a86151465a8533169a14c465f80070a2618ec388870d197a123c36c8a57112a1ffc2a38543059e21d462d4d0f8ab2343c2958a391009343e68b80d70ab2144c9109265247607cc0fa92fd0a5628e46874d178ab2001c2a284af0a56264c97b841514810d9e0ca86cf071908be1b3822f07d1340e44a87ff07b933ee300861b242a167437a813899cf167430d4cd788c235c2282c72309ae227a272c2090406150439a84e507ea107c23884150a86266407986c689cb1394282847494bb29747804cbb8a82297467187350a063c0265bd21501e61804a7e807094bb117c7494a038c0e107c23d46c187ee167436049c1ab8618ac313820509c103ce003859d0b4201c676284531d25001e03880f30292001c07980710e3614ac9d381f30ab520e638e871b2b5d207e2be8581083e12623eec235092714ac2ad400781e601c42a48547000e14ac2ac855b0eb608d464e848f1495001e24980f300e2001c2958a392a2a15649c2855b272e1d6c0f881f5046a1104a1c924b08f6151c3ee848f18fe270498947dd8a8e297450185271e01124e07980710e3a0526295855881e7207c249814900e2001c2a3854307e603cc3ee8415083226f425484a7080200ac67f8443019a48523eec3f30a8e150c25089bd0952129c20084ad19fe20e423d84430fb903ce249814900e203cc00383f30a8e150c77684351a423b64aee84150832105c6cf89bd0d8e12ec02388350a1a110c0c74493829201c407980070a92151c2a18c9b136226cc40f8cb709421004223841b0d8e3bb46908ed90a1257742494cb7903e15242a189b31362151c64d814900e203cc00384a10802111c20e841b0d8e3bb46908ed92bba367c25d850d011e063e0c7802a903f10dc0a444478942537c9e684df0e4619ec0fd85f10b1a111c28841498a86152463980710292128424d449999fe11d423d8441040657242c641498a8e150c0a48c7c850307ec1018cfb0a210526038899302921cac392846f280a13820a4c993083e0fd40388007196e080c90a81490a061b1c00a8405098105260388cb7040648542218149132610841fa80f3000e0a0476c8499103e201c65d80f30502150c74689990b2e0ff4016802a9977150c0a28acd245e489c74781ad1676290c04d8d631a66056c6734cb79326107c1fa8071000e150c27087230cee227c90a8c5988822d2e4cc858c913f07f4238851080e3150c44f854500e2151c65a85491946264c6818c849327137c26e82030e5611ea44fca39113e20162a385451976499462c93072b8e201244fca3924ca01c438885490a8a0794386889f09c24a040f9855b27e2144c29c899318a22d1456b8ca719520cfc1d28a55a66a0f6a4c9c89f00e213840f992210eb61c741018a3901e6001c90a94391e15227e51c92650e361cac339855925ee48ec910851303ea08c44c99215113d264e038871b244207cc26f83f504621564289923b25ee19ec33986770e5628e493280070a8a1c542e9889f082a186c52f489f8a9215140f581e50e1a31445a28a4d15ae329c654833f074a50343cbd36507b51c56ad4858c80e315142a3889f00e21c5451c8cba8e2b227c93285470a8a01c462c80f30e2a07943cb875b196e4c1c5a583a5290520162a38545260e2d2c1d2871103ca4ce23cbd2650a8e151462c855925ee48ec2898a5516960e9440287970fee21d2402c1eb281901c64c9889f00e210542a48545100a32a451cc7512b6520162a48993113e01c420a8545260e2d149328c51074a201411a8a4d03d61c3404d852705b520162a484150a8a4c1c5a2926518a21c440f2855b268a144c4028ca880e301c42ad84ad085d01c698392650a9215140f581e503e607d411a823109c601c438d872b0ab256cc23d8513195231446538ad7168a29341d2833f147250324c9c89f19ae0fe407980070a9215142a38d170e3a)) (q (ReplayFast.packedGroup 6 0x39dc18184b11d2a3a1438086d71709189e02585cb05ba397c2b38e35062a189a001c3cf07a22dac16e85670d16000c71a42dd9b7e0254a3194291d21000e00183d1079e2dac2e58e5f1b7e0c1474a94471c71000e1e883cf16d6172c72f82dd000638d2313c2ff1c950b761e783d128760be473b80eb1b11000e6df800301d236241828e950b324eb416e45cb9b7e0a54282ce912852388a27dc5ad0b8513966a685290d15125e1ea88488927118422f9036888f086c10f89f2888313b43fc887f10521e3c19f84910e8652d409a95b509f64f4c2c880532425097e2d683150b8a217490687cd04be002416f42439bbe348c12184411a3a11442ca8447091e2272220cd230b2a11047ad8ebd0486152c2a8844708d611c62458ba6888f090c0b785c310ca1ebc92b8d1c888335ac40484571d7910fe26794208487090c75e843f08a63a22121c2431ede38b422387b91e0510fe781824309663b541f8823d088235ac01c8297053638b47338f6f0baa34ec75e860f1a46042c24b80770b2a05bc2e1843f10ba172c3b14441848612fc022847108823472238c1f90402399c0eb8295015e02147164441848612fc6cd803d087e15345fe8ebd09663b541f885a1047a1bdc2f694950c1e38b403e8d23021616540b785c300a21d9a121c2431c5a0a5c7818d6b1c5a15345fe8ebd0b9a0fbc78384410b3208f468e80330a09090e7838f6f1d7a11c424982431ad601dc78185d5007a10fc2208599047a508c7b78ebd07de1f343b184e5111a384c2e5c0511a3913961b4837b05c23902121cf07092610fc2388f6f1d7a0fbc2208599010a172c720862709ca090a313c03d0b32508a2e5c085007a3dbc75e83ef0882166411e837b0522172c282cd0709cb05bc6914493892611c224fc59928de332a249cd9b092e35ac042804328ad11c678385990e4e0804733829b1ad63c0c04293b50baa524414882a31c260e34691816f08e2363472b8691000a4d42238c4410b3210fc01e90671c0e1eac1d3876a888f0a547b98f02887f03ac074843e8883188430f843f9c823d9c76a44338c3e127a127c59f2871079676f824e8327062c115852f03ad03ce32c864b0b1901c617d9238800f064c003807101e607940f5c55b03e212cc22341e5832614ac079c00700e212e427240718326499407980070c761c442a4854503d6079438685470926326462884e500e232a4220922127e21c6c653851324ca314431d9307095e48c45a2928108e210fa038c0f3000e1bd4038925d086511061158b45046a293428983a501361102272c54901e615140c9926518a2001c31d871103ca1c34ae893850ab22b5c5a287570ea2329c2828ca88927064c313849303e208c431584e5088d18ae29581928927124c0c9462781e615240c98541086e2cda272c4a10326126c93280f3000e18ec388854903ca1c342a38c4f19422b541d2852b193e0cfc27245418a5e4e1224dc75108e714b42ac44478a1a1c642ac443399ae3a4a0c9c47301e615242a28543194626cc4d885471936111c219841b0d8e107400384a1086e12e4200850d031f064c0c744478a92150c0798c730a8603cc2a48473136626c42a38c9b0a8a328c2178401088d126668186da88e7001c24d843288834e4436e443381e615242a18c7281e703cc332800681e703cc38d844129d211cc40f8839093210cc38e87190a86128462c82808883151c2a184990c4e26f44df8473086603cc31593970882163462d8cbd0e9e03cc24c85470a8618ac3138433137a26fc23993970882163462d8cbd0e32001c2a08d21031639bc09684b303ae36cc52e45418c4e10cc00380f30932151c2a1862b137a26fc23993970882163462d8cbd0a824fec25985ef14b918ae31385470932150c4de89bf08e610cc079871d0e32001c25c84af050211042c68c7d082e10b2313c499000e151c2a185a1086e31f22a0c543093203cc3ae954b0a8e2d3468b8cbe8a0b0cfc1d284e59ed2553224cc47301e61d443ad8719000e14ac9cb855b088207c4673850d0966297221fc3a5087d11ce07985450a8e150c2398cb510723212239c4730931126e2d08436893303cc3a8880488e7001c23985a10b3a3a4c6f28db71e1511ce00380f30ea2151441c875b0e3a270c52f9215046a50e42ad8f0b09723a4c6db8de488e311c419f833b154511c655e833d17ed10fe36e93332a9910ce3298006850311d444f921481e7001c687843301e618ac313843f10c21054238828109c111c62a28543190910fe00380f30c5610cc2a089c108de264a079c0070cca10cc07984711a1e15042a1843f0942264c20a899888e30fe41fb83f5104110fe67f881f09321b1c2c68441242a0824282873481e703cc2198d0f000e15142a184af08e2264a079c4331a1e15142a1843f08e210cc00380f30c56264a079c5451a1e150c21f89cb139210cc2398cff08f6080c07980071326572425986c114b911ce00385450a86168470e40f39a1e150c2a2843f1392272c219800701e611cc43084750c5633fa239c543087e343c2a2843308e31054642443f886610fc2508834887f10cc687843f03fa11cc9cf84e4887f11042198007140610fc39187250c521b0c23d841508e200542bc84050bde32ea238c3f7000e163436085a1197510fe219843f082a11ec25090a6887f) (q (ReplayFast.packedGroup 6 0x75a5c1d1b521c20a5489f4b798c0211d25b5c18b27391c1e069870696cf0b8c09b4b658cd20cfc9f48daf0d312d8e11483b903ad2d7e2ce85ea96971bbc37387348cb7196c3534b458dd237ca592c3992821173e2e785d10e692c462768133067a4f4a48dc5d312361674360864f0bdd2b5e6368ad7164a0e9461e4ad7872e2d7a55ec10124612a8e395871d0d5111160668444952744348c390cc94fb4d0c8f64a5f8e36138252ed4171519295e2769246949b17741c64a21a41e13ea501c5b70ce610aa4e1c48318a52706a678a20888b111490a49bd8c02550a4c5c0c91035247e962842e84bf188412f43358cfe0cd244fc41509dd1ae62d694608c8f057ca2045df80a22f522b3c5bb04da48e41354501a99a2842232c0910bbe0a3a1e9c09b02190f0e0998ead063d0a961cb92fa845f05e41cf81b0836b147c0da419d8eb208ba0c1c28b019a574a088c33926c1039e2e98d930bd501ee25c81d6806f01ec71f943d1d9a00dc77280e71cc204446cb82fd1baa3bdc280859910f21ebc4de824c8223375403d8e3f287a3b3401b8ee501ce39840d380eb007a04443c387ab137a503a073c07b1c7e50f401b82fb05f2131201bc07b1c7e50f47668205041207dc0ff80e71dee00dc73082f905e637546cb8e530b3203ac2b3941e806f3bc4073803703061194001859f00f638fc1e783d10bde17b42c182f105a651ea01bc0e71dee01ec71f943d1d9a11940018d610976365c01b92790f0e1eac44f8dd483073bdc03d8e3f287a3b3423280030976365c30f86d31baa166401e943280f701ec6ea417d89720c3a073c4650972000a03dc98b0c8e39844de804b047e338410283cf04120f0c0fb81ff07a20f4c1e6836b123e2de45b28b6b054a0a9c18d831d062a095c729835f06c2345453f8eeb170600cc10d82510e8a1e9c1ef87f90ffa1fd43c781ef10a6058c03d817d033a039c35c8182937b0a544c5c9c31de1191e7788dd503ee07fc10282090c8e0bfc72983051dee16644c594291c52012c14b8d61039602b406b8c111a29262e39787210d4a0f441e68129092d191e23280030c8e3584778859f13160fbc75b85d30bde1bec2318ee49317191c6b08dd51de250a4714829700ea365c074803d009655b468a46479b2e03a4778898b1dca191c6d984551d6d191e6ea8d971dee16640258d151c0e191c608468ba87a131a2b3c1591a2911961fd89c108ca159c182868a8acf3bc423289c108b61bdc2ce81391d6d11964e08dd50ace38fc020859b1de239844de846513860a6c1b58ddb095e3b324decdd50ace38fc7308ef1138201042cd83fb07a6358434593b51c520dac14a89bc88cb119477249c19dee11844e049c3a85238a24e0cdd51de20fec6b0868b138239844c585291dca116475b49c19de20f4c9da8e290ace38fc31080410b360a54129836b0f4e1eac6ed87b710b63b3493f8eb70ba609e4a218ee48acf0fec2308566937b12dc6ed8ecc9367153c9ac49998c6a0bc24abc5750bcd24e605082da924705e41b9491b89963aa426349178c3e03aca1348c789b610aa44fc5992941224e043958708f1218611381d690932fec5794845817e2bb42408ad8817f11fc05f483583f60e32410c73f02f6147c16d481f8d9253c2404c18b144614d40eb8d8f03b1201614580892a3d1e5633a86a88ed714e411b416582ca1d9e10d937e8e230b7c813470d88c64062312c0ef0c4918ae2ca824c8c4f174c22745cba95a0832282c5870af217ba272cfcf052a3fba24bc49715250dbe2c990e486c740cc22b91e285bf16142bb85e685bb091cad1427d8eaa0d5c354414787a2051ca4f81378cea0cc2076d133219a0a5c80c400381da000c394872103ee07fc1e883d30b960b7472f8d4d0d16072ca1686271c4609cc7488b1109ca262c742850f0abe2f2428c8bca81db000c6df8cdd00960f0c1e883d3079a09f471a836316c62db409b8d4d0d1650b40828e2306d60dbc1528e5f060a072c74a8afb0b32188410a824d03561e9c3ca87cd0ee203b416f413784fa38d409b80e91b1214141b1827d1c6a000c1b58e5f05fe3404725820503ee0f4473f817302be29f209bcdbf007251441e88363123604da1b1c27d1c6a000c6df8cdd00960f0c1e982d9062a392c1b18e5f05fe0c046c4868b1d2a00f4a2888450f4e18ac38683ef122e39c46fb8e2306be0d841b78371054e0a94463893904361d149ff470d9b7e04de09b804a8c57012c11f83d3079a248c5b382570ec50d8e001836b0a0909f60018dbf009608fc1e783d107a60f34a1d85671cee00e41f883631b120bd417c944505fa392c72f861d0b063a5414685990496388c3d387ab10b618ac386827d16cd1c361cc833b0c8118ae1e883cd16da0e5c1cc8afb0c820484a258a7c86c70f441e7943b1cee0fc46df85670072514402580eb026f55b468040039b7e012c11f83cf07a20f4c00181371b121a2c01e945105ba2d9448f825704961e9c3b180e901d638d4a1d8e76826f000c1e78627079a2de410281f7026e0ce419d8a7f06c62e0a09bc00300960f4c1e7862716ca095c3159451047e36fc01c891f04961e9c3b18137079a2de40828e4b06be0d841818e8b14fe2e0c74a821b0e8a1a3cadc462b879e000c313804b1b7e1ca439085671c6a0c547258dc51a0200cc17f8e5f1bb6) (ReplayFast.packedGroup 6 0x252c2748b2284f70b4c456425b931a560c48a898d11ea25044c88913115a02644be895905aa403c2ca82451faa16b41248ff1048e3f9430788a50b0e08ec2828f550b8624fc42e827b241a096c3d1499585a617aa4c6c98d13230b4c4be898f8af2161c2f5498d915a263429d848d12992636282897c930b0a5c7b14981ab0656224bec97d1282091c48a95cd2b1125f64be82d3129d25f64a08915048e5624ac1848b12f34c1c4a6495185a657324a0c91512b225041ca83a3127e242c4a84965825a0c1a36ec51f0db92566122894786b209ba49cc2490af2161c1ac830905a2198c2f4916c924b04b418749138332008c00a88ad014e02647e247118e7650420cac1950e21242e1248247076a4aea371c2350a26156a302c60505851b8637187090dc1241e1a495aa920709cc2fb92df0c2923fe391871b075a31441c648fd8e864c3a478c66b02661e3c3ed887f02c60c7c34c88e5820a4f9a46ec59b1821236e32a8723174523661c683890bba360246ad5b51b5e52d245bc1cd010e4c623f0cc911676147c642479f8b5a16542e2479b807e3d1c1fe47118492091c36783908d63085410988b28d5f149436f45b1907248422c4cd1107ad11f6247848113d902ce059847c8b0b1d54351457f8fc21ea22bbc7250e01155e3ab86a889eb1cf42ab44cd816a1e7cae0445b875e29ca22cc6b10d5e1e921fcc66b06761a621fbc7230e010fd60bd851d074224e20efc1df240d0fce10d957c85bf54c47df42cd8ea24b92147c74311b908de96d89d2833b0ebc21940a9843a543a012c2551ca9007e1d9939a802f007c1f983f507ee0fe400b802527aa53a426f8bd517961c6c39181f30abe142426084c30152198c1828303059a0674147916922ea0fa485b859b05be0e8c5e3419d833a00945e58bd511e213b44f0419d87ea0fe401284df03e6005ca74871b0abe0fcc260819d0cc627620cec01707f20fcc0128bcb07ea137c0f994e90e36157c4728bd513aa130426182fd020a18ec1fb87230a1207ec3698739189e0b34485830504220e343cd4025804a0fe400b83f30252130a012c017189e005c012819d137e08dc16f85850afe15dc2c488db07e60fdc1fc89030982130c4e789c50cc60c0c182833f138e0e948af916308b245a20cec017139e249427589068153005c627402587e60fd4216899109d2235200bc025002e55c44899554804b55c401289a5092222dc1fa83f7090a55044c74025928e005e0ce845b26f6009400b80a888b755c429b819d099a025428989a5135a25e422d88fc899b55c426640a98a7202a2266c52b1329116e10a87492aa506be1d28820833b06743888946833b236422d8711099a0fcc1fc84e92ae254bc46a8959033a1bd42d8419d91fe085c28989ad0a7e1cf40ce84f518a606bc082896492b315dc2c2853d0bdd06761c983a5033a0b7a22dc3f507f226044ac845b205a133c810471191b225f4388498187e60fd41fc91c9099e4702388c5370e2125f6ab8852b26f6244c4ca8979131e22dc21d809b07ea0fdc1fc901d099e408a483c3f307ea10b44d4471187e60fdc38848d987ea241ca7483f909be07cc38d9221120e0fd4a74872b07ee0fe426f820308fa2f2c5ea88d912fa275423f89b892fb0fcc1fa84ed085a26724bcc53911fd0d6e094835b060d259632e92b092b30fd41fb83f923c2133c8ec4947aae22672492d57111a9241eab8899090db10ec436428f866e0a3a46cc8d908fe239236ec6b30e7e1b7247ed26505bd232e9db8886916b080439a48358cea0cba2d8c129098d10ce0c48388859708f401c807726910a3e1f488ca84fb1bd42f7401f803e49b400f83f708a6434a014c2e3065e0cb43918834803f0fcc7c883f5237e014c1fc91c71cfa3a04ab8801f22e60d2c1b0835906be09b4864895913520b7c46a91cb221200cc099866b0e8a086cac5825107be1e9c3fc880d241a20743c7887f109e5084a428d5f0d3202dc27c80e50865007e1f995710052007c0128585002e0cdc13e82cb05be251c16882cf124a0a3c4d288b7226209cc4b283ad24ea12444ce427d87e6432419b95710052007c0128017124a16c419c833f12b209f44d445b1866e0fcc7c883f5237e014cab888d5280205c48e78121060a466c47f427d8aee16141f9867527f209f42f491cc8a5f19d413e40598b62016216fc52f05be0fd41fb954085bf544c16f898d26e214be16582d5116a244c241897885bf14bc4c282df179114be16f89810a5e0fd41fb8485120d14be24888b485bf272c47e8539139623f4297897d0a3608ac36983f507ee157c99f871d05be11d48ee897908d647924e5cc590da6272c16f891316d625e262cc6d313960b7c5e4c3f507ee2de4a894b6b8906120445a937b1309272e0cc83f307ee53b4813491387ea0fdc5bc4907aa8225e2166c9071396244a165cb6b05962f244bc82cd09022612629c3f707f22594411899498a307c41f44c4f87e60fe409684c2987b08a41de92a096d70b145b549cb939627624e7c3f307f2197426049cb8a32273a4b7cf1f1e363c623cdc9cb12de0e7c3cd4907920e147c29289ca920f242c28b890697ef026c1174bd58ce653a25b5c2c9116a2f244bc8489130914be2978b6a97970fd41fc814509bd15763a8855c9793182c1fa83f701a611f25c2c1fb03e6)))) (q (q (ReplayFast.packedGroup 6 0x1aec35b823b0f8202e415742578492019c33183088477091c852824922360914876823b22563d8c2d6859500661e743d2876d0f660b649d2417d80460054053817f033a05f20efc247039b02747f2419d84920914123839b21da446c7f28099116626944578315127105fe00a8023014e09241238067257620847f280a102fb242424688a880cf019c0bf8549048e560c4be406784b61524033827302fe091c282912c80cf05f412b80670a3614844b5854112d905f62a4819d02fe092412282470a0a56248629105236a0734ae680d71f1a23740be919e833b095c0bf80670a92067412d825911f623e413986b50e7e2c940ef933884b3095c0bf80670a92067412d837912c209cc0bc93ed0fde1fb43f387990f8e222cae087111166260c1ad825886f3152412d806710ea1fd43fb87e727da219c3fe879904ae05fc1bc898d12b10de60bf85490af2161c12382d30bd226021adc17f0a92091c00a898b25d625f212ccf4f12ed095e0bf80670492091c0ca838906b6062412c825712b623dc10a82dd8a3e1f5212bc3790492091c1c58719071206240ca806704ae144c97284cd0a4a0b7212bc249048e0e240c48257012a0964033873f02ee0e2c356817f05b61cfc99c86df0446086c44a890911861ffc08983d90676243a12bc25706f30964033873f0492091c1c481f107161c643568189032a05fc36e87f710ce1b7c289855f06f21336482851712110de636f86af05bb147c4e442598492091c1c4817703120d6c0ca817f00ce15240ce825b0796008c122801512f6255447d85450a3e096445980a70d6202642668fd506363fc212cc2570492091c1c481892b05095e0bf85490af2161c1238de72b1105fe0338549033a092412383a3074e0b7421988fa80cf15240ce8249048e26240338395074225d4219891080cf019c460819d131215242bc8587048e05fc19b834b06be0d844af88ef13be086c3a2954d0ff223c44a889d726f617a4983898082ff092412d854902fe09cc13b83090cba0924184830712ea12dc1ad895f033a262412d823b048a277c19d84bf228a42cc87c916522be09642cd87d682ff06744c48249048a091c876911b223e0c544af8357256e277c19f88ee80cf152412d819d1312092405a89bf12ea0e54139806712be0d5c4ef8745256a1fd43e087e7055e1c3c1bc817912220d2c4b2406784b615240ce8247131226fc4ba839504e63884852824922360914876821f016a229c1e5823b062a095c18d82d907ae447c3fe835f03de3d8c89588ef02fe019c6fe8eaa937f06744c4821f04b602d406b8549079609240118245048e00540ca838906b606244e6817712be029c4888545074202647ea8ff1062a0c6c4dccdcf07ad25e64a9835712e523d6530892711791b7639f892710ea22a22a4c19d0492248449e88f512f223cc43a87fd0fee1e644338549060e0c24082863b0dba24b40ca891d0a4e4afa2a4c8750fea1ff43fc82150e7e0cdc12d858b049215e42c38581048e0d2c1af83611232231449b81330cd623c4275892b2a0e56b449485490bf6385ca0a8177071224724bcc19d127a23d4490873f12f226e419b83d90ff20d2c1af83611232231449b821b11e213b4497822b025a14e40eb49b9849225924d6c0332ad925e64bc891d049205dc0c5892d0a8a259435a873f066e0f643fa87e706f20cdc12d83cb06960d7c1b08919118a24dc3358a63054e214a4bcc249048e10ca47ac9210492091c47a83a5071206244794959849206cc370810527c924fe1af830686af09241228357106923d647a8920910719a442947c58ac214fa1adc249048a091c1c583890e4652da0cec2cf04b609242bc8587048e26943e2835b05a2220c0ce89530bd224641ce82732259220e3e2835b134a0b4447b85790046161c12380150bd2029c48c83a72b110d6e3e2824906b20b4493a894106b60c1c18481050c7624fc45f88e713b6274410c8133067a13b439c8882927f0d641248307128204b41ad927505a21f142bc80230b0e091c00a85e9014e24fcac483a7164625644bc49a984e624da3e2c8c1134a257c16889dd06b61f124d2c249048a0d44197832d133b1c6c4c8c1f307d11f1647782191282277c12d80b5132225d43e2893c93231d0412d85f707960924123819507160e244e686ad02ee15149ff47c591de25044ef833d04321d0412d827324e21f141ac88f124ea25444eb498d91f20264458497d8a0a56224bcc249048e0e9c1ce896d033a24221adc24906b52506124835d1281256646184ed121d254647784ed13bd253e1ca88aa929b1954353494b86960cb218ec37106360c7492748c9964a1f5446449498e7e56fa4a2c96d032a27224a0c65d061124fe4558491125d245645988b1072e22a2437d52710de3962489c4ab098923d61cc891c904320844798397123920861ca83a111f10b764908989073a258213dc099074e208212dc25b05920b1c13d82dc919322ec0ca88b0915b0e6449342dd85ba2296240848f11710b7645f8483136909ee069860b05b9096e12d958304f625e212dc95904b60b5413d894d129e1204ac6894884f7096c245894e84b72544452825b129a123413d425b84b6141437d9378914b22944a6875b26f622b424192111291229648a8247091a11fc456894512923d8493184151192) (ReplayFast.packedGroup 6 0x208600b92588faf005c9b14649802e19223d9c0172b75045600b8114827f005c09f4651802e19420b4c01702d11e9600b8f508f3b005c9a3476d802e53ca388c01719fd1b7e00b8e4e8dbb005c9fa4117802e045a35dc017251d1ade00b92c68d5f005c95c45f1802e494a0a0c017028117a600b85f08057005c015458d802e16322dad3330dc1159e2c585790b0e16044704549877624f22a3c51919bd150e87882971fbd059e10d816689ff11fc4db84ed11ad133633981a088e707fc45a42598aea0962223c21f07bd111639f88ac8787146c436437980c6159a1b7c6c32ac10db61a78b6686b716dc46343358b360dba18ec223088d0aa61da85b4854b180c22240cb802e0a8c12d80ca84b315f4a7342578082217a11dcc3b09dd049e1ea8126839b0ecc985419d84222282090c0d12ab102e619c8a6280f31d14a71406784b6048412b8273033a01e405c8067048e14ec11d82d3117a57340e6423b84b2096c090825704e6091c03c819d0172019c11d95cd05a23f944598463277644a429a88ba84b3096c090825704e6091c03c80d72b9a3f9406c8f6284af067405c806705a614ec497848d115508ee169819d833a24d4152848b125d067603c824704b6048413985790b0e17ac89641218492091c03392bb024222c405c853b091a25b2090c0b90492091c03392bb05a614ec0ce4079817209241238067257601e429d823b02420e54169819c8243095c03c80b900ce14ec169812084af0b3c03c423b8172019c29d892f047601e20efc0c9242906764b8848b12d904864c1848b12fd01e603c825904ae0e540ef85450302087c12d80b5079609241228121033a231449b8745067e0f7c3fe81ef026604d448c83351255077e03c8257072a019c0ef874f017224b433192c084af096412b82a5091a25fa152c0670a7602e212cc25700f2253c45940798492091c03392bb00f206744b940798492091c03392bb00f20484466425785a2077a03cc0b90492091c03392bb00f21d0c12b407984b209241238067257622c40ef82a500f2254a12cc0b90492091c03392bb066e0cfc61e896080f3092412380672576091419a896904b21d3c05c890712c201e431d8924854b0964124824700ce4aec458821903be0cf4168896107be23c43fc4259817209241238067257613b412bc53b12d9077e03380b91f2a0b620cec0670492195c1b0830882ff0cf4478884a824302e41248121127d02e60ce817f017215e42c3824711e6560c152419d82fe02e44548249048e019c95d88f904b6008c00a88f3014e09cc0ef417f8492091c03392bb017205fc41088fa8173095c124824700ce4aec12d8023002a067405c88ab122a22c4053827301423f9205cc19d017209241238067257609644908821042a09241238067257624740bc85790b0e0b4c2f5893505521d2497c892d0ffa1af428e87f309fe115c16d425980ce560c0ce8249048e4aec2bc858704b2258441082a5932a56220cec3d5059e095c124824700ce4aec12d8023002a22ac45880a70339095e05c959704ae035c05c80670046005415280a70a6e27fa152c2a500ce02e43a8831d06da0de41ad8919125a04cc29683c286db019c3a88249048e4aec4b586c30a5a3d5a1adc2a506f205e418e825b04ae084c05a80d7079609240118245002a029c48c809b1fe23f546a5831513710c761528257042602e4124824700ce4aec12d8245066a0d6c1b6831d0a8e38844b4827312550db6033875106da0de4496892b0a5a04d41e1d2d911890de6109825b016a0dc604c93b086db019c3a88249048e4aec4b589690a5a04d496c88cc86b7019c3a88249048e4aec0bc847312d50c7612d80b507960924122877103de1fd43e4892707ae1c2c3a28337055e20d44d4897285531d449a542a581ae092412380672576258412d8023002a029c490819d84e6067212bc17f04ae0e5c1cd892084af09241238067257605fc410896082ff565c05c417d92c205e447d40b9817205f4497817f0a8623cc10b8249048e019c95d891d02f2096c1e5882106d60db44908f2d1282231449b874309da095c19b8349123219ac47883c3055221520bfc17d125e05fc11dc2d3091624d20bfc17d125e23cc10b8249048e019c95d891d02f202e401180151156029c152817f0476026c7f8423b84b60a9c45580b50a860f2c1b8823b12320c743a582d1124108ee2a1825b07960924122833512560b44490874b14c20d5c3fa8883126d05fe00a8023014e22ac479824501363f520bec0b90492091c03392bb04b609cc4b6817d02fe1234458417f85a6091c2bc85872b0608ea0bec249048e019c95d825b04e623e41d0817d12c102e60bf80b9059e0b44152c8ab125e124449a417f817224bc0bf80b90492091c03392bb04b60d6c06b82d3124223cc49a88210bee0a9485287f50f820abc05e953b1ec50d6e124824700ce4aec12d892111e622ac4108179016a298497a87f485b3096c15182d482ff02e4124824700ce4aec48e40b98492091c03392bb017225b416c896102fe0b4c245897085b309241238067257605f616788b109220b444b840b9817205f4ac18259848e0e6c16985790b0e08ee2f59588817305f4033890901720e5447d8359296102e6123825b05a6243412290ed0bee228c16788fb1ec629840f180510fea)) (q (ReplayFast.packedGroup 6 0x15442ef87790f0e250c6d28a5b1f5522ae3478d2290e33a646978da100664f8c92f84f08eef1ddc278c03328d5103e438887b00a6103c70c84f091530084148456f8636090c25e856e912f27cc4f784e713ed01a602880d900d121ee6e984cf10e120be417803f006a33aa417cd8b006234123f7cdd328b235ea384c20b040e07e410087088f9f3acc64447c98b3233ca39dc61f0c421cec6e94781858e4ed239dcf671b6909ee13d8b408e1703a472447099ca634640ac8d988b17056c0ae8cfc8a93198c2624545825a2d8a1b9c2d31bf50d262c185750bd50c6e18d845506910c6e532831a86930d2422f8e7486930dcc1a4863f08c635621b9c34908c6356402285450af60dcc75d8d0b1a461c7c2a7872d0aa210d421580190a921f3c76586a10d1e02bc51285ec8a93081c2a581f90aa204140ad816d108915161b983490a5b167c2f5437388aa0dcc30785510a9a11246e68d0b1a4616540b78eb10b851146028805308a1126e1df81d686e711541b985d30af6160c2a7855108c6117c6ac8e75008a126c74e842b00323be224dc2d30a9e153479b947b09563ad42678eba8827003ca3c411380a6044a1e1c61f0c4239ec7b38e3686ef2f642908bde86e70c6c1a4c4551d8d0c6e2a6855124ba118c6b94319816e4d4a18bc52d25c90b7e16f90ed1faa0a5c84e431582f6151405b9229078509eeaa28b2a83db21ec536839914dd01c6180807083570d2447f8a2b06621c644c841958c3237aa0bed03d052e450a0aac55312b9045e08b8add09ce2b5208bc4e91ddd044e267815b01d613c4417880d103a104a053c0cd01a2045a00ac0670726096c0f6811311820eec48583bf116622c445488ab042a05e400a87ef0ffa4b9c997401584b6044c03381ed11820efc454890b116205e44558273077622cc10a8023002a029c1c98249048e1e640be815503560414ac78fee82fb096c089806703da23041dd88ab077e22a448588b104e622cc10a8393066e0f5c3fb87bd053e055608981ed1182019c45583bf014222a2089c1ed04b602d40338023002a06541dd890b077e029c13d817d022623cc18b88f8822707b403381950776242c1df8023002a029c0be827b04b602d41c9858b0af2161c2c08113123a05e40aa87c90fde1ff449383d70e121c2c3a28377056224ec18a835712310556485891d02f2019c1dd83bf04f6096c15182d50b1615e42c3858102aa123449941558e9e026c3c0879904b602d40338393079606c40d580db000e144c0f7855f02aa08c4462411383da019c0ca83bb12160efc0118015014e05f413d831902261ff418d817b12d6123424d896c8227019c1c9892714c20f5c3a2896d12e625e4089833911990c6e04c825b016a019c1c983cb0f321e040d58897020a001c0f781552a06233218cc09903da019c0ca83bb12160efc0118015014e05f413d825b044702d49d8417d84f6096c05a83cb04920914123822302fa23ec4b0809904e60c646a18fe31fa607bc18d81311296255213dc21f042623ea0cac1ed00ce065410f821313120ee4488419583da019c13d8975032a0ecc1d689cd122205ec49e80991312019c1c985490ffa1e641b9454980ce0e4c12283d70a0b0cdc13743738a3a06c213dc1ed127a09ec0bc891100ce0ee44c4825b016a0c5e04e93b084f7096c13980b50632001c12d83cb049209140f7813104f6252c4af427b848a091c13d8133062e0c6c477835f21d50c6612d827300ce0e4c3e487ef05b30abc387932e84f7019c1c9825b07960924122824706e643a43f781ef02660c64477835f2231088e0338549124107b616c8223117e22ac39d825b0bee019c1c982a305aa0eb41dc88b11152149c0f642238da609ec28282d111661cfc0338393117a23d429082230fee219c46448af86c223422f3c6ad07210b66369827b2b9a179c45782d90a0b1414aed48af8da61414033839304b6091c246892f11ae25fc7f7821f279609cc4a245e785a21b4c24785790b0e179c12d82a300ce24d4ae682d5075a22ba46bc09d125d231e112930302464aa245dc4b9086d22961f082d483c3147c0f046b18eae48541b8c1f5244109ee45282d9114a096c35880b500ce09ec48583bf118e24044bb89671252084c1b8427b914a1ac4033827b076622ec12d86b1118e25dc4b38929088a1fd43f393bf135e3a8424689b0918f120c35848bb890626ea13dc8a50d62120c13d86b09173084c2938bf684f7019c1e08195125224044dd897704f626ba452c6b1114a120c16889b48d631ac445282d1117d1ac635888b311ae230445c88a5117e22ec111933b117922ee45588b30e7e019c46383b311611ac645988d71182019c1c988a90d620f040ca82dd1175235e45c8a3908fe22f2463c0670726096c1398f3b07b9230e25084de916b026c0d748af84b6091c4b8809d04e63fba456c0611c75229e28f959a91471d4c83f453584521d4c1de818b1dd214d49ad48a181a200aa441c73f07464e8a436c4a1274e14c4a7f484182f60e9494281e11082057495e41e182f64a140f0946890bf021c02280ab10ab167c2e9899480030004004810e8fa3020ca8d45c98e561c7435145c78a56157c0f993a68ac717242b185c6823f00c43e840f38b66047a00bc01701e51c5600b8714906b005c67d46c7802e1b1a0c7c017031d) (q (ReplayFast.packedGroup 6 0x162e047844e8adf156c2ac81f32811159636e80e082d707d499441458bee55d208ac145044a04540b5455181b23e3a0d5c2e3075a06aa2a7c6bb0a9b032c161454b8566119202fc05f00b605ba267c1fd24b64804301847a887f41ec8d08f8d099e1df4405843f2512467a21fc4cf0eea20340188159235e10fc70d91a9096646f2267c053099d13462c8920a899f0564018806c88e3120423843b18d8a0ec4380449d8ebe4bda1aac67506a9117633986a888a31cac2db81df084d10f621e845102be056c81f44519e920574795443d97ea3d4a000c001115903ce00080f2832b00040ca440f8002173a205c0011695102600085ca87e3000440243c3800226620a3c001028d0456000811486370004a9242e1800218ca129c0012b85090e00091f68277000409d420d800218d2105c001242d081e00093c881f7000407d420180024d5a0fcc001254d03c600080f082e7000439a416f80020832087c215072e1e5c95f40ef800218cc9a040e38e9e195c9fc87230ce2192437f40bb800222b4213407f88ca4c02034c1551959000618d8243000201fc0348d0480ff000403f40698972000468c80e31a5d0006034833701de081c0fc817301760c6c121854b0a9e1544000815f24da05bc74c84bb021e22cc56f416f817650042288d22800303bc03480bb00660cdc18d82431df6166493690671d061eb425d87890e123664000940081df0c6c12184b9017649b42b78e8281770c6c12180bb1af612f405d8d7b19e23764034831b048637b439d8693097641146e140bb99e2376418d8243020a02ec07784af1ece1e1c6f640ef99e201a46ec815f0176370c01881051ba61fbc07592d511621e0c2b2887b093902ee67880311bb201a40af88c11ba6250c3c18785101a1dbc41885df081d01a6105831b048601a46ec8d19017603bc741816f01ae12e477d8599182209b4707416f817603bc7418d191bb200cc11e831b04863cdc25c845d1df63b442cc83f10c3e05bc6b280451eb63aec25d8d9901d64e8443e8e631c56173403e8253052a1e9c4d687a30ec6102c72d416f8a9a154422b8ef514b63aea077cd191bb20fec2cd842f080e396c60880d901de3592085c7a9241e517205dcdd91a3202ec69140ef8a9a154422984d08177152c2a8816f08a23aac2ca8beb0f52035c90793550b8501a60348cf10176038c9368d0481c733c418d8243097633ac01e861c81770c6c1218d2f0972341403fd26d19e101a610580e30636090c1708069060612ec6f6926d1d3101a638f80ef0636090c393854f040201a4571815b1af636ac331830105ee12e46618d87071a362c3218c2e80d31c7c077831b04861c9c2a582010a9a1544087882f021637b46bd8dc3095e198c18082f702b610241f5887b0fde2bdc6de838d1b6a2b745758aef11d201443c187850e7a30cc559836b0ec602ec3b781810db210f4034807f1129042e393854b0402042c0ad84e91b56362c331830105ee3b5c6698d87071a0e7461b410f8636090c25684b91dc637b46d580eb099e00cc0ad810e85c3082c071831b04860b84275858b078612b425c8ee31bda36ac07584cf0066043e0878da10f0a1dbc27843c38416038c17084eb0b16152c07784e711be1534573855115b2238c334831b04861c9c100882f021637b46bd8dc3095e198c18082f7081221ec3f78af11b7a0e346da92b300a21e0c3c28739155e0dac2c9876301761dbc0c08697087a01a403f88848217042c1e1458b8636090c258830309763b8c6f684cf10e10b86077831b04861c9c2a5854f0402162c56f815b0d1a0bfc17a8303097604b4735838d1bda3a645a682e118591a3618d82430e4e152c2a782011af636ac331830105ee12e465f8d87071a362c6168643873a3b5a2c5c0ef0a9e154427688b287873a646d584c70b364acc7b3870a85c30e6c76b40ef840e07e469f40e38416162c1e181290416162c1e182f505fe0414071831b0486152c25d812d0c861ddc6da8dc31b7a03bc01a95912466165c40188070d1e1a343e6881d10b60b843c5941b26ce23542738a748c8700cc30ecd2302de1a3c9a843c38786038c30e80330b32419c3d5885b1156190a459c47f15a918766bd803102b61fbc3c488770806348a1e1c31b048612c47b384ad078618743c3c7871b6918762cc8d5124da056c6c543c38636090c25884ad078618743c3cd7b1b86056c459461d87860c6c12184b10a9e12b42a8861d02b61e1a30ec54f0aa218743c3c91f1afd18762cc80e9283d0f0e18d82430a9e12b47b38551123e37d2071c31b0486153c2a685650c3a1cec310861f0f0e22f40ad8d51117e12ac25680e325660f0a45fc787117a056c0198dc71c36348a45ec54f0a9a360a3c3c31b048612c417a8e3c8eef0c6c1218dd3096235ea396c15b122d1c7e38f872d0d4215be2b7815b0eed1de601993508eef0c6c12184af1a46042c25c8dc31ba615bc2c992d48b171c7c396858b0cba1a822c5c2070a96153c0fc8d3f27a1082e0fc82070eee33f46dc820b04021de42c58e528ef300cc45e8e4d117e1de43c388c128b23942460c31b095a090a45fc03309e251046ca48bd8636090c2cd92d51ca212bc7b38e5d116638ca3bbc8bd1b09042e691810b0eee3aaa45ec31b048636e425d926d1c9922ce2cb92ce8e13057c38448b18a9a) (ReplayFast.packedGroup 6 0x13ac64d4bb59ffa115c8c04ba395aa2e42559cab317152dae2299184939327248c9495d85a600544ae4b67898e132c29984aa969b0cc4a7c81408a1f1444256850e966b118c22f90069393117c8bc411788fe045a301c511095a180a4d3cc9715a60cfc62648d393922cd42318ffa919b269caa788d28b8317044664b4b98062b3419c8c4681fb03f40b7438b85d60e2a5a2c0670db92cd64e4917496633ffc22b918294ab1cfc52a410f9676323c6238c230e8a043a594c5e909c126ce1cb8c2892bb1abc4ae46b78bca1d3c35b85f113652c965458bbd067e2e324b8c74f04aa012c1228970921f243c0b94b1d8cd6507253fca7f15012bae3d987c2957b2af45c64ae3861a0ed41784adf814602940154ad5961a0e945e24055872e01524b6c6c512d929fe548839914fd2af6a6a8bbe95672c141d28bb4955f0464095802a954b2e841d28b0095331d141ec4a7d808a21222fec5fd0bfe005a4ccc7d7133129eeabb8b9e94db32e453641f9809607e2536d50b0d5d29ae0dd873494cb2e1c7cb8b9a94c72e845c38b01035e2e62499c5ff12651f862c887ee8b9f1f842e78b410a32322a530c23501c128b60c7850a94573f2c14c90aa94530a6c14a8fea944b459c85a829b1ff92766a1489d893ff0b8c46c49f785c60e224f7d1611ef242ccac5916a93c33fe48598297223d277e894900d052e43024eed12713ba3fa414a8fc893bb0a6414d90a893b73f1423190c093b336ec6a482971c3d1f2e06087ca93af114c81249c588ae46920b3c167138924b604b892c938b2a944e28c0c82cf04cc0b349d587820d36171834c939f1d1453549af803210aa490c3c1124226ba4e6c67b0b79272e2c6890b8cf6242a116d137045a40ba4e4c45f08c23ffa4e3c0930fae06441e049c5826a059a4cac9951eb126fe39087330c3525de4bb90a28f6316b43d8947e937716543f74995932a3db22a1c543214526e638d94a2936f15ec21549b1878226be1718390934b16544d249a983760df41e049a580664da2272d58909ca0a6414d90ae9333172c1e04995852a3e324c8cbd12275263602280ae93171074015498981be1cd4000835a93070f044c0c2f3126d25fe892829522d925de8788295220925ce4b98977163a0e7459a497d9f9e115c86a45dfa35e177c86e497b8536400a4bccfa123da4374ac591da92ab0a34145857312a925de1ca83a3165125d60f68a7a92e70e841d3839b183d25c6134896892d725ac626839d182925b63a786fe92d70e8c1ca8c2892cb25945688a9f06762ada129c253041a0c3a4b4c5e30bca17c449249678dd217442f74965a8aa0ce419f8c0692c30954025826b168a1e0a4afcad3156e29c40d78aca92030d7c18648f9920223e2368c5d10da125762f0858c927f24fc1e0495b95322f8c5f4469b8e821a6a2cdc5970b36439a4acc25305c2131a3e8c0430fa12556008840492a70b8c1e04951810a51c4a12494f85e60bfc081494b957a48e24a2c11d0055250e364839092731c8c49c48d791ae0fc24a0c7b30d4119de3a7867702e524fe1798390927b1cbc10288cf006d20860518820927711940ef43838bba0e0a49cc5e10cf124de367943491eb071447a4935863602ba499c5fd002e532246fc01911bd19de07984290cee1ada497cdad24721e821c1c38305190d563ac8354925b089c0ea48fb8dd623ea495cd3d03ea4e3c2bd82429253178c3a785e50dd2249633c817292431c8c1bf8330923f0d3c00b86a2923b027c1e049198ae202ea212c0010849245e33a834f27f10d361a6931a922b4db49f449118ba21b242c6490f936619ec2c6490b883616f2466cbf9119a319a484c21d13d10bbe17783910d9a163243dc87b1e8205747d04905a7b229f2480d2871e2e057479148ffa0361a4480b48fb8de605ca47cd2871e39225e7fe868f200103ee07d81d1098919f607984268cf319f433c858c8adb15b444b48f7831e143a479c48b11e523d6a3d80ab02a20c6a2edc5db02e523ce2468a5091df1d043a18c8c91d31a7434f817291c73e4cac591c091c317542c648df8042054246bc38102dd235637486f102e5233619e8abe8113022406a48c996620e6c60d48c1918223248dd869323592326348869523611afe2f786bf0b1910fe21f916c918b028404e8a00918345bc8b5868f22cd22fe516839d1475097e348859104bd22f638087230b7a17c2459c40f081617ba458c87b231922b682b8159224122ae04288d9051522567ae904b02b64402442cdad22c11e5e3cb900e90f7057c0ac908e90e30954025820d0652103c2c648498106539221fc43f237120c612a804b02de0504121482f83ea075a402c80b100a2caa405c3a307422d023cdc15b2b261e6c40580090efa047a13ec59d04f9201e02280aa900b0e9c626480389da293a3f7c0510b5a51923cbc69120251e2e5e78a95067e2f723c3c31b01551e163aa92830a5e1e0e0fc826a8eef0684353859d0f651d7e7e686911fa11cee07a802a8e6b037c06e816e8e4f3f3c2ca90388e3f283c505833b14391c2e25c83108e131b1c28446d997f6530c424468d98ae0ce460546718b323332324c5e909bd190e2ea94d08c6b15546b34633a1a2408414b91348c3b28a42438bfe8c071b1c2874293870e0a4a2efc29b2065173e29285171671172e0c8818d0055)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106c26e486faac627f45188397140d1c4e389886e9ab31fe43ed831e9aaf004c0239566901f203c1784d2184121ccc90a4cc9882e181c23a40f381e610d2658c187012515462a8901298d3485423b86070851299e4ad853e8953296447941038042040c254844e94b32284388921494a711d423b805b2a39078624a81e09497292c2758a53091e120c6584a5394ce12045294a4b9496123c2418c9c949729642408a4a97cb42fc8d891012a6a3e1a26ac4eb0cd204d46f884d48adf137c256856e89bf137426f8be38e3652222f8c7510be2557254ed5cb24322ce219acd21066a433c2c890ca952f228423d495b831e31a2318c5b70c611096705842481ef130407b84aa8237070408d482f8a3a332206ac95b01aa2a5c54e40d592b62f8c5f2405d80ba035207bc0f70995133e23d84cf105d32de65b806c9a9b513c85d4d4ba3f6123c2458a42987730ec4874a9789ce13b454b4d478e861a620e4c1c9086130c601a803f1e551906347864097d747e42458c3096731e849188dac946b14542918b3891e723cc51a49b383fa07d40e9427b84f626cc5f58369073e09ea6a1cc49192a0e9459e4cc1a186294685f868f218d293e64a8c91090a31e251aca35149e120452848578bee215a177c2ef15ad18363068172914303344504c1388f6033431345778e3a15da1fbc71b07ed27366078c130cda330220fc41f139934fe68b84e083873e5c51941b9838606e40b7460d83f2183269ecfc101b23d123e4c85b0f9134ee04985e89a733ca422b8f989a671a3ca6c4d2fa386115c80b4d278b5a0792691c5f10e01348619a85990b2a475268eca49091e325261dc725187520ae41594b4936726cc6264d1b8e36346a65fc18b0a150e2e033838b07121aec65f454f85d2153a68dc7230e56243a68cc68f1f99203e930825280b3203c02c4d178e461cac397890e8b17174c2c54d1581e61632669c1c10f0d22a61cd83a718510e162ee838511520f0a634c6c70a21197e02885ad0cbd2cbe06c87ee957b2af46698c69074e2cba669c3a307422d6a0b5c5f10dfd029e053816a840308046694d0fa71e235a685c93708ca208a4d7d00708a64022492c96b170e2dec1cc8ba0918b0a944d74805900a2492280c8c50a01341e169933b0159341605688f58156006447a4afb94d20ce457d4d03a32e1b5c8c944998e7e126261ccbbf18d20e5461c4ccb96020e7c5bd4c1d829a0344aad4b6ba7ae311a58aca47067e27aa093c127162a29bc19e8b32964f1804af04a3ba39a117c8f548bf941e287419f89e48117022c0b741b7917e0e8c51d83951461046e08d81b7000200aa57bc4a91cdd2bc6110821713c52b96276848d148d2b165728af109ce2bda554cccb158a0e745544ae395c60c4232fd29d0b85193e327865f0b192ad65b5917892eb552c0f684ed164d07b60f68975158a0e5c55a4b27964e3072680c4bb0abd33fe7cf8fa299fb1bd42f6457f868e15fc8334cfb8ea217b2063c0c714c133ce76b915e99e3167c2f7413f808e04fa675c75d2421339e1f2838302e5019620e806499c74c745e54ce1839602b266fc7bf13b9335e3058cd699bb40cc89d8299235d26464c890dc99af034c1614cd3a69a1632666c2d31db9032e14380ca99970e8c1ca8ab4933b13744ce84de998705cc079868092ff25fc85c497ba2da25ec85c4cbf83fa0b0a026c3e507c60e0c026950d240605cc19588d6997703e41784cb999a613ac65f4cb79c6204324a2c12f1289225e44b9004995b10040154cab856e5482654c71103bd329e119875907d132863888474993f3f3c0d1904698a755f41ef953f199d30766298c1d073e31ba002c00529b1326614d90389903122c2908c948e1b033c380449389261c32639c453205128d62478caa9387270c246847f1469270e4e18a3695b32b642b6470d8e1a4742302c5950b5a3802065c0cb0c0931b62cc91f2938b27148074c5b9f6a115c83849bd937a186a62cc5d70e2a105c224425985ea09624ebc46113ad315e8cc8457200d314e5938b3298a3182caa14c4fa90e4862561c2f7099506d639c81b495772aec2738ac296cb07ec5b241c9a4324b120dfc1c9037e05ba461c8c327a10bbe245954a831b063417746a18e5e1c8435041bb838a06ec0b749398e5624e207ec47f175103e607c80fc91934fac46495329877242c2f847958eae1e522edc6750d41112622485d78bae176a61bc71109dd1e7e3cf8595269d30ce07a9568985f0f4433a840e972f2e5c54184eb173d2fee5fd8464985b15b42479474983f0fd46514c1b88fe4ee2606c5392abd302e2918b40924b2a945c3444d87a22492225d529089a112c36588e8980f40bc0d1908a97ff027c2054bfba782487a4a9c31112a60c325fcc725013e24fa5fbc7230e321a825fad48706ce32022d7c5af16752fae1d28c1497d34fe47364bd58e2211ea4abc58312ad2f4626584c70a5612aa5e7c09f11a9297652e8bc087fb164c7d383fc96cb07cc0e940e386c2038a441c51b110524ae15e892a87f31d141fc46c98e8a2d9212cc58304b10e2e364838a9797085c8fa43b18ea60ec218bc751062d0d6e030835a979317942f182d3002a16320fcc25503f12336466953885970fbc16540e5879203925b2c4eb16c905a60338168978f45cc229918095b3120c2468a2f15b2) (ReplayFast.packedGroup 6 0x9b41b0834b0e22040c2c78437061e0efc07d87ce91c71d2460f47cf861e035c262862f179e1c9c5b440bf82aa02fa393c0d708c63f7c7e78f270e4e304207dd50501ba037c6c8804501f624d22c7c4cb11c6040c18783b50e220b1c1ac8361069625540d69505077e0b3454d83b507260cdc16984c50c5e2f3ca5e83d70ffa1e642c791eb27a229ec9d38623163e0284631815b0365163ea8282d3163e163c59187cf274e4f422c7c5231735040e388826d058e0c3c1ac83610696040c2c7892d086d05560aa8a5718a924b616993830ec224b41e080970bda0ffc262862f17f60f042328983128631622c7c58f086d1c5603081508b1f037c06e830f2a0a01149f78735000203ee07d8d2f098911be88590cd18223e4a081c30f06b2238c49683c1012e06b4388826d06c20d2c9c182d317d61d842f680d7098a18bc5fd846f0bae0b8491b810309560af420f87150b1e2c5a5fdc0d726022fe615e8b69a3e21b2c58bcfa521c2304488948e3861e1c4426580df008a489c9f785710e6a00045b484288e231c4421a82cd013e13bc5b0471186b20d8421a830f05a61c4404b892d27062fac277954117f62fe2466cb171e4d1c4638882d30bda541406b804527062fac27795410e56021c46689788e230b4c2f680d711c6117c3884d5d9c223d0224fd1bb2186127c8d34d2f89b20542691d26d208d346664888831909305e365868f08e2304488b4b6989b213125a9cbc109022eaa41ecb6916e62ea45c08bc3177219ac2fd851b107901fe03f8936965b54141698a6915122a445469305150903ee07d9472964320842f48085127d044e86b8113208d238e8e988e321991476a778b8e87372d4c28e439782b6411a1cac39707362c841ca8b2c87370e6c1d08c16980317a4a9e4bb780621f82566d50505a62b3c2458acc82af055c5c94b45976e01aa54fcc01159204f454f462f89ae16dc31786808373073c5a281b8949b1c7439286fe8bbb3e5c5c7459b81ae20142cd90c485274e3c52683f080d301a49e1408d811a11cc2ee82928b373e348dc958b234105d62cd817484bf45a48a59103236e097c8d94d15848a018c0154d1180663aac5b847119f4a43848ee958b23e1193632693c70e212df60338d5c96af095402593732556090a306c2550096103c306439797122c0c1cb8b7c8c1b1bc437488d505761832447cb4702aa139c4474b47968e2d5a665d53f2a592c7e59e848b167528d653c92a3100922a651a88a916820e7458f4a3599962e82477c0e91bf11f3e3e78a3511de32d24dbc28b051a00644db44238f420b0c66b8422884b025c92a842484b3198c18782590995334e8eb8b6185a62faa56ac7a104dd28b656a83a307422d82365c5950b22439a284cec31b2228b2148d3fb25260a443658508996b2cec62383f5190932c62f6944d1a4529464ca806f0ede1ea48dc8eab14a131b62f68349292635825dfc59f29252dfe5e0848b17792dc6636906688e3437434790e681fb11c407e8bba96db17b455e91b4957f333c6328bbb198a2d5ca9f83f492130c744844a37863a2afc10c8a36957f0c744848abe92172db47cb8b70873f2c245df839f16fd17fe2ff890a986700842528b28838f02b40e3878697ab10546504b5b9a323f425aac46108be359a573ccc715ce52d465a4b5191e21fe2484c221121129561d18a54957302b40218cd29543103c68a4a6f93ca120c5424259898e14c412c8c330955294e1708cc293af260c29f49699a2229ba303caa1157107e60fc826a87fb01041fe42bd8c0e2d545ad851b16a1036e10f92f301b5022615e8088923f552c246886e90c7275c697406d882e2f52004c77b001201b2420c9b3196120be1e8896886af0d5c48f468d90c61a3233dc51f1081181e291882e831b1c1c5294027804e0632071c06701c50346068937489bb19ec26e441f8c0e107a57bc53315ed11763ab845c954b1cfcade492b83fa24aa160c5d905811cee124873a91c3091c47049d1802a0b4c4e8490d802a0b4c48649b5802a0b4c4da48e7802a0b4c47349a1802a0b4c4d049c78032271a478c33d11e1180e363860292d31d3c4b4491f8cea247a418c245106121c61248870862b084c18a4841843621024c4c72f1311202e4058aa4920b0cdc4824d9395e2404a4e5c4a31395363e1378d8d9b5a10d21d8d33d07623cba578d12f052e431a488c91125dd218e19f88629457106454b4a2995e2274a4efca291456277a69dc1fb040634ea6c5cd830352069c7d9454f85d6153a6c4d49d1e95361e993820326bd36161368cd705a9360e82f9169034a3fe26bfd2651ac935c62f68a391ae20d2400a84370b3e011c2f5811d0ba612a26bdc5d51eaa4cf26bbc4db02dd35c62f68d71289a005421b859f0be135c621b859f292635c26b9d47b015a49a41784385870a05ca627cc4f19ad35c6188835905aa09b466b88f291bf022c46f862695e308745784d6b84aa09ba6b4c26105a90b06160938e8117162c04586269acb3594245848d1435359650c848f177528a651489de9ac70984a4b4d178e36345a28ecb590a3a331a6b0c14305e10486133814b024116f633c858d0e2209a420b85bc99e733cc8594b538a4614545a94d5d92220e3a3d2c6790f49049e4f3809b024d28c68448a0788ae3ef24fecdad04dd20be293882e89bb)) (q (ReplayFast.packedGroup 6 0x3c61698836817f007c096801f01be037407887d108de0bd416388d911561cd431b83590696019c02183372a0a0b4c6c880af02a2021c27f92ff086e177425d84b50a121c1415e8975017e2db227fc01f008602bc1a5950501be037407887d10e6a36440a8846f058e09b431b835905a613fc52695e117d513fe3e882f511b2035c37584d909fe22a47c69105233e237486244ffaa0a1f4446c8067008612ec28482bd23d613fc53d4637803e0d6417a846f025a1f4413680d7270612ec21b8175146a1bca237c2ff003d05ae0b58fb7180d05ae83a900b034a46aa0aac7471781044e95183670a7d04067cb94bc819f17ac2e98ca881774314608910480c302149be401f85a60d2c05d82f300c2033c113853d26ba007c382834905e1033e03080bb05e60d641b0834b066e033c089816b086e167ca8293711536025c04f82d705a617aca498c6d0ba64d3408081df098a05544ee871082d74dc404b809f05a605ac265846f17fd05ae2cf8405002631b2089c2f304924dc4163826d035a027c1ac836106960cdca828385086e044c31b84e508ca077c1698c550e0a529c29884ad02d6045ea8282d328ea223c08b848111c518de3828a87294e12b40b5d2af14be05aa089d50526e22a6c3828513012e027c16980d70bbe2f9438881df02261194a9f9295209d0e161b0950505a60e1453d84e512762faa1c2c5df020d033e030809f01760bcc1a582d326e20e14a398349019e0bc416393b5071e4b5c448858b008a077c2bac43717d50e16a82835900c24dc454d809f01760bcc16b836106960cdc169870528e6033c2ba84371d8629f402281df015e02141c785dd02ab079c62a884502aa0e1423f83948bbb2644388457580c202ec179834b28e6033c37f871b0e6e54141ac9371013e0d8416982c701ba15d49e88a7b10da166e65a848b286115d6169810717d62644af0937c884b0e8462a438598a62c646ac88ea83a7311c1d08b3a82270b4c485811309161772089d50505a62e345de8a8b16a2314a083c2d301f72e742458b9a81631074600406181760bcc124835906c20d2c16982c701f61d84058822704da044c06e80f915be018421a800108320624407406180c2041a089c22703a5018611382492a0a037491380f90aea2b7c1788207029a01849e88112816303ec1a5836106b202ec17982c704da109421b843505a61d842f682492a0a529c2cd81ad012e02c429f8637070a1c8c287846509ca079a1c2c53f2aca2a1c2728465070a1c94287463785a617b48d785df157a122c28e40b1886a0b4c3b084c5287618dc3178715246e02c4980471585a61d842f68c5917f5166e200950501be3644a398ec3126a1c5426c84dd14ce1312212c0bb05e60d2c1b082c701f609b4083842508a30d841ac86eb04da0b4c2f69505035a166c9e88a7b09ca2fac2328955183a1144ab28bfa8b370b4c2f68359100a46ba212c24905a63644a3980451d86489c0158575010a0bc496b872503be2faa07dd30706960d841ac80bb05e60b1c13680fa83db28b463783a7166503ee97b871b270608d416985ed0492541429580fb035a56342128435086e1004256856509c20ba44db88cd09ca166c82781ed09d62aca2cdc2d30bda1394ac680d723722cb436590c5112a30447c64425835a4bdc38d9383046a0b4c2f6859b020e10943e7c4ad09c103ee9c1852b25ee1c7438c82d3012a1f3c21b84011d8629f405781df010a0e3c41292f70e3a077c466873705a617b4a8280d701f6265483d815b14a22b742408af281f703ec5a984811079233616985ed235e20961ca848115ad1f3e97b871d270608d437581071d86489c53e81df12311bce7c6910500a230446a641d3812e074a375c2d30bda166a2d9c90b0b664c7c41688250ffe211c1eb8b8d09ea2e4a2d9cb8b248e2eba058c5b301610b6e5a082db1899163e59f8c4b191206bc64b447198922cf464381af192903ee5d68b89160606bc5d240bb84da0c3c1b0834b01f602ec21b8107013e23ec9b8846f96c213bc31784c6820f0cd4a8282d301ae17b42378d2324da43747ac90e308e23822081c583249902ee07d826d058e0c3c1c9835906c20d2c19b80bb0df61bcc1df83b5013e23ec37593710206041c0f3815509de060c3118c190a62541416980d709fe1054a3a86130916305c6338b5907ea331a27fd50515360b4ca558c63199650bc2458cb482ab541454d851305a6211462a815507ae1ff43cc8b4729b630ac2408c3483cf54141698a7b01fa56b45434107820e059e591846506c5041e9b8851305a603f427781df0a620b4c5bf953f01fa541427f84151986160c2278073020e2afc9238b8e820f242c86e848b16122a2c4988b8d03ce041c0b389ad017113fea5e92471735040ea8282d301ba353c6c89473020648540a884db086a2faa05dc30f0b1e02ea123cc111f4102ee04b81ad05a617b41879505095a253c05d8247044e4ecc9c48cd307e210042b287111646471427f89d08e230b4c07e42478782342c29f411385a617b406b8978817712b404b81ad1f5e0b4c2f680d70aa608d497b93072b1a298438c83c10722091c68786dd0af6100405d8979119a2d143b787a91a22044c868458faa0a037406f804510920744ac18d9128e6040c4a881511642275c38c92f682070114424873481f7) (q (ReplayFast.packedGroup 6 0x1c9c91081f1041e53742898015036a1d1416d84af0d82137c54e826f14c60c0415088631b6e315a16dc2d30a0220140da895f0e8e521c16d41b5989a31140da8b2a85b7298c4028745067e225c3ba8b41191605ec16d4775a6722204356868f127e1e423a3c8630d1e31cc80d47278eb64884107923b29ba49941698a390a564a2c402858f12be13ac63d8c832796310a38ac4c1245e131235fcc1314b51ae62e9922f080a17bc0088dc10989184e2e287010bdd17162e886be87630de43d0410d834e043213fc5990fc902fe16a83e104dd01d6858807521ee456c2ca80bf1eee00cc028827f1fee0364aea846129ea1fbc3ba9151052e0a6c307920d223a45348ae9485247e167c15183b105a909fe2e2905d2162456c03a90f70b5a3ddc2ca8747229a184c30785c327ba219415187af24ae0a5413f915c8c27456c7bb85c520ba42c403a90f700661d1c8a6804300a202fc2ca86130546349c14a887d2239184e03a80bf128e0b522e2d0b122b601d487b8f77069f01442ca943f0b5a3aac6a887790f4e1ea40ad920d241e4e942e1831f0cd6184c3ec40bfa2ae035c03a90f722b616b485885951c8e3ddc019805100d61df443285c50d721a0c05f914884ff4ed488e4075a2b60d3c159911d054642c42ca8f7704da452416282c704c21c547fb8075052e3c343d387a90f6e483c13f85690b8a1a0c3934715869e0b1c13691491eee0acc88e90b10e2a41743bf82950e8e45323bfc34f1eee09b48a482c70e2a41743bf83088e2b0564a3b87148217165408592568f2b09b4186434f9eee456c8588eab0f5a1dec13691490612203c3ca80d7069d1e563ca82d4901f456c8588eab0f52483c2ca860f2bae455a3cac3bb05a217b48ae4715a1621c547554747a162072c3a38eaa8eff072c85892570e8f1eb43bd80ad01ae0bfc8a4834f8e8e01ba03bc34f026d01d603b807522a6152c88e4761a7421bec9b7474782be455a393c0d90e3d1c56915810c8e231d3c30d470da9c230cc4c546ff8056099c17844cf899e4942161c26505851bce13182d4830f0b5415c826e820f07640c381068dd7277427c468ba58a09ba33dc8ad1ec918de345830e8bbb075417f81d882571c843948700809304ac02444f983b605ac1b8449d94f24a54402437186e2541453443ed8bc617943d243718bba499457f8371160a0fb431d84470cba2c32223c21b09d619a419f8bf087db111c1f689fa888f0dc458282d3046a4bdc3c6849d268a1c845868aff017e17b4275833f23190fb61f68af906e22c1409a82190c6e4ddc2b09265147214ac0fa8aff161e2c1c39f88af161a13ac334833f088e1fe427c8829160652d420392408c6f123c58543ed86e22c141628aff160218dc33d82c916160fcc3fc882907da52d233dcb0d06c223445864637858a2bfc0a98337067e2bec3ca8b0c86e319ec585875b25ee27ec580863706e2120c581467b8c6e2c041b8848116050dc620a883906e211ea31bc5dd0c6e2c0c38e92f7090627ea2eec5dd161118de38e863725ee27ea31bc6010c16035c3bf926515fd110622092448bbb122c2468b0b05a627ea2eccc8d1f2e31222e3c5d316bd0e1e92a8112846f13b410e823702c505fe0bf89d2811b0fc41c3808d0bb24b222d9d50525ee2a1a2baccdf0bbd1426232956a89ff232c43a44dbaa0a0b4ca75952b06723014a8282d329d60ce46014231a98e2a2a09fc171046204fa24fc52b0942171c2af87232989022e23a847b0406022a04cca4701322cfa249ca7b14c911be386830e88a32c045d08a83170e19ec5cc440992b22f421cac031196d0c565958c4518820c546264389948228044f58a330cf629221c2c41f0d6d0bbe1e483c517e506e6187825305e2080494a8df282ab25bc6c4829b13090546abc8b3e82631004024411386c202fa087c74302a9041e0338aae817f007c05f82ff035a025c08c8113058e0bd49b78d7b0d56019c1ac8105066e5414169811d025e1b742b28a61041e04c428984bb0a6210dc6318107021e277424594188263047417f8067025e1b7453082c705ea4dbc6bd8097035a0d641fb813113be054459a845f1fcd05464ef82d30692019ca8284b50b3e488c2f584e113ba174c2aa8a59022e55ea098c11d05fe019c09786dd14c204c421b810682630b4c1a480670b3e17ac2e98ca90e21044e05f801f02620bfc27282c7012e019c17a811d025e1b7453081510976044c21b950d0709054608e82ff00ce04bc36e8a61058e0bd42728bf5012e0b4c0a885a30aea019c0c1881f14b1054617f8705023a019c09786dd14c20b1c17a84e517ea09b404b80d7096a142c5fc4131817e007c17f806705a6047409786dd14c204c425d843701f504c624982ff0e0a0474033812f0aca083c36e8a61058e025c17a84b508a204c45fa850b057a079c8f54131886a101c382826d012e0d641a5833705a60e2407e81e705de1c9c20a85b28233089c0ec8119025606e205fc01f025a007c021834b017e03c417a846f0fa20b4c2f692a3013e1b4c1ac8095020a0cdca828d91015e4bac04095e116c209b406f8735081204c421b8435097612d41ff84db0bd6103c39b815102c32324240839482a3541454d82d301ae1c444228c5507ae0a843fc878f02c200cc24f8eab0b2a1e9c608881d220643cc87e8cd921fd) (ReplayFast.packedGroup 6 0x14046fd926f0276050c9e88a7909960bfc805430b96aa000a09dc2d3002a0e12095c0ef01e6234c2f185e50276185c168812b12e209ba09dc2d3002a1ecc32a8584825725940948663061a0c4426483b5287503ce21b80f30592185c21a849b04dd03ce07984bb26ee178c16980150bca2bac25a84bf01de1d3ca82826d05ea0bfc36f861302561c0445e8c3b082e1b14164933d15b227741f440f386160b4c0798a390696178c00a85e515d6198ca8280ef0c2e09b44e584351f5e18bc09d943b061e23540258037150e15b404e8d6d1a6e34cc6ba430b85a603cc51c83590696178c00a85e515d6198ca8280ef0e9e131437d86e70a7a185c2288435061e18c409d840b006e2a1c2b689d9091a2a3a079c6630bca178c3a782d3002a152430b830b1afa0b8407984a70b190c2ea8285490bca12b430b8a390bc60b4c00a8aeb01de1d3c1cd858d0616129e20d8434861712b400a80f3094e00da079c58d0cc618d4689830b0dd203ca31ac58d0d8603ca253ca39002a2baca828a870ada027425386c3089a10d447c8cc30c6a2bba253cd132b1d0e6e2f285e30e9e0b4c2be82e10946129c3098037077e2a1c2b6839b013a359a2a4c6632a0a03bc26286fb05a20c2c29e86e70df628e42f182d3002a1794575874f0c2e114422684350c62065409d8d7d006e413c543856d013a352226ec0d90fc112ae2c8864510f221cc3d7920f20ce170ca2e85ad213d126e4b88dac83ff1d3c1698015258a018c6948601089a0b243c140ef85a602b429e80ef03fe07dc666849a838310ac21a40ef8c2e0b4c056853d01de18fc6668663099503be21b82d3015a14f43a7880710be01140408a2303821e1c26e80ef0956048c91e86f70989137629e85e50bc60b4c00a86b71a36137446a84b5170912ae169804503821e1c056853d0c9e3b745c241c185a602b442f8a230bc6179429e947b0e9e07cc0e081c50c2615f495784ab0a91193e16980ad002a24a447a464983fa07d40ea461385a600543278612813302642c744738d8e11cc9254639a47221c4a4b44238f42335cad084228be3450414a90e28b67532c3d0832e836f06dc50f414b82960cb22b3caa914fd045e25f9556801b025408b800d022e49b4001411783ee1c84910867d006e192430682f5199a17c4102872903fe1cbc1e684b509760ffc096863909c2143405695050b66159c7618ca9022d19f639081f71a0219243068037040a1cbc25a84e106be4f42324c5f10d4118366b5804a8be3025425f85dba5ba000a2c4cd0322d915de4df946687d30fa450c847f14250fa6241848d174d0b0623a82c108ed0cce159826e84bf07ec0ff88d682c335dc0b940cf8ea60fa2049c31b012e024c18a8387025616241fb806706360b4c971944d069232c42f594930be2033c3a985d3269a4ba4089955f086a0b4c962842b035a0584199801b11820bc412f4093862a0e1c2bb83f700ce0c6c169889f10da4b8c52d9493086e100469d8c330dba138c049898a870f0c6c16986e90de20e1cab99255058e4b8c21a83491542176c33f89fc8bb74b8c1c3957305a60d24067868b08690e1e1c3831b886e0b4c18d83490b3e17ac2c380cf08024fbc37885db05fe09bc30689890869176e18d8437077e51cc374831511461bc497b950515360b4c1a4859f0bd6161c067840127de176c1e88c6d0d42012c1c980950da60b4c06b864928b619f478795351a3d19f6025859504a230443d58d2b0f9233e2324cc550cfa1d1403445db86362f3c21b83bf28e60c5420093ef05a60e2497483490bb619fc0898ae28bb751cc169834912250c6e18a85db01be192418a812b01ba15dc03382d30e320b1c9da868906921ac421b843508020de496b831a8d63019c35884ef03be5784188804302364baa358d2c508691a26324826e8cfb03f41508c5484bf0e6c12f4649862a04ac08945db80ce0b4c9718cb08b132fdc0ee431b81f232ec37f8327063515be4f08cf28a5b170424586d8895f5414169884518aa0cfc0344117822e3152204c26b00321922067c2d3019d0c5621b84010b3e14b421a80630a7a14dc37d86ef08120fa44a6806705a60d241c4949319520c540b084ae8a5b102413744af918201a2228cd3f040a243a1f4c23307d1102637d853d022607fc1a582d324aa10dca39859f097631b418743fd96b63f221ced10505363f7a1c4c5d30a5909de13b87a2862b172c94a42ef800e1d042fb839d0d6a0bbc344890285df1ad43a0941510d2222c30a86910db50b6e3ad82d3002a0b6c17785e50dea178c4a042ef85a61d6c91d80ad05b648840fb81f129ba49941fe8495095a14ac25784b110862fdca6485db0d4e10243938337004215cc22786b10a022014228838905de2a7c33e8315127e162427bc27125e10ff63ad9265247648840f881f70ade1a9c16980ad0d06183c393859f098e140440282ff201e3f1480384f707f91c9e35385db17ee37cca3682d30bde23842e9893f16fa19f46ab84048cfb140440289ae8adf37cca3682d3002a16742e286af11d2234216dc7270eb648840fb82d3002a0b6c2f285e30dce185c48742db8e4e1d6c91081f703ea0b4c00a8df305b6167c20284ad09721ae42b785c5001e206c33e42db85a61d6c91d850124ca14ac2c7875b247614ac93288051be651b41698501015a)))) (q (q (ReplayFast.packedGroup 6 0x187c03e41d98006011400681f719a6352a077c5990011015e00180571a1903ae07480eb1a8a50f46ad407389760762006c6770aee000c31a800d01de33b4a15804b00a235e4a29823f10be201c0568dc900e606641f793088cef18d40778de30c8319049b746078d1a181c56e40ef81de15dc06b8f09009616546088d2481df18d407794670bda1906331831a81df18d4001885f001a012c11f83cf07a2183c16980ef100e02b4a3d946d00e6066417886411b3a3afc721803d01d20fbc98480511a3d190631a800d0096165427d88650f5e516c1284635809618d492a864128ce183c6b68d3700661812320d25528ce18d400192550aee183c320864f811604e2320c0d9005e012c32089bb08ae3afa320c4571b9118d692a857719ca495468f942919ee519c307863510ca1ebc67686378b2a0a5c7864635809613ec2ca8cec880b1014a8b89688bb71c840fb92208007176c23080028c630a6c4ec8e688c271a44a3e45e1a08e0a5482c458f9a2e2ca20d2c1a520f63eec0d490908b17014408f868f253613422c3d2cd220901f61f7807d24cd161627389d28a9f036450841a5834a069c0d19036834b40440d291b48a9309cc9654507842a2fb226fc8490e6a071a264cfb520f213748254367a90e0d9c949440b88163092158c5f7056112ae16983150bd903f607e82d307d112a62a58c18894f02148c74009807a19c4a0f80090f59126e3d5885b0f5a00f430f889b1c89097e0fe825e862b1bd418a4469801a2ae200ec01d08d1022651b85531211016e02d8088892721f4185c2d30615121600889c6849309242a7411b8086046a100c06704010f361e68ce688e7089c410446f8916306a234c00f145511462c8864080b301646b7444f891e120c63a43b78d8a14f41db81dc889b1bdc37a9076883f1acc5204411968e122c23f8b48881730842428c22880b0844109821513d10e6e1d089ee861717542f6944d0f02025c185826f058e52444468019297209aa1c2cd8b1b063ffc0d1906886170c2ca14811286171674a494299a4ea352a13dc59f071232a212ecfcd215a0a643c841398b3e04e212cc2590e861d146234259991e1d2c625420d8eaa26f20dcc75b137902fe9418aa30bc1007e84c801f0372421405f845f0bda2ecc849401f9e86007c84b41ffa49620d20e1c5e9289106e684c80bf03720e2484441b98372281a0ddc69502be4a7a0dcc1b90b3e42620dcc045017e06ec84c401f84da007a05fc0bf213104aea828496817f3d0c84b80bf003f007c82440bf817e3ef416490970c32185c13690490b2a04ac84385bb1b5a52ec3b09093061a21c42cf845f210904ae84b8f43017e3ef4307945d10ba2034a40846908d604aa05fd049212e3d0c307801f01b2269484385bb1b4e118484280bf012a28c205fc59f048a174c1c485ef0c2e1adc0ff401fa0a606e484280bf008a007c30790990b3e06ee31f885f0bda0d242f5831b1472161ca3d84a8803f414c0a181b9210a02fc02280330b5a165402887ef27ba13ec06b84830546217443e880d20b6104414a9087003e42620a1c59500660144a7a8143291d02fe0dc90850b2a00cc7de8a3101b21fbc84c860f0711007e137885f0b3e369c83e8967003e201c05680bf010206ec40d835b032906e602885ad0276097415184611f7a165422f909321324ed43b0905b20fa0a546d894f502871ea42478a20827701442ca80330f6a48343bd885d00d6123c27d412b9d464222079c0f30a4e148459d40f398163242071c0e306c20d64169835f066e022c164826d025603cc295853905a6183c40285010b1e298c4af9517036a1d14150922d24da3f5c302901681e70b4c19b812b01e614cc6fd926f1306224413d850125a503ce28982d301e504ae28980ad0a6614e4079c49301e652ac18e8d19091a04ac4f540f381e628dc6428c4711063242079c48d0385038e30b82c90b3e10140098011001e12e425d84ad0c7e0d841ac834b05a60d7c19b8513011600542f78df30d721efc2e8861901c6109c6909215050207f40fa81b9127e48841c995a501e629eca55831d07ae1fd43f3955115ca318a095c4ed148d03ce24980f30386290a079c09d091a46447f440e38b3e37cc25c84ad0d7251b423a80e311661a0426f8dfa81c707dc910893c81170b4c00a874f0bc6179407980e3245e1014007861705a204ac25686e70a6e14f42988aeb08a22ecc1af823927a200dc33b808b1bf504ae07985e501c6101416486170026003c917874f025609bc12a897100961e0c4b086e508dd04ae13680f30bca038c20280110c2e004c077922f1f5e1d3c36982d30c1e198c1af834b06c211bc37482f3077e4ddc6fd812b02761c5401b8a530a0240c481a8ff30c4212aa09dc5e50bc61d3c16980151a2e243c20f8d21179211cc227412b8bca4f4438a841f09462f22071c12b0df6038c298853d0a6e1b9c37a80f30bca178c3a782d3002a185c168844d02760c4499b830909620474097823908a24f4401b820d11be29646fd413b85a2185c164812b0df61b9c37a80f301de17942f1874f05a6005409d82590c6e243a09dc53d05ea3d542808a7925a504ae077812b077e557a095d37705a603cc33186170bca04ac0fe8dfb242a162c2838714825703bc079812b06160d841af826d05a20b24331861705a6) (ReplayFast.packedGroup 6 0x4184836885f20ca1ae422a906909721aea358cf3120d6036436490612ae641b481f826f0d9e2694831867908ae419233cc5bb0b3e174c35886b70cf236b2367c6c920c241b4307845707124192364d26d207d05ce37681728d8f022ca4a46bb803e18ec18846b988aa115c83487611f6500ee01d803500823c6235bc59f071217140ca46b185920e22357c3271b5a0b1c16483491ae617b2144c0550322207c2c6828926991a865d58a85067e2e22346c21f04322a02243c4870c0d19c619b86a682d3185c0b44267837a0294051814105c1052e133814a820f089c9ae806715be041c0ed450d866e198c096850c877f0efc29e808b27790c6e3a6865511b60c6c37e42d982f209cc16c456ba7660ecc4ff44c1811629b4201c08b0e2100262c8800884f31a3c01e867126a21eac2b5885b080503de260827901ed1a2605f80168cfb557c096867786021312337d3d11d4a52bc4674037943a282c01b8a188c9f00cc58946458eb614ac207427d861a0ecc13e432b865605ba31bc5df09f118d613782c903f1113606e844c8c630b4c00a86ae84b70a8c12d86ba856f0adca8640e5aaf62aec27484ed18bd001e00380e48c4f001ca0a461f800e1e4a0f7c00703dd183600387708c13001c38b4545800e216228bc00710a514361df8310893f1cec5a6423d91fe49b43af403793ca13b410e823d006e212c4e98513093e287c28683710a32285c36188a28a1b0ef411488090a2a285a24fc9d30a262f2c28b8371142e058e0c58544806f001c11e866b067a04cc3a184ed043a1e3c3ed887f02c60c7c34c810505ae18ec18783bb07720eb416882c5143e0dc45068a1b14122f2c35a884d006d08f6335833d02661d0c276821d141e08f424f878f0fb621fc0888163063e0c841fc94a900a200c431085910c8a526c43b449f941e1fe4922423d867a13b4a5f8371025a127c50b8517248e4b0c1c9884b0fb621fc11e449f867a13b4a5f8371031614cc304850d1d1e127c24a8a15122a4b0a304c0070cd60cf409983c90e8613b410e86ad0d9e28341cc8801264a289c57e80b90ff21fd43c7885302c618445db449f89da52fc1b88533031614347478495142a1b249f486d7187e20b20e0c65d0eaa0b4c00a849f0c7e201c41f95b1082624ccaf081c0893f2fdc30b82d3032a19bc33980ad28f6127caf080ab00862d9a24fc0ad086e4fcc6fd4157893e1c6c38c81568bb702741b845d78c9e0e222cbc5971d5e1da4919449b8b32126a2e6c31b0c7d16e6064844d271116b62dc8be88b2714cc737455f8cf20652235c46b0abd15de24a8b1a8abf520402987d285770aec16a454792f60e141b8425184a22dc2161c2d50c120b0a001c0031975142600194c082c3000c0b0408d80060232026c0030099046600181188527000c14944df80062a820e3c003038d13260018d048957000c3c344738006330a07cc00301f106fe00181be889b000c239444b8006175a224c00317fd103e001844887e3000c22543ef80061ada1f5c00311a9094e001825287a3000c53543cf800624d21e1c0030f09017e001805e85e3000c45942e180061cd2000c0030001065600181948597000c20742c180060fc213ec003078509e600182e08487000c121420b8006082a0b9c00302e505be001816e82f705ec2a34157a74e128484d411b8006046a02ac97300a9044610d811080ab0dc402a815684ef0dcc5f54257842252ca11ec31f27ce0fe2104c673274d0816284819a83ef2b5c247886e82131f5c03d40e981d2068c08441d99b5a48c4962413ba7821194160410b821641ea089c04519dd042e799806702163ed4089859f10be011431f9511000610d426f84ab015a51ec29e946d0bda37cc52c86190b8a0d6c550411382163ed483c906f07d6164c089826d2082412c11e85ad0286117c229813b20ee41c4a4285d3054609f413c93b5003e41cc82a82570c3e09da089d05f20de00d40858fb520f2117c229907720e2174c13e8279003e41cc3488f9a8217410408590790b2a025406c8113003e076482a82970c6e316c44e87a90712412c907860f04da158c348905e83b3044c00f810b005e025462d8bbf08ca183c15984c882db18e46d64113821602542318c5b089a04e2085c46120dd03aea10944109d651f203ec0030225015e81e91bd0536439a025c2d72a0100de1e58856805b252c68a400d8d22007a001c60d005a000c00684bf040a1c840fb872f097212cc2af84e1006e05b41b093d0805b00b402580571e21012e016804b00ae3c22025c02d0096015c69240758ece357a025c075009616b401b868f0ef101d60168de300af0034ae28002805b000c025802d008a03ac30780571a6e33b46f484dd1bc1015e0758003008e004400682050e661c840fb872f0c36015c31385db03b1015e0168003008a011c30780750e421ccc30d94290412206c02b4075809634c46ce8ce909ba007a02bc07d00060114016804b00ae01d407490670f52483c27d8003008a012c6b68d1f1d7e38bc0288297059501f62ca8e0480eb012c6a28cf91c86137403a405780060114009800f001a0f3c1e8943d05e201f4179857d00ae18c421384571d7e042c74d41d9a74e00dc0b686a127a103ae2ed81d880fb000c0238045005a012c11f8ce51aea35b46988d551a82356c2c880eb0b9a)) (q (ReplayFast.packedGroup 6 0x2e3c14a85070ff21ff43c787db10fe0c8451c8bbb14ba1bfc58888fd1a8e01d40cf80310b224f740f780b50fc105fe33f8b730ce61c8c1b8817f2b2a2eea0bfc3bb1782084408784ed1146144c0bf471585ae0b8c4438b808e13338c1d68b808dff3e5c37f8bb109d21c0237fc6ff17391c06a828a8c8dff154c37ec435082a03f22c2d3990fbe161219dcb8f1192147419b86fd29722dcc19d894d17811bf619b81fb0dfa49f454646fd867e0ce45e0836d16e50f8e1f182d4885b11d49e7842c8d531ecc3544193820a0e4c0c946f7892a3ba236fc6cb0cbd1ae62bd88c48aa3206c13b44e7a02615448838f8f218e1ae48dd40ff89ce03fc79e85848c9f4f6448280e6809f404c027900a8c6b11940cd414d8d1e039a032c14d00c9184e2c88612809b0acc026406d8ae201b2249c0110c690dbe3a486de84bf19541b740418082193a00ec1f104bd006e00d801c890b01142494387aa0a239a046c1f10119008e011848484f70b4c13d40b18dee0e1a007c00f01610a4e149816e8b8300bc26e45b385c616ca08cc11925a115f6033891080db15f4036448793ce121c2e0458180fa039a000c5530dfe0b4c0008523163d000637f855304ee000427782d3013e3202000c6fd0aa609dc37f818b0a12089c00087090d863ba457b95a70b021c02384c6ff05a63202380cadf27111bfe2a985131a961304246852114911bf6246848b0a2a29041698c868df7026c50e80a114091bd63618531114510be064841525fe4bf421786e79d8606b2372c52b206d1b3e339886c8d77056c3584373a4220dca357c6232ad6056436d43298c0a3f520f6c2d30b3e259c0ca861705a20b24045859f292a10d42cf85ef03da259c6d686cf00c60ca41529215100e07f40fa89b1155e075425c87948cf30f844c1466f81de0d242cf8389002a2f544794643810a548a320cf271eb20a6c7c64635804202142a644c185a6005426045e58baa4b241464537897614da166c4490599178e10f82191581176e1ee92f90dbd00ee01d922d1e9a00bc7e3408f914200ac04792148af31684316863085b31f043f382d88a530b4c9d093770226021c69a85290af226e42ed817104de06841648a3b27a219bc0388dac8bb70c042bcc2d32742044c0438d35099514a6043852910be15e4169808b002a37cc48d45798ba617ac2bc944d10be14a4043891a83db174c0f685ee8b53117c7bf408f811e05ba016d497005a53822bfcd4b16f237ea252cbbf086d0a563a28741171d09763c8825d052a0a6c7f6434593261db42528a9684ff264443e85de809f403c2c88ff90c761e5c7e2830905ae3c7c0af827f00661de4a008d510f5a1eac3d4857f0b52013c3bd87e3241e01bc1a295d7043e0c8ca0992f88abf46e464c90e28013056c00442af8c3e1f1c15741738dca05ca29bc537002a10dc2cf81391be612d438485ed26ee04b415e82d10c1e17bca4a855f04da0bfc35d805505ea486a2afcedd0a6f0c0c03e429984b2112429b86fb0dea1a9c4b282d10531026e04d85da8a6f1bec03386e70a6e17942f1855e8a6f112437d86f51ae214dc6a5459b8c2e20ba224c6f50d4e1122296cca904ed112612c86fb019e1bd49b884490a060c24194826e8a075414169852c84b3022c37a86a70a7a140c12c8501015a225c523848f19250966281853d0dea1a9c073808b0df6541406785370a6209642cd8a7a8a071bd404586fb062a35c21f4c2770c02100a073cf7d231646346b590fb01ce0fa421b8435176a091433c43e981ce3ff406c802f1ad643ec85a83e92246152c199830b230228442358a2522fa190c49743e99ffa0364230829722e62ed442a8a1081cf35ac87d8765216a16541f4863f22e62f1c22f85d301ce2ff48c485ef0bd6003c281874f0c2e25c431a43e99022448c85a8641086e03bc21a8807015a01140cc83e9052a459c1a781cb0d5e1ac4708914687d30fa45938d64800f001c3b145cda6de198c2e646418dfa3ff4320918c8dfb10dc1698095231a0e245da46ef808230c201fc03f007a4f12303c6d90902181a376c4370972156a374c48f13cd055e2958156844b0894091940286df1d341b746df8e8a1cfc66a46db9f76411c14b905883ab2abc0ea4561887612ae6208483146510ee2558a3d14822924500843b074a2d0a255c483166e31c445a8c7887a30e249e78474836f0e8c0db848d18710d3e1e881c509550a467a081a71f4907b604585ea81230244148948681e307b45d140ef8db6022c21a92e3086e1b6c9bb856103ea185c3ad82f1059204e440d86cf04de10d4078926525c610dc36d93770ac207d430b875b05e20b2409c881b0d9e51b4a4a85b70e4608ac05681f303e212ec307893f1f5e2df402a810b0dbe10ac25c84d70dd20c3c16b834f0dda1a3c077434fa20e3e3c863834f23751b7e21b84bb02163ebc307843500ca12e425686df0d061ba437691072026431c578879f23751bb637680ef9f1603bc86146ed84f216447a5872d21791ba68d89101235a402c26e8f868dbf1c8c1a584728db71b7c36d923f19f6156236fc5ed0ea21bd42ac46db81e235c2367d2c509ae0762364c5ed19fa1bec6b846bba182440c8d9900d1f124e1c35cc0391375173616985cd0bd911f6525847d15b6120c4fa40ef82b603ba35bca390bd91ac63588fb30d92) (q (ReplayFast.packedGroup 6 0x118c2aa8455157a40220c8c02700ba167c18d802f292a14dc169803d015a03bc30c84011f5e09b430b82d1002a183c4ef837101fa3f749b5828f2366181486040278636022c017803d0b3e09b418d82d105a600547b8836106960bcca4a89671be651b40ca893f004e1a040fe819100ca32b2040c0ef0a7d00be190836106360b4c0df808b05a200f404085d706be02b42cf82c904da186400a860f005e4c047b8933d03824f4425088190a1607ec69f41c1a0163e1c4ee854e805f10142e782dd013207048f4910f205e3e7486c802f0c090706a5581c109da07843ea8c8483832b4c3ea8aca837f0c6c071937682c33f14194900e81030c6c045803d05a2201201ec31b0c3248ec01e863f0bae038c09686490aa10176045831a807b0c6c045859f0636185c30c82d3002a00f46788df328da0bc402e8181082a0d2c1b0868080bb10d401e8081063637cc2cf82d3002a1714a4a86190c2e0bc429b813905920b44307933b06b609b425c84ad02c201740df92ef138603f40db857502aa0b7c6c9825d0b16042a0b0c35b243a101c0cc833700322104501839301123ebc51789c1138603f4aa687fd102e058404e8457052e11b440189ec82c30cf41fe81610d1e16647dc94d7205505867f086052075020618d86190b3e185c17882d3100e01140e384352bc20d6a01ec31b0a6e06642cf826d0c2e186416882d3002a183c19b933f059602540e08807090a104c04080832bc251b46f984350bde1714215816109be135c10781c50cce13149a6863b145e270c07e8987036e0f6c150810b0ff200f443f86970c0a1654a6b90fe85970c6c2cf86170c320b4c00a8df328da17bc2e2834b059610d41a4836108e50d2626b867c867b40c47e486051fb50a5e19e82971ed644f487784dd22710cf68508f5321b6137486f432181c60c6e19e8321086e0c6c2cf80150d6e12944798349289a4f3c2e283d11b0a0f9c1b2835108e50cf61908437063619ba19dc41508590ce634784d085db0bb44a143218d6e352c18dc0930d6e01f42ce898f0692171c2964315956e13fc55542dd970e2e843ea8b98851f37cca4a80550b960802134c61d180508c6248823084af1d6435441d5814e11ea062c22703fa030c06281d4846f086c4158bec83c3067c5248c9105a6122c64a419f891a32420c0c5730b06174c650417f8c5636c4a07908082e727dc02a41118cc617b2087d00d08ae468a058c0fd084a1042049d36f0cc6024c9b7831501620fda049d36f013e05cc04940b399260cfc6244079aa0a0b4ca184029aa0a2a3403c80b300522f0419f8d7f171d00a603c833700520664a828a8d021e2e3c19c8b730cba19d49fb8bbb0a46067a087c0b3143612340bf40b3805202cc5dd852303320b3c0cf40b380f202cc3c68bc081675414546833f022101e603c8a39005206640c08a1b013602b40878bb12a0a2a344578bc109d62f0c293902f0a562ee40d780b2830322bc5e0810f1762541454684eb0b025414546810f176218ec22380b3a4ca2e3a03ccbbb00520664291819f059e3592014c37100f22f0401495b7171d00a603c8bc106e202cc2868bc3005214840c04029aa0a0dc4059850d17861cfc546821b00f22f0419b833916e600a45c0839907ba1ff4426810f17624fcc5dd84e909e900a61d9802905c653ec13491fd0d9a0d5a059c07917820dc40f080b31785078603c8bc106e214ec5dd86ff0a2600046b280fd06364e22059c0b303034fcc5dd40b38a421bfa03cc37100f24c1c5dd407981662f0c03c8b7303022e3c1a88c3c830354140598bc30a1a2a340878bb1248a1bfc3fc851510522ee437b93e880f3043c5d89505151a13ac0c08b8f088249143fc878f0fb621fc03c4181aa0a02cc5e1850d0e862a3410e810f176204d429a83bd177214540c040b38e865414546821d021e2ec409a80a90a4221443ff9245171e0ee40598b73067a06062c2823711ca03fa059d505151a02a442887ff248a2e3c0878bb1109620a4a5a8407108e20ec290821d026a06ac4838b810e3a0f1c0f08bb908fe4c540c08ba9087202cc30641e1821e2ec4a828a8d0152212c42887ff248a2e3c483871910524fa424a8592833f2e3c0878bb12a0a2a3427492ad06761bfa0bfd2651775043e087870082230b3c5c74079867e04cc03c83f902224f6c5db8d5e821f043c07d86fd021f4c1c1b88211021e2f0c0bf8b8f0a3a067c5b9833903c22eec16e825683c3149437f419f821e2f0c1b8817f171e21d43fe87f3029e07845e08209033d07860878bc306e205fc5c788750ffa21340ce833f1776055c91881e11771095e0ab8bb8833f48c42bb8bb882ff49941ac810f17862eec1b8817f1782067442387e7109621fc3ed878f02a6297439e819f16e6095c18f866b067a041416b86990c760c3c38482cf1435067e38a923882ff19cc32e875906ba1a92087c371021e1d3432b817f171e0d74ae7417f8cae1d340bf8bbb0d9e573c5dc83370a321bfa0bfc6571065043e0878a391775043e5e0817f06e2043c0cf4257867a095a0cfc19f16e60a3c423885110761ffc9228b8f03561bd45c08bb902f21af428c84fd092a48c2147c4ed051e4e2c5dc419f867a13b4108886d1772146414786ff10962e3c1dd88f082ff0dc410881530cce19fc3398b7317820f24099833d02fe) (ReplayFast.packedGroup 6 0x54140b68337011655cc097811d0dba298401294bc82db049c04582d4824f029c1308504811705b4045807f024d05b6169807f1465022ea6e808b05a601fc0b695db095505b603f82d3146612345b541399466049e2468c4680ff5414012c02516d6049c19f807f05a65602093c025159a00945b5807f891a2c52012c3c5014e0cdc093950502da0cfc3a28ad3030227ac0128aab07321ad422287f50fce04e454a8d6300fe2b2416b8669037e490c1ba862714e22b2c13885f324121c6c6c341398f82029c19b80b502722b3c2fb82b10a2e09543349497159104e609c8ac72afe4f7a012d50502da0cfc093818113d62b4c053833729960b8c564866900fe1e2c01293de80ff09841968be3065d00964a487f50f82087c19f833700fe2b3c045813913722b1c012832e80ff0a8c1d185f700fd060619f8ad3014e0cdc1698235058e2b3c3c585f703022aaca6582e315924f7c33483a300fe23b40c4812d0ad501fe3a2833f078a0f74a4187f50fee1a4428b88670dc21acc289807f1595060619f82d3159e0b1c3c5959f27bd05b6a828127192e05b452382d3058e324c3c5848118ee0604613959f173d060606480a7058e2b4410d833729960b8c0a593df18d20e8c23293cb126e32220b6d50515a2123c24180b318ee04e604595da824f049c2ae93711629049e093855d091e54da093c0d7011600543ce8710821f149c37240a7aa0a2592016c08b005a10d2045c01305a6005408781270eee185c01682770116029c23d820303aa230a053c02d0c2e043c13b847b040604ec169857f00260054093877701ce04e405382d116d625949ef800107da37cc1168529015a11a42674139821e09dc016861708f60b4c00a8013014e004c07382d3002a043c093877705320b445b593df091a28cc52483a30629049e01682d3002a060413b410f8652004c30c927326ee0b4c14c922103e248ec05682d1100a043c2e885d505b61404073900b13622592087c6192442004c939937705a607cc91d80ad021e0b6c073410f80264ddc169829919e20b44016810f0b3a0b6c28090311f92405480f823d2521043e00a87a512c902de109821f1655023e20f8a48811700b430086bf16f1013e05a80b717ad01266108e55179900b6045802d011e013c024819505a64b8c21b85ef02721ae440d8807136612ec8ff408f80260124345404f8092004c345802d011637cc16980ad0c2e03bc0ca80150c324b8c21b82d1292a171409c881b03fa080428780550a7e0af40874049805a0b4c00a841b0092185c1f74049809204b401692e3005a1054024819501de106c09482d3015a107400984cd292a0b4c00a894505a200541448a2f01fa23044f089dd05fa0d5a024c01302e200b497186c700920b240ca801305a600b4077841505a2106c971857d009e049c266808f09660764137412781fa06dc4e1408f918228ba027c437005901260ca801305a200b497184150092296c20e841b099a03bc16980ad0a7e0af409882d3015a51b4318801500262cc430c8639051e049c8064049805a107420d82d3002a128497185c50bde3a3c2e980ad0262256a016c01315aa0d7400982c90c32185c0ca82d105a600542dd806302da572c6d68b390b36167c2ce814f12960c942588559005a11a4008808f2a0a557c11c402d864a19fc1698015005a3424a658049123e14040274195859207b4009826f0f42065459c435d802609ba0f6c437002609bc169801503d90656ae5860109ae0fac164816d032a36b41d8837f271649da0b6c5bb0026185c30c82c902d90d6e2f68a391a9617b451c859f071223cc2f592190ba21b2445182d486af121c91c8ad886a30b3c62443498c1e336ca5289a10bf90ca600988d0864309dc932878d266214e451c852b0ac10c6e2cc92ec862b000495642f1a7a2039a16fc30100f90b7656293e119710b3608585df02b61902165cb3927a23a9420442958e920a545c842a185a60b342f64297aa0a2e5a140c4bb0e09097666d85792949094eae592190761083e224936e83c3337427c41c7a006118c8c941c18b2a3bfc3bc41bf862a2b4a0c8c0e712fe29ea0b0c1db0a8d05563118b2302be55aa071c991284a177a040c067008a042202ec5e1021500fe01f904280a708ec92e403d876a25b201dc78f105221fc013c2372622014c013402f8b4e189a013c73f078a56d4a5a84470cd21644a2e85ab0c7a2174907880d0f46116442785f90c11004e18d8027086e038c013802f09960c04009402f85fe004e017812d0636009c21b80e30636185c30c825300ba00bc01382c903b64ed401d80130da22b0c219401380ba0c6c017803b0ba20b240ed93b51122004c65f803d061e16742f740138636185c30c8253069601741698cef0f72004cab3403b805e076c1a583610636185c0ca803b261a39bc2e9862f099d00ee18d802f03b6065430c923b06960d84013843705a62ff4261862f0afd00be18d808b06360b440138437100a0b4c0568027007610dc136831b05a6183c017403d869650ea017c50102c1009e136831b0c2e0b4416980150c1e167c01e80ad005e009c02e81390a6e3ebca4a8df30b8a064425c84ad010203bc411828100aa271427380fd0b2205840aa8b2f05bd064602e859f063600bca4a85370272009c169803d015a0b4407786eb0322))))) (q (q (q (ReplayFast.packedGroup 6 0x576c611407182a6086c03a8aa50fee219c3fa87c107460f5403f826100e101fe1a5826e80e31c3c356803b011600b412a807100fe1b54136916d232607440c08271055a53ec5e6407f84da465a038c03b011618ec370851304da00ec016916d267e01c417840758a5e00ee08c80db007601d4624807f167a32343a580f5190d01fe03a8c8d0076321c113827719a608ec05280a3173a01fc0c281891a2a309462793bb17b501fe03a82271342334c051803b04ee08ec08d80b310c20e4c03f40b380ea033c64a80db2a0a2b3c08c8c490166089c66981bd00fe0e8c5ce4119859e036e03a8d4a819f033c522853d167a01d4646803b190e2e74050817b06a1033e067807581b601d207ac3f50051036e9328c49260e2cf401d8c8700f3147c10a83a50fa900ee06d803b00eb28e464a403baa0a036c0ab8c7f0a5601e407a93f30076058c624403b959e324c2758739026a0f5419f803b032601d207ad505159e03d40598c4881eb499406d403b99261ce45678219133e268c6248195124e1fe43ff803a81b701e4067c48d191901e652282cf1892033c64a937100f1033e5229505159e02cc113818b0a6604b40eb83930a8201fe1139505159e2684646827719a60c5428480a50146070a03ccc8d0a621b0c03c82cf1892033c1c981dd00fe00042ec40cf859e312403c8315191901e6a828acf191a01e427486cf18fd02ce10d873f0da60f546a183dd0ffa1e644268b3d019e11c40598c8d033a2f2c292928d192613a40d9822f03d231fc082815d02b6309432e82090942131c06d88230dce2912059c0cf07aa1b4c238821b0e7e350c1ee87f910fe20a43c787ff133e268c0ab852b18fe4cc405940cf967a028401440b3992602cc013407780ee029c13740c79e4e11847c940a7835a025c08c950505a6004c05384e5018e0b3c163807d06060bdc1498235108a02c416640c78026029c2728097058e01f40c1846505ee0e3439281de814f06b404b811906e2004c03b80d700fa0c0c0538faf193e092c3d6877b019e41440638f40819f068c2c38f27018f014403540a78026080408585871f1a1984862407780ee029c1a581ad00ee029c17385bb00ce031c04994a70b1a0b1c46882cf00c610dc20080cf01860a940ec84b5095a058453084ae819f019c015894505ca0c1a063c2c711a206b403b80a705ce025c16781192a0a019c1d895cb05c656340c18a79018e09ec0128190818f00942b740a7858e36b203bc43500ee029c13681ad012e046416980d700ce031c65380cf081a16bca9584db0735033e32684ee818f06b404b811901ae031c8eb813b04660bba063c2d3081a031c2d74077814e09b407a81ad012e0464169806705ce30dc21a840d0b5e01dc063c0c7074e0e8452780cf2a55031e06b89ef059e009203bc2d30b5e329c03b891706da54ac16b8a4f09fe102a053c26d01ea025c0d68067046a031c05387a502e610d4095417385260b8c160412ba4ea06b404b811901ae0b2c012927500ee1d5c48b8675185e1a8c0b982fd087d029e11a826d24ea025c02f80c714c206b408c82d301ae09ac4958435059604ac05385ad09c904ae93a878d025503d613682db035a025c08c80d701ea0c2c2ce82cf05de1724277832085df0094165c49d13dd03d633285a305b615c4a8282d300ce167c2d082ef0cb60c4418480f5008e159411a84b501f6177c16382ca85df168403e42db8126529a0d7c37115122a040d78a90855f54141698cbd15da319411b8cce85535214100428f859e0b1c147809505422e1c0128b9f2ae6272455a851304ce11941b889cf16f60b8c154893714c50a3e16782a1086e00945f7423da182080c22f90ba84073d2c85f90c5002600b4859815f06b6541404982cf156e01fc3c68acc8403080410191b906b6467493690c2840700b48dc42018402080c2e691b8845b056c25d810a8427056c085420384020b4c80789c508c646e412791b300261122100d1b90026467416985ed0892117c8d941ed805a0d6a0f1c02d0b6107566578883194506fe073956b150d06de0168cda830300b4ab54179805a0dca0a2c4e3028905b60169210828b039cab58b968183005447b930d1bdd027e0ad865e80b300b42f64025aa0a049c05383370f164f7c0ca85f7036e06044d3850d004a05b403f8313156e2cac1088c1504e605e404f82d712461fac3f688290f8e0ab47a7825500b2525ca5a8c42813f09cc91c814b188604d40608c41028a02d4519809f09de1e8421485b7065d05161e582ae81830f2c060957f0f8e187a012c181134e051409380a7066e0b8c15486ab076a54642f281fb0e06009437c4181832a049c9ef81b70e821e2c2fb83cb028a029c19b86d305de01fc55b8c1529960b8ca7d8c431656201433484eb026a060462286b30a3e49ec2a24181a7be06dc3348d0b126e125413884d3104e1ef43984145824e029c19b87230d5a1c94a82878b028a532c17186c50b660cc419789a7040609540c081b780fe312a0cac08b2a6d060639c807f188619a43e5847b188105163c583cb27be1ab404580a7066e06040b6819501660cfc2fb8741182a09cc17789a70d86311498b87ed0fd21f1c2a281450cd20954a4b8c42832b312c6498bdd03c6309a0c0cab7159e078c555416d94f214344b5402582da00943e882e0804b) (ReplayFast.packedGroup 6 0xc1a03bc07700a60b4c03482cf095e0084031843501ce025c163826f086e037c1bc8dad008a0c9c1e7406380c610d2007c00f0899025e029950505a6211427684eb1e72551a031c227058e008405180a52ae609bc06e85bb00c61f5c4184077804210d403b8227014a028c163826f01ba36b40a38d1480ef008421a9573012609bc2dd8437008a3b0c78a86890d4d01b62258ca8804301dc05e80772ae602dc00880210aca089c1638097035a024c1678053019e0a94036902717de119428180db12422ab42de406daae602dc0618093019e01b41528011058e06b4029950507fe02d42c680db033611940df40db859e014c1738502816f01dc1638093017a033c064937d2712025c0d682cf00a6541421781bf0a06248405b93fd016e02f404980cf27120b1c064937d00a60b3ca829573085e06fc281812105ca04c401540cf858e0b3c02984af040a03f205ec2c7035a09bc05e81371b1902f617d86a6816f0be405b95730296251205bc2c71b1d02a625d81c680a709bc12282c7059e02a40298dad0f1a02dc9c1937104ce12ec25c8952816f09bc0548235058e03740298dad00c60b3c12284372b962b541d88025112616e4030814f01f20b84150828f12fe26a41be8317032d014e9c180a9041e08d49f882cf086a14ac02980d7004a45fc7c090b9230a4654019846a8167523483340a98f1a09bcac682cf058e4e0c05480b3086a0092054d2f70e364e0c150826f14c2563416380a90167572c0ec84ad086d02a607381ad2a0a10d42718145052e480c4958e0312f5027ea8284b9013e0c0402c81c6813f027c25c85a1097e02cc0e38359015102d620a83448167076c0338013005a255c0f68385049e32a420840a9897212fc0ed809f0966071c05481a512fa3ebc1b8855f04da0e74302848b157a0b3453a40a98c6e024427280fd03ce2a1c6b281e314f5027e25c84bf27064c1c0f581ed038e027c1b194870602078204fc5590e3612cc2ad81f309c21c7438c81f503e24e0c0f5937724ca12fc23e9215290e0c040f6838f03ee01ac085820102b613944ed81af00722e5a04cc09914ea0b4c24689e2813329dc2458a74811708f41008039201901ae0358f4a80ff001c01d40758b9a07b2035c06b1f063e340098f7908c2117c2298f1f1f123e1403a820f116d01ae7c6801303da01fca8285cd1e3e118c9b782991f1100e603f85951f1a0364035807f1f1a00e43b787a91d5501ae6a98463235e08b48da4039812a01fc7c680d9007201bc0358051073a09b48b6815f235d01fe04981ec80eb080419b83111b6e12e47c1404f82fa439a025c4c105a64e02018c031013d01264f584eb147d00be2ca90c4804f0aac15680b5017a169ca324007805a0b24acc804f00ea009c025800709ca119403f81cd03ea08ac2a84007809609b401682c9004e01d4027802f00920f54045860f07660bfc1808faf00fe306431185430db61b2c028823f0c0a197c9ee84fb0fde1ec469e821904ea09cc05a885d184e258c003407f805a0b4c23282b7051a0a2c0c1861b0af60064213875b0afd012e013804f005a0b24017804907aa022c31a8180804f01d40258049009e0e8c0169599059200bc1ea808b004e080403f826f1ef225fc8598eab08ca50943d3916329f62034a2f888480ff012c024804f0746009c100809500ea00bc1ea808b0e7e0f643fb87bd04da04b40858099005a183c4ca897700621814862402780ea013c02581d1267e0ecc04a802d059200bc02483d501160b4c3078dfb004e1804af0880713920d7c18e8a9513d6088c5554075805e013c02483d50116012c39f83a307b201d403f84f6813309c414f407f85a6140203ac07f04da00b403a82d30092541418e802f07aa022c025873f009e0e8c1ec87fd0f322134acc86d30c1e204c2728c190c46150c18082ff01321b2c7d78b2e813319e449f80990b9e05dc0d88b3b02a228a203fc02f00920f54045804f005a0b4c03f80ad2ad501fe027826f005e01241ea808b00ea541417882d30472012c39f83a307b21fe43ed802d05921b4c232916d04aa0f041c0837b29a6094c495813b02de4ebc58e826880eb00b43ad95db0092012c36982d3029210ea027c2d3142200b424684831736576c5ca404b80ea012c01687110c1e26843ce404b80ea01fc01682c92bb600bc02483d501160f14169880b14922e8464b8b4117be31e454c821f009e17ec3fc87fd0fea38543ed87c105b2095418c8c292b3209bc138834b06be30245698133063e012c0f7407f805a576c169853b1492120c63c407585a60fa40cf8a4880e3088405b9307188d012601680712bb60b44024407185a20b4c09c404985a612aa017c02d0691009e01d80270eaa05e49f98027807600b41698027148e12342418c8f2bb631da013c02f00764cec10d8aa50ffa21340548c030cd6086c55287fd109a02a43fb83a300760f5404588830f7a1fe443f87db10521e3c3ff87f50e7e1b4c1e282d304ee265c4cd8a43190a300c013809d27b631f414f82551d1e09c43568cd70a2e29541538376805f086c1ea803b00ea022c024834b0d6a2a943fa83a30e7e00b424c8f81232a164485c8eab0f52483c2b185c30d0a00ba024c03b07aa086c03a808b154a1fd43e0807114aa01fc1ea808b074600b412a826104da45b41d980490a42)) (q (ReplayFast.packedGroup 6 0x127c066881b08ca04b44d840118c02006c0088106807f1bbc020803e8347045cad680f4831f068c21b81a30182063c13680ff015a0744096804501b60d3c249843518a2136433b41a38182045c05681d1038a156a01dc03b089e120403640c18026566405681d1025a0d2c0038435033e01141a78301008a044c06084c509b2344c4808134833f10dc0034001800229ba01bc001006d01260008048833b00040f6408f8002023a0cdc0010585030600080c0801f003c38641978002247a0cac0010dd1064e0078256832300041f1418f800222920c3c0010afd06160008ce08303000437d417d8002190a0bdc00104fd044e000811282f300043644177801e0a220b9c0011859058e00082ba8213003c0844161801e163a0a8c00f0b95053e0008d688297000476e4149801e07fa0a3c001030d051600785c482830004379413f801e04fa09cc001246904de0008d8481130004044413580021322099c001253104ae00789ca824300046b2405b8002016a08dc00115b104660008d70822f00046a5411580023472083c00f1289040600088be81ff000420940fb80021c7a07cc001138103d600088f281e7003c30140e18002270a06fc00f13310376000856c81b7000440340d7801e045200bc00f002d033e000887c8193003c0c740c5801e1b02061c00f0fad02f6000947a8177003c32840b780024e8205ac001145d02c600093aa8157000405540ad800202b2057c00105a9029e0008238814b00044fa402b801e00aa051c00113c902560008a1c8127003c2c64091800227e203ec001146501de0008a1080db000451e40698002290a033c001148d018e00089f280c300044f1405380022802010c00113d1005600089f0801f0054000c093004201dc0008227001e4e2407080630189003e029843500024c1c010800f01fa106416f8106801f014c21a840700c20b3c0008053260e5414169884518aa086c031809500420cdc03e82c704da18ec259800f00ce122c240874917c2326c3dd84d5185601a41db93fb03a9019e31d8001260e5414169884518aa086c0518021066e019c15783f10caa32fc66888831989019e00093072a0a0b4c422802100260cdc237847f1f2e1d2c64e85150a4213546528cb304be01a2031c001260e47144da847f13a101860008053083202440834001859e01b4000802100fa018c030801305be1994331865300ce32a455e8ec3218a49b48cf406d85a60b3c03080b1004209b400980d705be0804035802f01750006010807d0c76018419b950505a60294000848b159a0e1c53b8435059e105cad682170a462b04570874b01fe01b45794001814a000402982cf2b5a02bc053848b00c20084a8282d306c251d2057c2d309163172053c0a7014a014c21a8417016a148c01083371f2d00060308021066e0b4c27480af059e000408040af814e0294010807d086a105c05a82cf09d20cdc169848b015e31aca5f866319a902d6052802100fa0b4c245890d16ba01b600b869d0d3e1964325806c814f0294010807d0c760cdc16980b50916014c21a95ad080e029c5a740b589da1d0c10e80a5004201f431d8061066e0b4c29189d3109621fc34c80b52b5a0b3c08040b58d06122c01082d306962732052c0a5004201f4030950505a62114057806909da024c25c801323d502be1b08020814f1d0c26a40a580c20b4c2918410812710dc029406180c24e0a029c2d300a600ea048c2df004101de25c807c80c30b4c03b8061007501de0298061804222ec03e405380c21f74029406180ee0184049809100420cdca828481158e31c410d88831729024e2408c7880c3018402980770f1a0084167958d0476101c04a80910e920cdca8289ab15a6322c64b8237190610842268b4107ea298a030c0530dc603240298021059e56340488077066e01f4163863b00c2025c0498804812f16d472c40938726249417b8432812301dc02982cf2a0a2adc2408c412b1a02540488b2b04221e3462587dd100a06d2048c54100420b3c5c38c4d0026311428d853925ca1c7423c948700fa0c045c14077a6e2014e13b805300c7008416f80a680a70b4c630809500420b3c009833705a6122c566922507e61d243fe87f70f321ef40318053008a010c05280fb163e074c65a873104e201dc22f8f932106056c8e64077aa922604448406381920b3c16980190106021c05195e101f631a465a87252641014e01082cf244a0cdc56683f30fea1f9c24582d301f602bc03185e900a5018e064822705c2081c0c581850476554468a8c4e80a7122c63e80af044e0b4c07d8021059e489419b8acd07e61fe43ed87f5019207ec0a08c030cda4e6416b805327824864211820b06ce129c04840538e920f1404a806117b217dc3dd85170bce308a010d50505a6014c167802104ee03eca5e8c610192018c1139389014a028c163809526fa01dc2458bd90f76308c1039269028201646488b4b07460ecc8b64077804201fa031c02100fe5414167805315360b4c01094bd01f6122c3a481d3167632d41ee80a10ffa1fd43fb87990f821ef43988271058e2f643dd8c23112209bc12a82b103d206c41da80f2801f028c0074021886a01dc064802100c63644ab98093059e0b1c13780611b5a037c21b80451d8626341ff83cf03be32a449c8083064e1c941768117123a) (q (ReplayFast.packedGroup 6 0x2b6a020c00115e500f60008aec80730004570403180022a9a017c00114ed00b60008ae880370004560401980022bd2008c051023d003e25e817080030b44000400780b6017c19581f880030b2408c8129007a001c21b8435001e1d6c99d9377244205140f881f30002006449f89b113f900060038437001e4cec9bb80ad0eb648840f894dd086a02ec008803d0252006c1c78055040600b4164809b09ca12b40a1800103b212ec44a401b82d2003a00cccab00321f3c079400f800e10d421b80bb007a0464164800f003608949408041009605f40178055069a36b4018402f82a6026c016860f005e080c01980390cbe3f5413681b080970b2408c803d000e10d4007801b044a01040568011005a139407e404193aa0d7c4fe401b801e001c21a8011258a006a018c00f00370d7c137400f800e10d421b801105920404136800f003626dc025803100ae021408d802d0c1e0d2c17f8040810b06dc07780191955015e0948119005a177c08d875504ba02341c6404b836a10da00dc04b003602b2025c00f000e00440168031164622bc08d4031802203f200dc00f0202001c21a843700220b240228129005a03fc07e80c101de030c1c7811b01c5003e080826d000e10d421b80bb002200f40948119013600b4307841d001e13840fd81f301fa012c02b801b01820114096817b12ee042402e86cb0061006e094803d00ae09b40038437017600b459181770bba073c7d786db02b612e400d4057927e02b40bb404b800e004407e8119001e13840fd8435083a040413685ff086e02ec01e8129005a0b242328511036a012c15e853f23d6015c0ad909105fe022c083807387fe03da02bc099014240da025c199000e004407e8119001e13840f981fb020202240708437009601cc5b2404b84e20cdc1c982f307ae1fdc3de829d05fe3ebc13680bb013600b43078595009603643f790511c2243d2025c09b1f5e09b4307859506021814833833d1fb23f8424d8fb0804f1a3c02b400f800e004401682c901f203f4080826d0bfe0cdc04480e1086e02ec09481190136183c1ff8401096a12cc251800f0d96052405a8bed0fea1f0401381a5010e012a013c271010a3ebc01387ef0c0a03641fe4101800e10d421b8011059209bc0ec84b302320684016864f01690386003801101c102ee01e8007033e02ec08088af002203f401682c90c461194008809b016a059c34a868f013e34e2080c19f036a02ec0038011005a04044ca80fc820302ec0038011013600b445780b5031e04cc34a8fa0817722bc01e8007033e1d6c0a28d0729ba0044094802d267648840f880bb02d2188c49f8101026505a63ad922103e64ddc0038435033e051408c8cab00321f3c0d640bb80d6015440f83ff0c61012e027868f164500f63a7816d0806012c04d802d0c1e02ec0b4803d0d960adc0cb826d05e60bfc7d781bd009e150c31186db09f64f7430285c110ba3f047e187cd0a91065e3a7816d032e06f651c80fc8203040424186a0832f100c05d803d056e0efc08c87c30096026c016860f2ad6013c3488563030221943d786231d563f3a04dc09b032e02b40de80068137026c0cb818f040200b40df8045019e17c20dfc02d23a600b493690e2837b004499d80fc837312ec84a4197800e004401681192072115c23191e723e2487c0de864501f9026e307807f002209bc01681c3032e40e40dc809b023206fc22b855705a246548f384a9020106e60168197207200441378119037e115c750875b081e479a0cbc437002209bc01680ad01fe06e41648197267607648ca84b3120a02d20e1c01104de070c05681b9044a4b120e1d4dd002206fe016903901fa115c25491e6837b00b460c41b98c1e10d403f41b5808a033a099c1331ef606747c041339f0216a4099805883671a3cac88f3f09e506c625a81708337051c0cd41af866602ba046c1fb011906b601689bc834b00b44ae419785920f0a0bcc60f052905de00984e4829300b4a524071843e01c201ec02d00790516016861a8267004c12c4129805a566208cc02d1371044613e831081ef0e4c0bb408d803a0232079c02d037103be016820c81cb0e7c248813281bf1d0430a40dd81de036e02c802d01b64b8c08b40db805a51340ce80d50bd653dc0a285d3022e03d408c817906764e5437880f681ab00b408840c9840642ea053c6290d9a024a006c00d0d61006e016860f0c46306436f85428023541421b802d002216c467595db0c021c44696801b086a09bc20384170592095406480e7014e2c942468100814f180400d802d1a5a1c44aed8ceb0b6210d4203841700220b2413782550192029c0b340c98112039406e82dd150e035420083ff154a12341d187f90fea4f2c41487c115ce2224064870f0292144c99c4011805a33acaed80890c02186c39b85b10e2234b400d8337086e10d41fd8407082e004407280dd05ba2a1c20083ff07be1234441809d0ff21ff4414881515ce032407981490872144c2334011805a10dc696801104da00b4aed86010c1e0d2c02080a7abc2036a020cfaf067a3e8406c80370bbe47b418086cb0fde4442008c0110c02006c083401182da1d743ad8129025a029c008874f0e3200b4066881b286e110c0cb82bd0f8a46d2008c0110c02006c0b6874f0eba037c17f87190e360b2413784351b5a) (ReplayFast.packedGroup 6 0xbec00a818f008249b401e81331f22057479a401585e600e49368171002a00f400c4015807e05d483387ad0f1205c40998f211e6a3e440ae83d3002900f69358be6807726444ca815b00b900de21a80f5082a026a017d505003100b651c80db097e0a02012c15f0d75008e002805e802f005c188401d81de125a00bd59d060d003e073813300ae1ac2005c437000b0b14002848f00fd00160028683024e01fc000807d001e01a451c80a507462a643fb87fb0f7a21ac005801701be17d40368cd7260e09c43988052802f2a643ff8a39014a0f1403f87410d0e18443478609012e023c28985590ab6574438d81f3274e0122005c00500fe01f41d180390002444400585bf048e4372007c5530161002e3a083d90ff221fc389869a800b000413780b1007200040058fa91ebe3d642ca800f00be0a8c002400f87c2016c035400b86c2018c03380b11472029403f8c4b00e20e8c07e84890fee31dc3de80bb04e2036414f400784de00060038a3900b200bc00e826d000e28e42a9800100161394311801700be0ae460c8023164605540d980ed027e09b400e863b002e1a9c02f800100164864007401d84da00040168025003a013c18284e4805f001c159803c805b0074000802d0072013a016c02d05f600740038a3900020164272401d800e0acc00e927500bd00b61838001003a05c401286af0031009601b8006802f4994003c017000e0076159805f075a0132003c0070016026c90c805f1b5a0d4c136800101b6018200bc0db0002139404d8007056636b402f81ab0305001e003813b0135001e00380db00021392003c0010016001c04d81870e0e063423b84751992034413680ff019a1cac03c8431008e127a003c2b302760e0c00e805f01fe02341f2800707990006000802f086d000602580d504da005c1598001005a509200bc26d0096002c01280bf0cb6005c0c98108804b00ec136804b060a010c04180250d61020e025803b04da010c1828171004a3e04073805782b60062021c057007709b401d802d19ea00ec93a80db029601744bf899502b2010201dc02f0096002c02f80e101aa00ec05680d7260e48640e482768077017c159800b12fe265401d9219015e057c4c8403b80be0acc4bf80ef005e002c90c810108ba072401d402f8096002c03a84b901060214136804300be03bc159817112fe264490c802f26620402042c26d008a012c056940b038a010c077932d026a1bb408340438096020c02284b90085020e25f804b84da012c0a58310809709b405681cb007205c400c843d10f6465c358919504f2039a021c0ab015a020c5b1403da4ca017a007c0ef020200f2005c00b0072152c00780ad008609b4182804a80f300e43578b570031018e93280b0801f010c136800f0226072c01c8171003210f443d926d22f1003e007826d0072152c463806182aa0062007c04304da002c01c854b03a2073c357800f0031010e01c854b132a139404380ab015a044c021819915262f4c02e879b1321002e136800b010e02ac02180ad017a152c18880b7038a018407980ef01c6044438c95a5061a50ec0018e6f0205018600580870156010c1888057877202b2005c0570a9600e427282f900c2017c01e82a301de03840278c190d221b2c0318079010a28e400581cf25c1002e01c818107823fd47e78fef06d21884059948d26a21e9c2b487b70f9a002c14140798a9600e4338803c80c700e460c83370d4e1c6401c84e505f2013c348808514720264092812302360f02030c54b07aa00e4027803d18321a4436584e5077201841898355068606043f18fcf0f5602ca030c54b058a00e460c8dad0c66013c01e8613066e1a441ea88650ee605541a340578072152c01e833700971abc020c171003100f6136956a8073036c01bca3900b100c60af8018805f01744ca815b015d00b601683af015900b61ac8021835602b40c4845b0e320e3c1628d810af608a4121826e803700a41188036803300540108019091a00f200cc015004200a404e8a3900b2006401c80410e72006c01780ad0a4e229c81b852b0059006e3b5822b004200e402080291472006400a809d00be03e400d8aa507464f2c3fc87f7005a1f6c3de818b09060a7c02582710c16034c66b935f02ae05bc12a8089011650740184039804200a451c8019002a0274932805f01f2006c55283a327961fe43fe87f7005a1f6c3cc87bd09060a7c02582710c16034c66b80c126be095422e8031007204f4336832305ae24dc02b88b927e600ba02dc3932b2d0086247801580b6018c51c809124ca028400a812100c201e401040a18146047c51c80910242018405680590142043a090c05b260e018a08fc05b00c7122c031411b82a20e42006c6b1003e0034349908c8133065404c41198dae3eb208bc2a300bd024e1438092822b43348a78ddb2391000600081ae821300040cd41078002068a080c0010c0d03fe00081908053000401440fd8002176a07cc0010bc503de000836e81eb00040b940f38002058a01dc001007503be000814e81c700040a340e180020502060c001027102ee0008136816b000409040b18002045a057c0011089029600081148137000407a409980021b62046c001057d022e0009584811300046074085800202c202fc001015d016e00080a480af0004558404b8002)))) (q (q (ReplayFast.packedGroup 5 0x4c00180330016157c100824b0f5a1e248ac903923da007400f81b8803b40e423191f0803712e425d830e801709b40098eab0f52483c00e8303001612ec009826d00123aac3d4920f0606006c14d84630286444a00fc15b01d100760018009061e0d8419b8663013d006e88291bd067246ba005d033207a0ce47ef4009831e004c18082ff1f5e09443d5885b0012000c7d68fa91eea38347d040098602004c17f8faf04a21ea490787ad0ef61e243d3920d0006002c17f830104da0d640098008801b1e9c906800c801747b48ac8899212900260049117003e00448f74009801600240069110802f4144006c1172909002e8288339211d000e006800b0036007400182f506be005c98380b4802f01d40228019019e00ea001c00b001a006c00e800300be09bc199826504c204b402280e1018602f400b400386b200840a58a7304520c4438d807b010218b40fe8e2700050076056801a802f0c4400b85a1014e0e3a00dc00d0036004c17a82f704da0d647d7805f04a20a8c3d3920d005a007460680b4803b003400d801304da0d6402f82a305ee0bd47d782510f4e483400e802d8abe1904a42839c803b002c006801b05ea0bdc136835900be004c1a5835f06c20cdc16b804102620ffc00c80b5147200b400e80f100aa13ac17582e904922acc12d80cb050a04ac0b0402d9472002c1ff813106e23ebc12887a7241a0a8c18d904d005a00bc018805505d6024a018c2a900d500be7d785a503ca01447d0402d854609247d080550551006e006800b003604b438581da8037002c006956f04de00041b8801b05fa12e40b5838500623c9200dc00b033a002c0068311096a22bcab7826f000200bc016805f1b5a565c4ce8a870036039a016c4bb005a011c0008255058a099413180150e7616245bb8b93178a2a445d08073017100be005826f00020034188802d096a22bcab782e301de48c4acb803d150e46ba00ec21300d50036005819d05e609bc00082fb05f20c6c12687ab0fc6003409986b101ce056c017400d82e21a9c137801507aa0034189826f0002499400d400d86820d0c006815902ba33fa00ac0010039002e01f800b007e0b1400a835f06960d8419b82d7086e0106014817900ee2dbc5c38b9f15061a349d4831e802b00fc162801500820bf499b826f00023b5c19a824d0f56216c1308043026645ec8bb814d0381010e3538496808300fc137826104ca0ccc16282a3002a0c44316817104de000402084371505010676b817f0f4e1edc020867b00860904062917080873b5c8bc80418cba2dd201fc03f06b2017a01fc015000e017c93a80b4807b0394014401585f2) (ReplayFast.packedGroup 4 0x12dc00d40118012005c137864f0d4e10dc00e400d802e00cc549800d20ce1eb43bd801124da47040dd91cc80372a4c83387a70f9a002413780010006453c8cf811523920dac312913306260ccc6d64017801600cc00484bf04de094400080170f5a1ea43bd920f0c9e1a9c00d801f01b2025200fd0392066158c0af848f00dd00760008b9e8037002400584bf0c9e00cc12887ab10b646540e09196802f002c25f8009000606141844011a3da191c8ef400d80660024137800104961ea490787ad0ef61e9c40691950b2a46548bf80eb01cd002e0048171003200944584009a4da004c0048f9300660d641368a9323a6442c00690668013004c00180090016006c008814b00d63ea400185951eea0a446ae40118016052c004800300360044100826d002644548f691f1212a01440ad81a707290046005814b002609b40048eab0f5a1dec00887890f4e48341ac801d002e056c08684f122250076009826d00123aac3d6877b0022000c2ca9155211e00748f540118216441400891ae803b069c708400b8026002c7d480130012002c320835f06c20d6419b80030c561eac42d87f11e4e3dd400e8105060612ec7d6862100d63e9438281a902320eac1d4845101ee0da40b28566803b000c00580131eea3c9c004859500d623bc7a0400b8012)) (q (ReplayFast.packedGroup 3 0xc0c17f8009000a052c0054005800a003451c812d1009002e136805f00160ad417f830306c20d7c01b8a39003204b402a80f1025e047414284eb0056019455980270abd002e136805f06060bfc17a812d025e04740058a4d0a99002e02a94a7071500260008201019201ac66090c7006a165a001c0090002000c7ac400986be0062001c00121ba0e5c000c039000200240058133000602b4996801102960c1a008c019030a21ea000c0390002002c0634001801209bc000800b0266004425f86a7005202d493280ef091e03ea008c009001604cc0b8887b003100364578a7a801700e493680170066002c0088305001a) (q (ReplayFast.packedGroup 1 0x374007814b015210da002c8d10006008c014826f04aa03bc5c38a8316de2e7c10d957d28264f6a001c8d1002a09ba000c359000243741af805f0006) (ReplayFast.packedGroup 0 0x106b20004932800701690006a82800300260002001c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32683 : (runProg 6 (evenMask 217) (s32683,get4 s32683 0) p32683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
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
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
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
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h54 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z6979 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R Z4758 u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1753 106),(R Z5611 u36 36),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2840 127),Z6256,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7134 u116 116),(R u65 Z221 65)⟩,⟨Z1048,(R Z4941 u86 86),Z1048,Z1048⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5777 u36 36),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3068,(R Z6551 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),Z4158,(R Z7348 u108 108),(R u65 Z452 65)⟩,⟨(R u90 Z1327 90),(R (R Z5078 u36 36) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2326,(R Z5990 u68 68),Z2326,Z2326⟩,⟨Z3226,(R Z6695 u54 54),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z634 15),Z4540,(R Z7662 u108 108),(R u15 Z634 15)⟩,⟨Z1481,(R Z5360 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2533 113),Z6112,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R (R Z6827 u54 54) u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,(R Z7007 u54 54),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z4805,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,(R Z5664 u36 36),Z1809,Z1809⟩,⟨(R u49 Z2921 49),Z6307,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3886,(R (R Z7183 u82 82) u108 108),(R u38 Z267 38)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4983,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u106 Z2110 106),Z5827,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6580,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4270 u86 86),Z7424,(R u90 Z497 90)⟩,⟨Z1366,Z5130,Z1366,Z1366⟩,⟨(R u38 Z2362 38),(R (R Z6019 u68 68) u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3252 127),(R Z6721 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,(R Z4578 u36 36),(R Z7703 u54 54),Z682⟩,⟨Z1514,(R (R Z5381 u36 36) u86 86),Z1514,Z1514⟩,⟨(R u113 Z2575 113),(R Z6160 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R (R (R Z6876 u54 54) u68 68) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7042 u82 82),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4863 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z5709 u36 36),Z1911,Z1911⟩,⟨(R Z2987 u26 26),Z6436,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4046,(R Z7244 u82 82),(R u15 Z320 15)⟩,⟨Z1171,Z5009,Z1171,Z1171⟩,⟨(R (R u106 Z2183 106) u108 108),Z5860,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3152 127),(R Z6620 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4326,(R (R Z7486 u54 54) u116 116),(R u79 Z543 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5156 u36 36),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2401,Z6042,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R (R Z6746 u54 54) u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z708,Z4682,(R Z7739 u54 54),Z708⟩,⟨(R Z1550 u86 86),(R Z5415 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2668 u36 36),(R Z6195 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3536,(R Z6902 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,Z7108,(R u65 Z129 65)⟩,⟨(R u84 Z948 84),Z4896,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5743,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u90 Z3009 90),(R Z6514 u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4106,(R (R Z7288 u54 54) u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1260 u26 26),Z5044,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2238 u108 108),(R Z5935 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3202 u54 54),Z6671,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z586,Z4470,Z7634,Z586⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5192,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6082 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3316,(R Z6780 u68 68),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R Z7806 u54 54),(R u15 Z727 15)⟩,⟨(R u88 Z1643 88),Z5484,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2750,(R (R Z6222 u82 82) u116 116),Z2750,Z2750⟩,⟨Z3582,Z6931,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z6984,(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R Z4784 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,(R Z5616 u36 36),Z1783,Z1783⟩,⟨(R u127 Z2850 127),Z6270,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,Z7151,(R u65 Z232 65)⟩,⟨Z1069,(R Z4947 u86 86),Z1069,Z1069⟩,⟨(R u40 Z2040 40),(R Z5781 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3080,Z6556,Z3080,Z3080⟩⟩,⟨⟨(R Z480 u26 26),Z4174,(R Z7357 u108 108),(R Z480 u26 26)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5084 u86 86),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2342,(R Z5999 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R (R Z6702 u54 54) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4550,(R Z7678 u108 108),(R u79 Z647 79)⟩,⟨Z1494,(R Z5365 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6130,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z6835 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7015,(R u65 Z32 65)⟩,⟨(R u79 Z787 79),(R Z4828 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1815,(R Z5671 u36 36),Z1815,Z1815⟩,⟨(R u113 Z2943 113),(R Z6330 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3978,(R (R Z7197 u82 82) u108 108),(R Z295 u102 102)⟩,⟨Z1145,Z4991,Z1145,Z1145⟩,⟨(R u106 Z2116 106),Z5831,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6588,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z4282 u86 86),Z7440,(R u106 (R u90 Z501 90) 106)⟩,⟨Z1382,Z5137,Z1382,Z1382⟩,⟨(R Z2371 u42 42),(R Z6025 u68 68),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3256 127),(R Z6730 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,(R Z4584 u36 36),(R Z7721 u54 54),Z691⟩,⟨(R Z1525 u26 26),(R Z5394 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2596 49),Z6167,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3489,(R (R (R Z6881 u54 54) u68 68) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3759,(R Z7052 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4867 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5714 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2992,Z6448,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),Z4062,(R (R Z7252 u82 82) u108 108),(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5015 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2187 106),Z5865,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3163 127),Z6627,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4338,Z7577,(R u79 Z551 79)⟩,⟨(R u90 Z1421 90),Z5169,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6058,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z6752 u68 68) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z713,Z4694,(R Z7757 u54 54),Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5438,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6202 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3542,(R (R Z6912 u82 82) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,Z7114,(R Z163 u36 36)⟩,⟨(R u84 Z952 84),(R Z4905 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z5749,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R Z6526 u54 54),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4113,Z7294,(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),Z5048,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2249,(R Z5958 u68 68),Z2249,Z2249⟩,⟨Z3212,(R Z6676 u108 108),Z3212,Z3212⟩⟩,⟨⟨Z591,Z4490,Z7639,Z591⟩,⟨Z1447,(R Z5324 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6087,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z6785 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),Z4740,(R (R Z7843 u108 108) u116 116),(R u15 Z732 15)⟩,⟨Z1655,Z5504,Z1655,Z1655⟩,⟨(R Z2801 u86 86),(R Z6230 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3591,(R Z6941 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z6990 u54 54),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R Z4789 u36 36) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),Z5648,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u40 Z2865 40),Z6278,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R Z7168 u54 54),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R Z4951 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2050 40),(R Z5785 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3086,(R Z6562 u54 54),Z3086,Z3086⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4186,(R (R Z7390 u54 54) u108 108),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5089,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2347,(R Z6008 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z6710 u54 54),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4568 u36 36),(R Z7682 u116 116),(R u79 Z658 79)⟩,⟨Z1499,(R Z5371 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6140,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R (R Z6843 u68 68) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R (R Z7028 u108 108) u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),Z4848,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5698,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2953 113),(R Z6344 u54 54),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4002,(R Z7226 u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),Z4999,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2169 106),Z5835,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3126 63),Z6598,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z512,(R Z4299 u86 86),(R Z7448 u108 108),Z512⟩,⟨Z1390,Z5145,Z1390,Z1390⟩,⟨(R u106 Z2380 106),Z6030,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3260 127),(R Z6736 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,Z4634,(R Z7726 u108 108),Z695⟩,⟨Z1530,(R Z5405 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2610 49),(R Z6174 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7066 u54 54),(R u1 Z91 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4880,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1923,Z5727,Z1923,Z1923⟩,⟨(R u90 Z2998 90),Z6472,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4081 u36 36),(R (R Z7263 u54 54) u82 82),(R u79 Z344 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5019 u36 36),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2198,Z5870,Z2198,Z2198⟩,⟨Z3175,(R Z6656 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z562,Z4366,Z7596,Z562⟩,⟨(R u84 Z1425 84),Z5183,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6064,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z717,Z4710,(R Z7764 u54 54),Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5460,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6211 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,(R Z6916 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3842,Z7120,(R (R Z167 u20 20) u36 36)⟩,⟨Z1023,(R Z4911 u36 36),Z1023,Z1023⟩,⟨Z2016,(R Z5763 u36 36),Z2016,Z2016⟩,⟨(R u127 Z3049 127),Z6538,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4120,(R Z7305 u54 54),(R u65 Z434 65)⟩,⟨Z1287,Z5053,Z1287,Z1287⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5964 u68 68) u82 82),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3218,(R (R Z6682 u54 54) u108 108),Z3218,Z3218⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4502,Z7644,(R (R Z615 u68 68) u108 108)⟩,⟨Z1465,(R Z5348 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R Z6095 u54 54),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R Z6807 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z4746,(R (R Z7849 u54 54) u116 116),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5596,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6236,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3602,Z6960,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R Z6999 u54 54),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4795 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1798,Z5659,Z1798,Z1798⟩,⟨(R u88 Z2900 88),(R Z6288 u54 54),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z261,Z3881,(R Z7172 u54 54),Z261⟩,⟨Z1084,Z4962,Z1084,Z1084⟩,⟨(R Z2104 u42 42),Z5823,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3094,Z6568,Z3094,Z3094⟩⟩,⟨⟨(R u90 Z491 90),(R Z4262 u86 86),Z7411,(R u90 Z491 90)⟩,⟨Z1349,Z5123,Z1349,Z1349⟩,⟨Z2352,(R (R Z6012 u68 68) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,(R Z4574 u36 36),Z7689,Z671⟩,⟨Z1504,(R (R Z5377 u36 36) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2550 49),(R Z6152 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R Z6862 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,(R (R Z7034 u54 54) u116 116),(R u1 Z41 1)⟩,⟨Z810,Z4857,Z810,Z810⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨Z2961,Z6414,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z314 15),Z4018,(R (R Z7236 u54 54) u82 82),(R u15 Z314 15)⟩,⟨(R u88 Z1161 88),Z5004,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2179 106),Z5855,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3138 63),(R Z6611 u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4307 u86 86),(R (R Z7480 u108 108) u116 116),(R u15 Z529 15)⟩,⟨Z1400,(R Z5152 u36 36),Z1400,Z1400⟩,⟨(R u106 Z2387 106),(R Z6035 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3265 63),(R Z6740 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,Z4644,(R (R Z7730 u54 54) u116 116),Z704⟩,⟨(R u90 Z1538 90),(R Z5409 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2635 113),(R Z6188 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R Z6898 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R Z7080 u54 54),(R u1 Z104 1)⟩,⟨Z935,Z4891,Z935,Z935⟩,⟨(R u38 Z1929 38),Z5738,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u106 Z3005 106),(R Z6482 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u40 Z366 40),Z4092,(R (R Z7283 u82 82) u108 108),(R u40 Z366 40)⟩,⟨Z1247,Z5032,Z1247,Z1247⟩,⟨Z2230,(R Z5887 u82 82),Z2230,Z2230⟩,⟨(R Z3198 u54 54),(R Z6663 u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z579,(R Z4432 u36 36),(R (R Z7630 u54 54) u116 116),Z579⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5188,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6072,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3297 127),(R (R (R Z6762 u54 54) u68 68) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z721,Z4720,(R Z7774 u54 54),Z721⟩,⟨(R Z1628 u24 24),(R Z5469 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,Z6926,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3849,(R Z7125 u116 116),(R u1 Z206 1)⟩,⟨Z1031,Z4919,Z1031,Z1031⟩,⟨(R Z2027 u104 104),(R Z5767 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),Z6547,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,Z7332,(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),(R Z5073 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2314,(R Z5978 u68 68),Z2314,Z2314⟩,⟨Z3222,(R Z6687 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z621 15),Z4524,(R Z7650 u54 54),(R u15 Z621 15)⟩,⟨Z1471,(R Z5352 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z6102 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3355,(R Z6818 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z746 79),Z4750,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5604,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2820 63),Z6248,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3616,Z6971,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z6980 u54 54),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4762,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1758 106),(R Z5613 u36 36),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u127 Z2846 127),Z6260,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R Z7135 u54 54),(R u65 Z225 65)⟩,⟨Z1049,(R (R Z4942 u36 36) u86 86),Z1049,Z1049⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5778 u36 36),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z3071,(R Z6552 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z455,Z4168,Z7349,Z455⟩,⟨(R u90 Z1330 90),(R Z5080 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2329,(R Z5991 u68 68),Z2329,Z2329⟩,⟨Z3227,(R Z6696 u54 54),Z3227,Z3227⟩⟩,⟨⟨Z643,Z4542,Z7663,Z643⟩,⟨Z1482,(R Z5361 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z6120,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z6829 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,Z7010,(R u65 Z29 65)⟩,⟨(R u15 Z768 15),Z4809,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1812,(R Z5668 u36 36),Z1812,Z1812⟩,⟨(R u49 Z2929 49),Z6310,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z275,Z3903,(R (R Z7186 u54 54) u82 82),Z275⟩,⟨Z1129,Z4986,Z1129,Z1129⟩,⟨(R u106 Z2112 106),Z5828,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3119 u116 116),(R Z6582 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4271 u86 86),(R Z7429 u108 108),(R u106 Z498 106)⟩,⟨Z1367,Z5134,Z1367,Z1367⟩,⟨(R u38 Z2363 38),(R (R Z6020 u68 68) u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3253 127),(R (R Z6726 u68 68) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R Z4579 u36 36),Z7708,Z688⟩,⟨Z1515,(R Z5391 u86 86),Z1515,Z1515⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6163 u54 54),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3464,(R (R Z6877 u68 68) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,(R Z7043 u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4864 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z5711 u36 36),Z1912,Z1912⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6438 u116 116),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z4050,(R (R Z7245 u82 82) u116 116),(R u79 Z328 79)⟩,⟨Z1181,Z5010,Z1181,Z1181⟩,⟨(R (R u106 Z2184 106) u108 108),Z5862,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3153 127),(R Z6622 u54 54),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4327,(R Z7488 u54 54),(R u79 Z544 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5166,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6043,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6747 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,Z4686,(R Z7745 u116 116),Z710⟩,⟨Z1553,(R Z5416 u86 86),Z1553,Z1553⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6196 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3538,(R Z6904 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,Z7109,(R u65 Z130 65)⟩,⟨(R u84 Z949 84),Z4898,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5745,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6516 u108 108),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z406,Z4107,(R (R (R Z7290 u54 54) u82 82) u116 116),Z406⟩,⟨(R u90 Z1262 90),Z5045,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2240 u108 108),(R Z5947 u54 54),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3203 u54 54),Z6672,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z588,(R Z4475 u36 36),Z7635,Z588⟩,⟨(R u90 Z1436 90),(R Z5314 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2509 49),(R Z6083 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z6782 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),Z4733,(R (R Z7810 u54 54) u108 108),(R u15 Z728 15)⟩,⟨(R u88 Z1646 88),Z5495,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2781,(R (R Z6226 u54 54) u82 82),Z2781,Z2781⟩,⟨Z3585,Z6933,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z6987 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R Z4786 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1785,Z5630,Z1785,Z1785⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R Z7163 u108 108),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),(R Z4948 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5782 u36 36),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3082,(R Z6558 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R Z481 u42 42),Z4176,(R Z7360 u54 54),(R Z481 u42 42)⟩,⟨(R u90 Z1337 90),(R Z5085 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2343,(R Z6000 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R (R Z6703 u54 54) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4551,(R (R Z7679 u108 108) u116 116),(R u79 Z648 79)⟩,⟨Z1495,(R Z5367 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6132,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R (R Z6836 u68 68) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7024 u116 116),(R u65 Z34 65)⟩,⟨(R u79 Z788 79),Z4836,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,Z5683,Z1817,Z1817⟩,⟨(R u113 Z2946 113),(R Z6332 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z3986 u86 86),(R Z7198 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R Z4992 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2135,Z5832,Z2135,Z2135⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6590 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4290 u86 86),(R Z7441 u116 116),(R u90 Z502 90)⟩,⟨Z1387,(R Z5138 u36 36),Z1387,Z1387⟩,⟨(R u106 Z2375 106),(R Z6026 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3257 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R Z4586 u36 36),(R Z7723 u108 108),Z692⟩,⟨(R Z1526 u26 26),(R Z5395 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2597 49),Z6168,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R (R Z6882 u68 68) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z7057,Z88⟩,⟨(R (R Z885 u20 20) u26 26),Z4877,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1919 u102 102),(R Z5715 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u106 Z2994 106),Z6454,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4072,(R (R Z7254 u82 82) u116 116),(R u79 Z340 79)⟩,⟨(R u88 Z1216 88),(R Z5016 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5866,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3164 127),Z6628,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4346,Z7584,(R u79 Z555 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5178,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6059,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z714,Z4696,(R (R Z7760 u108 108) u116 116),Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5439,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z6203 u82 82),Z2700,Z2700⟩,⟨Z3543,(R Z6913 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3829,(R Z7115 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨Z969,Z4908,Z969,Z969⟩,⟨(R u40 Z1978 40),Z5750,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3025 63),Z6532,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4114,Z7295,(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z5049,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2252,(R Z5960 u68 68),Z2252,Z2252⟩,⟨Z3213,(R (R Z6678 u108 108) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R Z612 u68 68),Z4494,(R Z7640 u116 116),(R Z612 u68 68)⟩,⟨Z1452,(R Z5340 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6088,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R Z6788 u68 68) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),(R Z4741 u36 36),(R (R Z7844 u54 54) u108 108),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5506,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6231 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3593,Z6942,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z6991,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z4791 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),Z5650,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u40 Z2876 40),Z6280,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z244,Z3878,Z7169,Z244⟩,⟨Z1075,Z4955,Z1075,Z1075⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5786 u36 36),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z3087,(R Z6563 u54 54),Z3087,Z3087⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4188,(R Z7393 u54 54),(R (R Z485 u26 26) u42 42)⟩,⟨Z1341,Z5098,Z1341,Z1341⟩,⟨Z2348,(R (R Z6009 u68 68) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z6711 u54 54),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4570 u36 36),(R Z7683 u54 54),(R u79 Z659 79)⟩,⟨Z1500,(R Z5372 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2544 49),Z6147,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3441,(R (R Z6846 u54 54) u68 68),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3727,(R (R Z7029 u54 54) u108 108),(R u1 Z38 1)⟩,⟨(R u79 Z792 79),(R Z4849 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5700,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2955 113),Z6404,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4006,(R Z7227 u82 82),Z300⟩,⟨(R u88 Z1156 88),Z5000,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2170 106),Z5836,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3127 63),Z6600,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4300 u86 86),(R Z7451 u54 54),(R u15 Z518 15)⟩,⟨Z1392,Z5146,Z1392,Z1392⟩,⟨(R u106 Z2381 106),Z6031,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3261 127),(R Z6737 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,Z4636,(R Z7727 u116 116),Z696⟩,⟨(R u90 Z1532 90),(R Z5406 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2632 113),(R Z6182 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,Z6889,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,Z7067,(R u1 Z92 1)⟩,⟨(R Z889 u26 26),Z4881,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5728,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6474 u108 108),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4082 u36 36),(R (R Z7267 u82 82) u108 108),(R u79 Z346 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5020 u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2212,Z5871,Z2212,Z2212⟩,⟨Z3177,Z6659,Z3177,Z3177⟩⟩,⟨⟨Z565,Z4422,Z7611,Z565⟩,⟨Z1426,Z5185,Z1426,Z1426⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨(R u127 Z3294 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z718,Z4714,(R (R Z7766 u54 54) u116 116),Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),(R Z6212 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,Z6917,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z194,Z3843,Z7122,Z194⟩,⟨Z1025,Z4916,Z1025,Z1025⟩,⟨Z2019,(R Z5764 u36 36),Z2019,Z2019⟩,⟨(R u127 Z3050 127),Z6539,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4126 u86 86),Z7321,(R u65 Z437 65)⟩,⟨(R u90 Z1315 90),Z5054,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5966 u68 68),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3219,(R (R Z6683 u54 54) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4506,(R Z7647 u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1468,(R Z5349 u86 86),Z1468,Z1468⟩,⟨(R u113 Z2526 113),(R Z6096 u54 54),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R (R Z6813 u68 68) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),Z4747,(R (R Z7852 u54 54) u116 116),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5598 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,Z6242,Z2806,Z2806⟩,⟨Z3613,(R Z6966 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,Z7000,(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z4796 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1799,Z5660,Z1799,Z1799⟩,⟨(R (R Z2906 u104 104) u116 116),Z6290,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u38 Z262 38),Z3882,(R Z7173 u82 82),(R u38 Z262 38)⟩,⟨Z1093,Z4963,Z1093,Z1093⟩,⟨(R Z2105 u42 42),Z5824,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3096,Z6570,Z3096,Z3096⟩⟩,⟨⟨(R u106 Z492 106),(R Z4263 u86 86),Z7412,(R u106 Z492 106)⟩,⟨Z1355,Z5125,Z1355,Z1355⟩,⟨(R u38 Z2356 38),(R Z6015 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3249 127),(R Z6716 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z676,(R Z4575 u36 36),(R Z7692 u108 108),Z676⟩,⟨Z1508,(R (R Z5378 u36 36) u86 86),Z1508,Z1508⟩,⟨(R u49 Z2551 49),Z6156,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R (R Z6872 u54 54) u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7035 u116 116),(R u1 Z42 1)⟩,⟨Z811,Z4858,Z811,Z811⟩,⟨(R u38 Z1873 38),Z5705,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),Z4030,(R Z7238 u82 82),(R u15 Z315 15)⟩,⟨(R u88 Z1162 88),Z5006,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2180 106),Z5856,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3139 63),(R Z6612 u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4308 u86 86),(R (R Z7481 u54 54) u108 108),(R u15 Z530 15)⟩,⟨Z1401,(R Z5153 u36 36),Z1401,Z1401⟩,⟨Z2390,(R Z6036 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R (R Z6743 u68 68) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,Z4646,(R Z7731 u116 116),Z705⟩,⟨(R u90 Z1539 90),(R Z5412 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2636 113),(R Z6190 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3527,(R Z6899 u54 54),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7081,(R u65 Z126 65)⟩,⟨(R Z939 u20 20),Z4892,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u38 Z1931 38),Z5739,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u90 Z3006 90),Z6490,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z374 u24 24),Z4098,(R (R (R Z7284 u82 82) u108 108) u116 116),(R Z374 u24 24)⟩,⟨Z1248,Z5033,Z1248,Z1248⟩,⟨Z2235,Z5891,Z2235,Z2235⟩,⟨(R Z3199 u54 54),(R Z6667 u54 54),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z580,Z4450,(R Z7631 u116 116),Z580⟩,⟨(R u90 Z1432 90),Z5189,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6078,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3298 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z722,Z4722,(R (R Z7789 u54 54) u108 108),Z722⟩,⟨Z1629,(R Z5470 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2743 113),(R Z6218 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R Z6927 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3854,(R Z7126 u54 54),(R u1 Z211 1)⟩,⟨Z1032,Z4920,Z1032,Z1032⟩,⟨(R Z2028 u104 104),(R Z5774 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R Z7338 u108 108),(R u65 Z447 65)⟩,⟨(R u90 Z1321 90),(R Z5075 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2317,(R Z5980 u68 68),Z2317,Z2317⟩,⟨Z3223,(R Z6688 u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z622 15),Z4534,Z7651,(R u15 Z622 15)⟩,⟨Z1478,(R (R Z5353 u36 36) u86 86),Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z6104 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z6819 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R Z4752 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z5605,Z1712,Z1712⟩,⟨(R u63 Z2826 63),Z6250,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,Z6972,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z6981,(R u1 Z6 1)⟩,⟨(R u79 Z752 79),Z4766,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1761 u102 102),(R Z5614 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2847 127),Z6262,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3864,Z7136,(R u65 Z226 65)⟩,⟨Z1063,(R Z4944 u86 86),Z1063,Z1063⟩,⟨(R u40 Z2038 40),(R Z5779 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3073,Z6554,Z3073,Z3073⟩⟩,⟨⟨Z459,Z4170,(R Z7351 u54 54),Z459⟩,⟨(R u90 Z1333 90),(R Z5082 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2338,(R Z5992 u68 68),Z2338,Z2338⟩,⟨Z3228,Z6699,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z645 79),Z4544,(R Z7665 u54 54),(R u79 Z645 79)⟩,⟨Z1491,(R Z5362 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z6124,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,(R Z6831 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7013 u116 116),(R u65 Z30 65)⟩,⟨(R u79 Z785 79),Z4811,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1813,(R Z5669 u36 36),Z1813,Z1813⟩,⟨(R u49 Z2932 49),Z6311,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z284,Z3915,(R Z7191 u82 82),Z284⟩,⟨Z1141,Z4987,Z1141,Z1141⟩,⟨(R u106 Z2113 106),Z5829,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3120 u108 108),(R Z6584 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4274 u36 36) u86 86),(R Z7432 u54 54),(R u90 Z499 90)⟩,⟨Z1369,Z5135,Z1369,Z1369⟩,⟨Z2364,(R (R Z6022 u54 54) u68 68),Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z6727 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R Z4580 u36 36),(R Z7709 u116 116),Z689⟩,⟨Z1516,(R Z5392 u86 86),Z1516,Z1516⟩,⟨Z2594,(R Z6164 u54 54),Z2594,Z2594⟩,⟨Z3465,(R (R Z6879 u54 54) u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R (R Z7048 u82 82) u108 108),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4865 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,(R Z5712 u36 36),Z1913,Z1913⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6444 u54 54),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4058 u86 86),(R (R Z7246 u54 54) u82 82),(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5011,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5863,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3154 127),(R Z6623 u54 54),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4330 u36 36),Z7567,(R u79 Z545 79)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5167,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6050,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z6749 u68 68) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z711,Z4688,(R Z7746 u54 54),Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6198 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3539,(R Z6906 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3800,Z7110,(R Z139 u68 68)⟩,⟨(R u84 Z950 84),Z4899,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u38 Z1942 38),Z5747,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6519,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4108,(R (R Z7291 u82 82) u116 116),(R u1 Z408 1)⟩,⟨(R u90 Z1264 90),Z5046,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2241,(R Z5954 u68 68),Z2241,Z2241⟩,⟨Z3208,(R Z6674 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z589,(R Z4476 u36 36),Z7637,Z589⟩,⟨(R u84 Z1438 84),(R Z5315 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2511 49),(R Z6084 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z6783 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R Z4735 u86 86),(R Z7813 u54 54),(R u15 Z730 15)⟩,⟨(R u88 Z1647 88),Z5497,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2790,(R (R Z6227 u54 54) u82 82),Z2790,Z2790⟩,⟨Z3587,Z6935,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z6988,(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R Z4787 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),Z5639,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2855,(R Z6274 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R (R Z7164 u108 108) u116 116),(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R Z4949 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5783 u36 36),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3083,(R Z6559 u116 116),Z3083,Z3083⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4178,(R Z7368 u54 54),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5086 u86 86),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2344,(R Z6006 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R (R Z6704 u54 54) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4552,(R (R Z7680 u54 54) u108 108),(R u79 Z656 79)⟩,⟨Z1496,(R Z5369 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6136,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R (R Z6837 u54 54) u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R Z7025 u54 54),Z35⟩,⟨(R u79 Z789 79),Z4838,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5694,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2947 113),Z6336,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3990,(R (R Z7199 u82 82) u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1151 u24 24),Z4997,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2167 106),Z5833,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3124,(R Z6594 u54 54),Z3124,Z3124⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4294 u86 86),(R Z7442 u54 54),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1388,Z5140,Z1388,Z1388⟩,⟨Z2377,(R Z6027 u68 68),Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z6733 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R Z4588 u36 36),(R (R Z7724 u108 108) u116 116),Z693⟩,⟨(R u90 Z1527 90),(R Z5396 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2598 49),(R Z6170 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R (R Z6883 u54 54) u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R Z7063 u108 108),(R u1 Z89 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4878,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z1920 u102 102),(R Z5716 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u90 Z2995 90),Z6456,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4074,(R (R Z7255 u54 54) u82 82),(R u79 Z341 79)⟩,⟨(R u88 Z1218 88),(R Z5017 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z6654 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4354,Z7587,(R u79 Z556 79)⟩,⟨(R u90 Z1423 90),Z5179,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z715,Z4706,(R (R Z7761 u54 54) u108 108),Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5444 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6204 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R (R Z6914 u82 82) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3830,(R Z7116 u54 54),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4909,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2003,Z5751,Z2003,Z2003⟩,⟨(R u63 Z3037 63),Z6534,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4116,Z7296,(R u1 Z420 1)⟩,⟨Z1274,Z5051,Z1274,Z1274⟩,⟨Z2261,(R (R Z5962 u68 68) u82 82),Z2261,Z2261⟩,⟨Z3214,(R (R Z6679 u108 108) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4498,(R Z7641 u54 54),(R (R Z613 u68 68) u108 108)⟩,⟨Z1456,(R Z5341 u86 86),Z1456,Z1456⟩,⟨(R u49 Z2518 49),(R Z6090 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R (R Z6791 u54 54) u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z738 15),Z4743,(R (R (R Z7846 u54 54) u108 108) u116 116),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6232 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3594,(R Z6943 u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z6996 u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R Z4793 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1796,(R Z5653 u36 36),Z1796,Z1796⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6282 u116 116),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z247,Z3879,(R (R Z7170 u54 54) u116 116),Z247⟩,⟨Z1081,(R Z4956 u36 36),Z1081,Z1081⟩,⟨Z2083,(R Z5787 u36 36),Z2083,Z2083⟩,⟨Z3091,Z6566,Z3091,Z3091⟩⟩,⟨⟨Z486,(R Z4254 u86 86),(R (R Z7395 u54 54) u116 116),Z486⟩,⟨Z1343,Z5116,Z1343,Z1343⟩,⟨(R u38 Z2350 38),(R (R Z6010 u68 68) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3244 63),(R Z6712 u54 54),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4572 u36 36),(R (R Z7685 u54 54) u116 116),(R u79 Z660 79)⟩,⟨Z1502,(R (R Z5374 u36 36) u86 86),Z1502,Z1502⟩,⟨(R u49 Z2545 49),Z6148,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,(R (R Z6851 u68 68) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R Z7030 u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z793 79),Z4851,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5702,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2956 113),Z6410,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4008,(R (R Z7233 u82 82) u108 108),(R u15 Z308 15)⟩,⟨(R u88 Z1158 88),Z5001,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2171 106),Z5853,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3128 63),Z6608,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4302 u86 86),(R Z7459 u54 54),(R u15 Z519 15)⟩,⟨Z1393,Z5147,Z1393,Z1393⟩,⟨Z2384,Z6032,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z6738 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,Z4638,(R Z7728 u54 54),Z697⟩,⟨(R u90 Z1533 90),(R Z5407 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2633 113),(R Z6184 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,Z7071,(R u1 Z100 1)⟩,⟨Z917,Z4889,Z917,Z917⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5729,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u106 Z3003 106),(R Z6476 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z349,(R Z4084 u36 36),(R (R Z7270 u54 54) u82 82),Z349⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5030,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2214,Z5872,Z2214,Z2214⟩,⟨Z3183,Z6660,Z3183,Z3183⟩⟩,⟨⟨Z567,Z4426,(R (R Z7625 u54 54) u108 108),Z567⟩,⟨Z1427,Z5186,Z1427,Z1427⟩,⟨(R u40 Z2465 40),Z6070,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3295 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z719,Z4716,(R Z7767 u116 116),Z719⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u113 Z2733 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,Z6921,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3847,(R Z7123 u108 108),(R u1 Z200 1)⟩,⟨Z1026,Z4917,Z1026,Z1026⟩,⟨(R Z2024 u104 104),(R Z5765 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3051 127),Z6540,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4130,(R Z7330 u54 54),(R u65 Z440 65)⟩,⟨(R u90 Z1317 90),Z5055,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2295,(R Z5968 u68 68),Z2295,Z2295⟩,⟨Z3220,(R (R Z6684 u54 54) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4510,Z7648,(R (R Z617 u68 68) u108 108)⟩,⟨Z1469,(R Z5350 u86 86),Z1469,Z1469⟩,⟨(R u113 Z2527 113),Z6098,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R Z6816 u54 54) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),Z4748,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5600,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),Z6244,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3614,(R Z6969 u54 54),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,Z7001,(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R Z4797 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1800,Z5661,Z1800,Z1800⟩,⟨Z2912,Z6292,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z263 38),Z3883,(R Z7177 u82 82),(R u38 Z263 38)⟩,⟨(R (R Z1098 u24 24) u54 54),Z4964,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z2107 u42 42),Z5825,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3101,Z6572,Z3101,Z3101⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4266 u86 86),Z7422,(R u106 (R u90 Z495 90) 106)⟩,⟨Z1356,Z5127,Z1356,Z1356⟩,⟨(R u38 Z2357 38),(R Z6016 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3250 127),(R Z6719 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z677,(R Z4576 u36 36),(R Z7694 u116 116),Z677⟩,⟨Z1509,(R (R Z5379 u36 36) u86 86),Z1509,Z1509⟩,⟨(R u113 Z2572 113),(R Z6158 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R (R Z6874 u68 68) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7036 u54 54),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4860 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,Z5706,Z1886,Z1886⟩,⟨Z2966,Z6428,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z317 15),Z4034,(R Z7242 u82 82),(R u15 Z317 15)⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨(R u106 Z2181 106),Z5857,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3140 63),Z6616,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4310 u86 86),(R Z7482 u108 108),(R u15 Z531 15)⟩,⟨Z1404,(R Z5154 u36 36),Z1404,Z1404⟩,⟨(R u106 Z2393 106),Z6038,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3267 63),(R Z6744 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z706,Z4678,(R Z7732 u54 54),Z706⟩,⟨Z1542,(R Z5413 u86 86),Z1542,Z1542⟩,⟨(R Z2645 u116 116),(R Z6192 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3528,Z6900,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7106,(R u65 Z127 65)⟩,⟨(R Z940 u20 20),Z4893,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1933 38),Z5740,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6492,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u88 Z382 88),Z4100,(R (R (R Z7285 u54 54) u82 82) u108 108),(R u88 Z382 88)⟩,⟨(R Z1257 u26 26),Z5034,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2236 u108 108),Z5915,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3200,(R Z6668 u54 54),Z3200,Z3200⟩⟩,⟨⟨Z581,Z4464,(R Z7632 u54 54),Z581⟩,⟨(R u90 Z1433 90),Z5190,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2503 u108 108),Z6079,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3299 127),(R Z6768 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z723,Z4726,(R Z7792 u54 54),Z723⟩,⟨(R Z1630 u24 24),(R Z5471 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6219 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3578,Z6928,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3858,Z7127,(R u1 Z213 1)⟩,⟨Z1038,(R Z4939 u86 86),Z1038,Z1038⟩,⟨Z2029,(R Z5775 u36 36),Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R Z6549 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4148,Z7345,(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),(R Z5076 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2318,(R Z5984 u68 68),Z2318,Z2318⟩,⟨Z3224,(R Z6691 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z630 15),Z4536,(R Z7655 u108 108),(R u15 Z630 15)⟩,⟨Z1479,(R Z5355 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6106,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R (R Z6824 u68 68) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),Z4756,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5607,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2834 127),Z6254,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,(R Z6977 u108 108),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z6982,(R u1 Z8 1)⟩,⟨(R u79 Z753 79),Z4767,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5615 u36 36),Z1765,Z1765⟩,⟨(R u127 Z2849 127),Z6264,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,Z7144,(R u65 Z227 65)⟩,⟨Z1064,(R Z4946 u86 86),Z1064,Z1064⟩,⟨(R u40 Z2039 40),(R Z5780 u36 36),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3079,Z6555,Z3079,Z3079⟩⟩,⟨⟨Z460,Z4172,Z7352,Z460⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5083 u86 86),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2339,(R Z5996 u68 68),Z2339,Z2339⟩,⟨Z3229,Z6700,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z646 79),Z4548,(R Z7673 u108 108),(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5363 u36 36) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z6128,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R (R Z6834 u68 68) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7014 u54 54),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),Z4827,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1814,(R Z5670 u36 36),Z1814,Z1814⟩,⟨(R u113 Z2940 113),Z6316,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3971,(R Z7192 u82 82),(R Z294 u86 86)⟩,⟨Z1142,Z4988,Z1142,Z1142⟩,⟨(R u106 Z2115 106),Z5830,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6587,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4276 u36 36) u86 86),(R Z7439 u108 108),(R u106 Z500 106)⟩,⟨Z1381,Z5136,Z1381,Z1381⟩,⟨(R u38 Z2368 38),(R (R Z6023 u54 54) u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3255 127),(R (R Z6729 u54 54) u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,(R Z4582 u36 36),(R Z7720 u116 116),Z690⟩,⟨Z1520,(R Z5393 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2595 49),Z6166,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,(R Z6880 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R Z7051 u54 54) u82 82),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4866 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1917,(R Z5713 u36 36),Z1917,Z1917⟩,⟨(R (R Z2991 u26 26) u42 42),Z6446,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4059 u86 86),(R Z7247 u82 82),(R u79 Z334 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5013 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5864,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3162 127),(R Z6624 u54 54),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4332 u36 36),(R Z7573 u108 108),(R u79 Z550 79)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5168,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6051,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z6751 u68 68) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z712,Z4692,(R Z7754 u108 108),Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5432,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6200 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3540,(R Z6907 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z152,Z3823,(R Z7113 u108 108),Z152⟩,⟨(R u84 Z951 84),Z4901,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u38 Z1949 38) u54 54),Z5748,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨Z3018,Z6520,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z411 1),Z4110,(R (R Z7292 u54 54) u82 82),(R u1 Z411 1)⟩,⟨(R u90 Z1265 90),Z5047,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2248,(R Z5955 u68 68),Z2248,Z2248⟩,⟨Z3211,(R Z6675 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z590,Z4482,(R Z7638 u108 108),Z590⟩,⟨Z1439,(R Z5316 u86 86),Z1439,Z1439⟩,⟨(R u49 Z2512 49),Z6086,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3319,(R Z6784 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z731 15),Z4738,(R (R Z7815 u54 54) u116 116),(R u15 Z731 15)⟩,⟨(R u88 Z1650 88),Z5503,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2800 u102 102),(R (R Z6228 u54 54) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3589,Z6936,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z6989 u116 116),(R u65 Z19 65)⟩,⟨Z758,(R Z4788 u86 86),Z758,Z758⟩,⟨(R Z1787 u36 36),Z5640,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2859,(R Z6276 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R (R Z7165 u54 54) u108 108),(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R Z4950 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5784 u36 36),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3085,(R Z6560 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4182,(R Z7388 u108 108),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5087 u86 86),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2345,(R Z6007 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z6706 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4560 u36 36),(R Z7681 u108 108),(R u79 Z657 79)⟩,⟨Z1497,(R Z5370 u86 86),Z1497,Z1497⟩,⟨Z2541,Z6139,Z2541,Z2541⟩,⟨Z3434,(R Z6838 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R Z7027 u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z790 79),Z4847,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5696,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u113 Z2952 113),(R Z6338 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3998,(R (R Z7200 u54 54) u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),Z4998,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2168 106),Z5834,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3125 63),(R Z6596 u54 54),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4298 u86 86),Z7443,(R u106 (R u90 Z505 90) 106)⟩,⟨Z1389,Z5144,Z1389,Z1389⟩,⟨Z2378,(R Z6028 u68 68),Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R Z6735 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z4630,(R (R Z7725 u54 54) u108 108),Z694⟩,⟨Z1529,(R Z5404 u86 86),Z1529,Z1529⟩,⟨(R u49 Z2607 49),(R Z6172 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3496,(R Z6884 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,Z7064,(R u1 Z90 1)⟩,⟨(R Z887 u20 20),Z4879,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1922 u102 102),Z5726,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u106 Z2997 106),Z6460,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4080,(R Z7256 u82 82),(R u79 Z343 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5018 u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2191,Z5869,Z2191,Z2191⟩,⟨(R u127 Z3166 127),(R Z6655 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4358,(R Z7595 u54 54),(R u79 Z557 79)⟩,⟨(R u90 Z1424 90),Z5180,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z716,Z4708,(R Z7762 u108 108),Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5454 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),(R Z6210 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3555,(R (R Z6915 u54 54) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3832,Z7118,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z4910,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨Z2015,Z5752,Z2015,Z2015⟩,⟨(R u127 Z3045 127),Z6536,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4118,(R Z7302 u108 108),(R u1 Z426 1)⟩,⟨Z1280,Z5052,Z1280,Z1280⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5963 u68 68) u82 82),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3217,(R (R Z6680 u108 108) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R Z614 u108 108),Z4500,Z7642,(R Z614 u108 108)⟩,⟨Z1464,(R (R Z5342 u36 36) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z6092 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z6792 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4745,(R (R Z7848 u54 54) u108 108),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5594,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6234,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3595,(R Z6944 u54 54),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z6998 u116 116),(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R Z4794 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1797,Z5655,Z1797,Z1797⟩,⟨(R u88 Z2889 88),(R Z6286 u54 54),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u38 Z256 38),Z3880,(R Z7171 u116 116),(R u38 Z256 38)⟩,⟨Z1082,Z4960,Z1082,Z1082⟩,⟨Z2096,(R Z5788 u36 36),Z2096,Z2096⟩,⟨Z3093,Z6567,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z489 106),(R Z4255 u86 86),(R Z7397 u54 54),(R u106 Z489 106)⟩,⟨Z1344,(R Z5117 u36 36),Z1344,Z1344⟩,⟨Z2351,(R (R Z6011 u68 68) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z6713 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R Z4573 u36 36),(R Z7687 u54 54),Z669⟩,⟨Z1503,(R (R Z5376 u36 36) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R Z6150 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R (R Z6854 u54 54) u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3730,(R Z7032 u54 54),(R u1 Z40 1)⟩,⟨(R u79 Z794 79),Z4855,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5703,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2958 113),Z6412,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4012 u36 36),(R Z7234 u82 82),(R u15 Z309 15)⟩,⟨(R u88 Z1159 88),(R Z5002 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2172 106),Z5854,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3137 63),(R Z6610 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4306 u86 86),(R Z7479 u108 108),(R u15 Z524 15)⟩,⟨Z1394,(R Z5149 u36 36),Z1394,Z1394⟩,⟨(R u106 Z2386 106),(R Z6034 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3264,(R Z6739 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z702,Z4642,Z7729,Z702⟩,⟨Z1536,(R Z5408 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2634 113),(R Z6186 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z6896 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,Z7072,(R u1 Z101 1)⟩,⟨Z934,Z4890,Z934,Z934⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5730,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u90 Z3004 90),Z6480,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z353,Z4090,(R (R Z7281 u54 54) u82 82),Z353⟩,⟨Z1235,Z5031,Z1235,Z1235⟩,⟨Z2229,Z5879,Z2229,Z2229⟩,⟨Z3196,(R Z6662 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z576,Z4428,(R Z7626 u108 108),Z576⟩,⟨(R u84 Z1429 84),Z5187,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2477,Z6071,Z2477,Z2477⟩,⟨(R u127 Z3296 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z720,Z4718,(R Z7768 u54 54),Z720⟩,⟨(R Z1627 u24 24),(R Z5465 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z6215 u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,Z6922,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3848,Z7124,(R u1 Z201 1)⟩,⟨Z1027,Z4918,Z1027,Z1027⟩,⟨(R Z2025 u104 104),(R Z5766 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),Z6546,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4138,Z7331,(R u65 Z441 65)⟩,⟨(R u90 Z1318 90),Z5056,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2300,(R Z5970 u68 68),Z2300,Z2300⟩,⟨Z3221,(R Z6686 u108 108),Z3221,Z3221⟩⟩,⟨⟨Z618,Z4522,(R Z7649 u116 116),Z618⟩,⟨Z1470,(R Z5351 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6099,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z6817 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),Z4749,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5603,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z6246,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3615,Z6970,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R Z7004 u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R Z4798 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,Z5662,Z1808,Z1808⟩,⟨(R u49 Z2920 49),Z6306,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z264,Z3885,(R Z7179 u82 82),Z264⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4981 u36 36),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2108 u42 42),Z5826,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3110,Z6579,Z3110,Z3110⟩⟩,⟨⟨Z496,(R Z4267 u86 86),Z7423,Z496⟩,⟨Z1364,(R Z5128 u36 36),Z1364,Z1364⟩,⟨Z2358,(R (R Z6018 u68 68) u116 116),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z6720 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z678,(R Z4577 u36 36),(R Z7695 u54 54),Z678⟩,⟨Z1510,(R (R Z5380 u36 36) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2573 113),(R Z6159 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,(R (R (R Z6875 u68 68) u108 108) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7041 u82 82),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4862 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z5707,Z1897,Z1897⟩,⟨(R Z2986 u42 42),(R Z6430 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),Z4038,(R (R Z7243 u82 82) u108 108),(R u15 Z318 15)⟩,⟨Z1168,Z5008,Z1168,Z1168⟩,⟨(R u106 Z2182 106),Z5859,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3151 127),(R Z6618 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4322,(R Z7484 u54 54),(R u79 Z539 79)⟩,⟨Z1413,(R Z5155 u36 36),Z1413,Z1413⟩,⟨(R Z2398 u102 102),Z6040,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3268 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z707,Z4680,(R Z7736 u108 108),Z707⟩,⟨(R u90 Z1545 90),(R Z5414 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2658,(R Z6194 u82 82),Z2658,Z2658⟩,⟨Z3531,(R Z6901 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7107,(R u65 Z128 65)⟩,⟨(R Z941 u20 20),Z4894,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5741,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u106 Z3008 106),Z6494,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4105,(R (R Z7286 u82 82) u108 108),(R u88 Z393 88)⟩,⟨(R Z1259 u26 26),Z5043,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2237 u108 108),Z5930,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3201 u54 54),Z6670,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z585,Z4466,Z7633,Z585⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5191,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R Z2504 u104 104),Z6080,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3300 127),(R (R Z6777 u54 54) u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4730,(R (R Z7794 u54 54) u116 116),(R u15 Z726 15)⟩,⟨(R Z1631 u24 24),(R Z5472 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6220 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3579,(R Z6930 u54 54),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z218,Z3860,(R Z7132 u108 108),Z218⟩,⟨Z1046,(R Z4940 u86 86),Z1046,Z1046⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5776 u36 36),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u127 Z3063 127),(R Z6550 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4152 u36 36),Z7347,(R u65 Z450 65)⟩,⟨(R u90 Z1326 90),(R Z5077 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2319,(R Z5988 u68 68),Z2319,Z2319⟩,⟨Z3225,(R Z6692 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z632 15),Z4538,(R Z7658 u54 54),(R u15 Z632 15)⟩,⟨Z1480,(R Z5359 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2532 113),Z6108,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3370,(R Z6825 u68 68),Z3370,Z3370⟩⟩,⟨⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1752 106),(R Z5609 u36 36),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2837 127),Z6255,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,Z6978,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32683 ok32683)
