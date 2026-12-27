import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s27694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658423336) (lf 57349) (lf 57349)) (node (lf 102816082665643) (lf 7822257251347178405932) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045589) (lf 1044949475577888848) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 7674692302657953431590) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1400971) (lf 116561319460916) (lf 1400971) (lf 1400971)) (node (lf 33538661834789) (lf 138546787188788) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510321693) (lf 6936804508817045258248) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606779068) (lf 882808885621522480) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107144219) (lf 783712100559470620) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 909832137216704520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 6936777493816350752788) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 7748515317645549535288) (lf 3162407) (lf 3162407))) (node (node (lf 30239321546759) (lf 7895990182247599030312) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120453641) (lf 105015306240048) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584210991) (lf 7231925407792333471780) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 9003056050843736145988) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335443) (lf 878297596391964716) (lf 1335443) (lf 1335443)) (node (lf 59927477723179) (lf 8855446056262632734764) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330671253) (lf 6567707497755597504520) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872496543863466164280) (lf 1044926380263669798) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570207763) (lf 107214866546746) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 1135043453861691444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135030266232520860) (lf 7305793433487435923464) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 945864778902454320) (lf 2056383) (lf 2056383))) (node (node (lf 10478020867438799962132) (lf 1134992876326256668) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570810909) (lf 909832138022010900) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 9002857866071852417044) (lf 15638257863) (lf 15638257863)) (node (lf 3326259) (lf 936849884811231288) (lf 3326259) (lf 3326259))) (node (node (lf 8486322021408760414342) (lf 8264961092519480180776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241738821) (lf 891817741525762098) (lf 6241738821) (lf 6241738821)) (node (lf 111225344864161882050265136) (lf 7453331372673524531236) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3375473) (lf 1098992666073202768) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074183301) (lf 1080958476085649452) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 8855256906177794457646) (lf 131403384971431) (lf 131403384971431)) (node (lf 2040021) (lf 8560027915313891016712) (lf 2040021) (lf 2040021)) (node (lf 2056315) (lf 8117414162626811232298) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371454885892) (lf 981902379597906006) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 1080980466318344264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 8560280116893024223240) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 120953527566384) (lf 17249050865) (lf 17249050865))) (node (node (lf 10551960966120767406094) (lf 8265096193911231774748) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 3825606689) (lf 945860936114782244) (lf 3825606689) (lf 3825606689)) (node (lf 108807751456828358694338600) (lf 990873289130475540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 891816087560699964) (lf 3440961) (lf 3440961))) (node (node (lf 31338833158153) (lf 8265123222106065813544) (lf 31338833158153) (lf 31338833158153)) (node (lf 15973613766) (lf 1098983324787834936) (lf 15973613766) (lf 15973613766)) (node (lf 7718199347) (lf 9002902910864219226148) (lf 7718199347) (lf 7718199347)) (lf 3473785))) (node (node (node (lf 1188989884648439812) (lf 963865988708352046) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 32439284424723) (lf 981884780365135924) (lf 32439284424723) (lf 32439284424723)) (node (lf 1126020317460381850) (lf 765686710691774472) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727329366109) (lf 1098971775352274986) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 6715371533333206204444) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 9298276029010826690656) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 7231871355800711905300) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 9002902918560800620594) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 774711498374479912) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 1044940128051331110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181262891) (lf 7305676355290286866468) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 1098981670956924988) (lf 3162443) (lf 3162443))) (node (node (lf 128105521160329) (lf 9297942734051098345516) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953375891) (lf 1044942878508122180) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867061) (lf 801731996492890150) (lf 68727597867061) (lf 68727597867061)) (lf 878297595318222876)))) (node (node (node (node (lf 155659) (lf 954855490918711336) (lf 155659) (lf 155659)) (node (lf 102816082649227) (lf 954857684640268332) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416787) (lf 115461539594322) (lf 16443416787) (lf 16443416787)) (node (lf 7986667575) (lf 9002857875967457067046) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 131954482479156) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 1117009263874179124) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718556701) (lf 7748461248061741924360) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 1044938474622779440) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 8855220867485170778140) (lf 12550643867) (lf 12550643867)) (node (lf 4094124077) (lf 1044940126038065160) (lf 4094124077) (lf 4094124077)) (node (lf 16443547813) (lf 8560090972305744085012) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 9002893914660080746552) (lf 3326247) (lf 3326247))) (node (node (lf 88858040197222780681601030) (lf 819747494782468136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 107764957872176) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194287) (lf 801730900873592868) (lf 16175194287) (lf 16175194287)) (node (lf 3309923) (lf 8560199086184591867974) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409359877) (lf 837764099630121004) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723173) (lf 9298276000423524368428) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 8559955857719852957704) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 882798990016774186) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013707411) (lf 1135014320964337722) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 8265096208204882935862) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 882780301003620360) (lf 778331) (lf 778331)) (node (lf 1153058960071049406) (lf 936859778536783920) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10478164998020239958036) (lf 9297978754052024352796) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139100906021037) (lf 105013293449236) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577781959) (lf 8560172037099036901396) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 8560280143281303289912) (lf 3359031) (lf 3359031))) (node (node (lf 31338833174565) (lf 7822257249148155150376) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529797) (lf 990896933328093234) (lf 7315529797) (lf 7315529797)) (node (lf 141303419314385) (lf 8560136017098110894116) (lf 141303419314385) (lf 141303419314385)) (node (lf 3482023) (lf 1099005860212736104) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 1135001675037114412) (lf 2617319431) (lf 2617319431)) (node (lf 130854635823270) (lf 8855274920576303972398) (lf 130854635823270) (lf 130854635823270)) (node (lf 104576584825608357357961242) (lf 6789149491433807593480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 7305793452179133595690) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 1008926176385433690) (lf 10537312389) (lf 10537312389)) (node (lf 3825655861) (lf 1080987063388209224) (lf 3825655861) (lf 3825655861)) (node (lf 942183) (lf 6272631656766815633428) (lf 942183) (lf 942183)) (node (lf 1157563659344281824) (lf 134148204101680) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12751945878) (lf 8265105201110486532124) (lf 12751945878) (lf 12751945878)) (node (lf 1441222253529661472) (lf 1098983323445657636) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 136904835915945) (lf 747687701318516772) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 9002920938456868274236) (lf 3547567) (lf 3547567))) (node (node (lf 57728186064937) (lf 9150666016837537234984) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965257) (lf 936853738470637628) (lf 7583965257) (lf 7583965257)) (node (lf 16443662515) (lf 9002920925262728740900) (lf 16443662515) (lf 16443662515)) (lf 3219847))) (node (node (node (lf 1188989886728839172) (lf 1008913530592428078) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 92487031319405306755432466) (lf 1135007169977434164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725987057755) (lf 882780298319101960) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 1044932977064558640) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237141) (lf 8264898035527627112476) (lf 1237141) (lf 1237141)) (node (lf 11585104750433446215706) (lf 134153237332063) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8929278100447367282850) (lf 7231889370199221420052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 990889781804892210) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 7822194198753371848744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 860285396771553322) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250155) (lf 801730896981262372) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 891820485607211076) (lf 3359063) (lf 3359063))) (node (node (lf 8560118005452542083208) (lf 954857684640104492) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8929188018558074372242) (lf 909835989198389318) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389300) (lf 936839987327270950) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 963877533110681628)))) (node (node (node (node (lf 1335429) (lf 1008913530189774888) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 1116987273641525292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704470319253) (lf 1098999268176199772) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 882796793678037030) (lf 16577650871) (lf 16577650871))) (node (node (lf 1417349) (lf 138546787147828) (lf 1417349) (lf 1417349)) (node (lf 64325524332597) (lf 1008926169741606964) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103053766869) (lf 9002839845076273135624) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 909834881834975280) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 837755296490618908) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 860278798225293332) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 7305739396888977145876) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 8560181064089500958776) (lf 3326251) (lf 3326251))) (node (node (lf 96218610196615) (lf 1008898681950601256) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101532530700077023240) (lf 115461539381296) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911023) (lf 7305739405685070168100) (lf 16040911023) (lf 16040911023)) (node (lf 3211625) (lf 1044943972449714246) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630683653) (lf 954857689941966892) (lf 4630683653) (lf 4630683653)) (node (lf 12684992683) (lf 954858784151732270) (lf 12684992683) (lf 12684992683)) (node (lf 16577650887) (lf 6272631650169745866760) (lf 16577650887) (lf 16577650887)) (node (lf 16712114409) (lf 1044928579018031146) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013756563) (lf 123158389325896) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695318) (lf 8855446061760190873654) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12986944728738600452128) (lf 891787500258377736) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067553) (lf 990906273405468720) (lf 8658067553) (lf 8658067553))) (node (node (lf 12684861589) (lf 9150422815860589019164) (lf 12684861589) (lf 12684861589)) (node (lf 138551150198956) (lf 105014366699556) (lf 138551150198956) (lf 138551150198956)) (node (lf 1908841) (lf 9002902902068126203924) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 7453367414664683094076) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663433) (lf 954855485617012776) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254456089575492) (lf 860290895269298232) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 1153054011731804368) (lf 7453367401470543560740) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 107214061076526) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688745) (lf 8855392014166615818286) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139035) (lf 8560036922513145774088) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315739) (lf 7453376411968333201450) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 1135039055815114824) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 6936714443421567451156) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 9002839868166017318962) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 9150566931048665137180) (lf 303139) (lf 303139)) (node (lf 614467) (lf 860288695038050342) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 7453232293481722200100) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3342661) (lf 936852083834486844) (lf 3342661) (lf 3342661))) (node (node (lf 92919941079177) (lf 6862972516317008347180) (lf 92919941079177) (lf 92919941079177)) (node (lf 1974481) (lf 105015977803836) (lf 1974481) (lf 1974481)) (node (lf 16846315699) (lf 8560280132286187012132) (lf 16846315699) (lf 16846315699)) (lf 3383707))) (node (node (node (lf 1122437) (lf 1116999921649516590) (lf 1122437) (lf 1122437)) (node (lf 1089973376620322978) (lf 1008908577555300404) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398294557) (lf 990866690986606600) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067049149) (lf 882806686598234160) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12416360585) (lf 774704901304713244) (lf 12416360585) (lf 12416360585)) (node (lf 138001394393259) (lf 860280996443275272) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 846758097833033748) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 7305757431078695960632) (lf 3490079) (lf 3490079))) (node (node (lf 125905424130181) (lf 8855211866882985787432) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503909063) (lf 891817740988891178) (lf 15503909063) (lf 15503909063)) (node (lf 8389501035) (lf 891802890870849572) (lf 8389501035) (lf 8389501035)) (node (lf 3391835) (lf 8560226106682844512324) (lf 3391835) (lf 3391835))) (node (node (lf 32438747504683) (lf 1080958476085526572) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 1044943978019749958) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 6936777503711955402790) (lf 139104664576213) (lf 139104664576213)) (lf 1116999920441557020)))) (node (node (node (node (lf 1597575) (lf 1116999921246863400) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 9150539918246993887276) (lf 33538393350187) (lf 33538393350187)) (node (lf 16443416773) (lf 6051198663690790535176) (lf 16443416773) (lf 16443416773)) (node (lf 66528306077753) (lf 891803992932794406) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1712265) (lf 1080971125167358006) (lf 1712265) (lf 1712265)) (node (lf 33538661720085) (lf 1117015860944044084) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218653) (lf 7674692286165279014920) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105583) (lf 1044942872669356080) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 981870486713958428) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 860288693830090772) (lf 8389107765) (lf 8389107765)) (node (lf 6912794663) (lf 9002839851673342902292) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 8560199078488010473528) (lf 3244337) (lf 3244337))) (node (node (lf 127005875364007) (lf 6863008542915004121128) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772377291) (lf 134153237332016) (lf 15772377291) (lf 15772377291)) (node (lf 70926084186161) (lf 828752498637864996) (lf 70926084186161) (lf 70926084186161)) (node (lf 3244397) (lf 1044946171472969802) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221568645) (lf 1008900885470511148) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349415) (lf 1135002771930906670) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843415) (lf 6936714436824497684488) (lf 1843415) (lf 1843415)) (node (lf 141303956185273) (lf 6936804527508742930474) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 981901277938794580) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1080966172667084858) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305041) (lf 8560199052099731406856) (lf 15101305041) (lf 15101305041)) (node (lf 1056889) (lf 1044950569250865200) (lf 1056889) (lf 1056889))) (node (node (lf 990895282651873428) (lf 1080949679992668188) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564859) (lf 882810541331480612) (lf 1564859) (lf 1564859)) (node (lf 62129453998121) (lf 8117513229723985657876) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277117) (lf 882808888305942588) (lf 3277117) (lf 3277117))) (node (node (lf 57727112241161) (lf 8265096200508301541416) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040681671) (lf 945860937456959544) (lf 16040681671) (lf 16040681671)) (node (lf 7852679251) (lf 9002893903664964468772) (lf 7852679251) (lf 7852679251)) (lf 3375481))) (node (node (node (lf 13356032135) (lf 878304193596047406) (lf 13356032135) (lf 13356032135)) (node (lf 7583703081) (lf 9298239972726016966702) (lf 7583703081) (lf 7583703081)) (node (lf 1126020867820241098) (lf 7231889363602151653384) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072701) (lf 936842188229836842) (lf 2072701) (lf 2072701))) (node (node (lf 1499287) (lf 1135043458626453624) (lf 1499287) (lf 1499287)) (node (lf 12416639145) (lf 9150666041026793046100) (lf 12416639145) (lf 12416639145)) (node (lf 1990887) (lf 8560027921910960783380) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 7305793456577180106802) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 9150666010240467468316) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 909832139229970470) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465768) (lf 9002758795676143108132) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342663) (lf 990895279363031100) (lf 3342663) (lf 3342663))) (node (node (lf 128104447402121) (lf 8043564137036567134252) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 909834889686761540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159701) (lf 9003056033251550101540) (lf 66528306159701) (lf 66528306159701)) (lf 756694358065217564))) (node (node (node (lf 2885804043) (lf 102265520603188) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286643) (lf 116553870278708) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510321749) (lf 6789203534629336137736) (lf 6510321749) (lf 6510321749)) (node (lf 139104664395965) (lf 990893079265738800) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101165137297544) (lf 8264916049926136627228) (lf 101165137297544) (lf 101165137297544)) (node (lf 138001260044443) (lf 860290892048072712) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 990873288056373268) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 9002857885863061717048) (lf 3227941) (lf 3227941))) (node (node (lf 1026913085091496068) (lf 6715398561528040243240) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535120453701) (lf 990896932791222314) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389501029) (lf 90167201628196) (lf 8389501029) (lf 8389501029)) (node (lf 3440993) (lf 9002956971651933814852) (lf 3440993) (lf 3440993))) (node (node (lf 58827831894059) (lf 8855256905078282829868) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 1044946177043005514) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 8560118003799113007142) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878296496611885096))))) (node (node (node (node (node (lf 90117) (lf 819747502097350696) (lf 90117) (lf 90117)) (node (lf 96218878664843) (lf 8855274919476792344620) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135043605) (lf 1098992671106433104) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748884) (lf 8117414160427787976742) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1663115) (lf 117660831105076) (lf 1663115) (lf 1663115)) (node (lf 33538661834773) (lf 981901273039798324) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057693) (lf 7231952413996934955016) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054572732) (lf 891816085010481200) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6107389979) (lf 6862972507520915324956) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 909801897895477256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 7231925398996240449556) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 8117450199120411656248) (lf 3211559) (lf 3211559))) (node (node (lf 56628540153895) (lf 8264925063722461151272) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 105015708942384) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 7305712384087305895972) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 1098986069003436100) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597587) (lf 94568939159596) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 9150593961442522431532) (lf 33538393350181) (lf 33538393350181)) (node (lf 134705007206549) (lf 7231790284410349322248) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259417144) (lf 1098969576329019430) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 954865386523361338) (lf 5570453523) (lf 5570453523)) (node (lf 93091568025198314593222676) (lf 7822257256844736544822) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1135028616763703452) (lf 7453367386077380771848) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 990900775847247920) (lf 2023663) (lf 2023663))) (node (node (lf 10478164982626875818004) (lf 7822239228152575868956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 68723570745373) (lf 945860935041040404) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257831) (lf 7305793440084505690132) (lf 15638257831) (lf 15638257831)) (node (lf 3375413) (lf 9002947957855609290808) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707295297670) (lf 8855256902879259574312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480645) (lf 909832140035276850) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991998988336) (lf 7674692301558441803812) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408241) (lf 8560280157574954451026) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221666949) (lf 1080971124496269356) (lf 13221666949) (lf 13221666949)) (node (lf 104465350082726) (lf 9150404811357684154414) (lf 104465350082726) (lf 104465350082726)) (node (lf 2040033) (lf 738665112927502344) (lf 2040033) (lf 2040033)) (node (lf 8389615707) (lf 8560136020396645777450) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981059645553156100) (lf 1008923977362178134) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653869361651826838) (lf 1117009263874179144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 1044909887589253128) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 1098999263142838320) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269911) (lf 8855392004271011168284) (lf 1269911) (lf 1269911)) (node (lf 8657510449) (lf 990896932388569124) (lf 8657510449) (lf 8657510449)) (node (lf 108807751488355205353373736) (lf 9003001981259928535060) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473729) (lf 8117477222917199183932) (lf 3473729) (lf 3473729))) (node (node (lf 57728185999397) (lf 8855446054063609479208) (lf 57728185999397) (lf 57728185999397)) (node (lf 15973564614) (lf 882810542942093372) (lf 15973564614) (lf 15973564614)) (node (lf 16577896691) (lf 8117477209723059650596) (lf 16577896691) (lf 16577896691)) (lf 3506553))) (node (node (node (lf 9740205152082650513412) (lf 963877534318641198) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 63225878470707) (lf 1008906378532012084) (lf 63225878470707) (lf 63225878470707)) (node (lf 1810525) (lf 801715503818473480) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 846774590507466800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 756690504137375772) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 9298276037806919712880) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 7748380189865518874644) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 909824988512075826) (lf 3277077) (lf 3277077))) (node (node (lf 29140078370853) (lf 6715389554328785485864) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554259650) (lf 105014501408806) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943819) (lf 7674611236765148987428) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 7453376426261984362564) (lf 3391821) (lf 3391821))) (node (node (lf 828755251310133384) (lf 819749693805723692) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605092909203) (lf 107764958199876) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 828753594659766310) (lf 66528305913909) (lf 66528305913909)) (lf 89620667072540)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870334661230632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 981879282807144492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916693) (lf 1098993770618060882) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 7305793449980110340134) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286283) (lf 136350381572148) (lf 1286283) (lf 1286283)) (node (lf 64324987412501) (lf 1135023662652096564) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369885) (lf 8117396129536604045320) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 103361341259824) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 9150368772665060474908) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 105012488142856) (lf 4094124061) (lf 4094124061)) (node (lf 15369543845) (lf 9002812830075578630164) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 7453376419664914595896) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120685952419553314) (lf 92363808997416) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 108864469516336) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958123) (lf 9002812838871671652388) (lf 1958123) (lf 1958123)) (node (lf 3342691) (lf 909835983628353606) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483101701) (lf 94568939323436) (lf 2483101701) (lf 2483101701)) (node (lf 11068316686594672508964) (lf 819750793317351470) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12618104422856248672278) (lf 666607518889443336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456441) (lf 891806189405732906) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 116561319460936) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508531) (lf 9150539923744552026166) (lf 65424767508531) (lf 65424767508531)) (node (lf 778327) (lf 9002893888271801679880) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 945866977925742640) (lf 2105473) (lf 2105473))) (node (node (lf 10537361557) (lf 837755297430192156) (lf 10537361557) (lf 10537361557)) (node (lf 139100906021021) (lf 1098983322371915796) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 882786898073387028) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1044936275868319800) (lf 3424567) (lf 3424567))) (node (node (lf 22542605918217) (lf 8264979106917989695528) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628101) (lf 1044940128856637490) (lf 7315628101) (lf 7315628101)) (node (lf 140753663541480) (lf 846766897147379748) (lf 140753663541480) (lf 140753663541480)) (lf 3506545))) (node (node (node (lf 4764803079) (lf 1135014320024813612) (lf 4764803079) (lf 4764803079)) (node (lf 3288719405) (lf 1008901980485648430) (lf 3288719405) (lf 3288719405)) (node (lf 121510733439179) (lf 6936723444023752441864) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8560172049193664806954) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295474325) (lf 1080983770423492698) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136309) (lf 1117015860944044104) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 738671705970737172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 6936804531906789441586) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 9298122869240100470812) (lf 270365) (lf 270365)) (node (lf 1441222253261226016) (lf 860280998456541222) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 132506789388457) (lf 6789149506826970382372) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178821) (lf 7748569363040101335100) (lf 3178821) (lf 3178821))) (node (node (lf 57727649128457) (lf 9298239969427482083368) (lf 57727649128457) (lf 57727649128457)) (node (lf 7584096337) (lf 945860937725395004) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 8560226089090658467876) (lf 16577880275) (lf 16577880275)) (lf 3391869))) (node (node (node (lf 1122439) (lf 1080959579020197934) (lf 1122439) (lf 1122439)) (node (lf 133602945163411) (lf 102259413696564) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 891787497708060680) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 97863783039024) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416376969) (lf 8855193845887406506012) (lf 12416376969) (lf 12416376969)) (node (lf 103916399648939) (lf 860268901815189512) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 765693307761541140) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 1044932977333436466) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 7895981175048344272936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 860288695306485802) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 828752495148138532) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 9002902928456405270596) (lf 3424599) (lf 3424599))) (node (node (lf 1044936279962468488) (lf 963864884029063212) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206032956583854226) (lf 909835982755938374) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434528969722038816768052) (lf 1044926379994775590) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 981891931620196380)))) (node (node (node (node (lf 1597573) (lf 1080956280485314600) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 1135001672419442732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804037) (lf 127556167499880) (lf 14832804037) (lf 14832804037)) (node (lf 9150697582724241866934) (lf 9002893904764476096550) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1417373) (lf 138551552344116) (lf 1417373) (lf 1417373)) (node (lf 31339638464533) (lf 1080983764853276724) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733455517) (lf 7231970428395444469768) (lf 121510733455517) (lf 121510733455517)) (node (lf 14093889000144529899614) (lf 936856480001851440) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14698111115) (lf 85766739230748) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 860280997248581652) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 7674674278363839266836) (lf 7047274535) (lf 7047274535)) (node (lf 3391789) (lf 891813888537444408) (lf 3391789) (lf 3391789))) (node (node (lf 127005338443943) (lf 1080956277062271016) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532530700077006856) (lf 120959097602096) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1958063) (lf 7453313358275015016484) (lf 1958063) (lf 1958063)) (node (lf 3309929) (lf 9003056051943247773766) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 954870334929666092) (lf 4630814725) (lf 4630814725)) (node (lf 12684992677) (lf 1008901980485484590) (lf 12684992677) (lf 12684992677)) (node (lf 14430036119) (lf 738665108900970504) (lf 14430036119) (lf 14430036119)) (node (lf 136905641238713) (lf 93465736511530) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 131954482479176) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968597014) (lf 9150593966940080570422) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12987084341976450695200) (lf 9002902895471056437256) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056893) (lf 1044949469739221040) (lf 1056893) (lf 1056893))) (node (node (lf 14832345237) (lf 9297996768450533867548) (lf 14832345237) (lf 14832345237)) (node (lf 138551150198940) (lf 860285396368900132) (lf 138551150198940) (lf 138551150198940)) (node (lf 66527500755017) (lf 8560199058696801173524) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391803) (lf 7674728343549600366652) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128487) (lf 1008898681950765096) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027415751) (lf 882810542673657912) (lf 14027415751) (lf 14027415751)) (node (lf 140753663492304) (lf 8117450188125295378468) (lf 140753663492304) (lf 140753663492304)) (lf 3309941))) (node (node (node (lf 13355786375) (lf 819750800632234030) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 8855446057362144362542) (lf 7583703087) (lf 7583703087)) (node (lf 120410684874907) (lf 747672312182259720) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 8560181056392919564330) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 1135030264486920288) (lf 5838921751) (lf 5838921751)) (node (lf 3825639465) (lf 1135043453861691464) (lf 3825639465) (lf 3825639465)) (node (lf 1876163) (lf 7231862348601457147924) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8560136024794692288562) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 9298140883638609985564) (lf 319523) (lf 319523)) (node (lf 680003) (lf 860290894061338662) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 7674593222366639472676) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162439) (lf 9002947960054632546364) (lf 3162439) (lf 3162439))) (node (node (lf 128104447402149) (lf 783720897994670124) (lf 128104447402149) (lf 128104447402149)) (node (lf 16175079633) (lf 1098983325056270396) (lf 16175079633) (lf 16175079633)) (node (lf 16309182643) (lf 990882085223497764) (lf 16309182643) (lf 16309182643)) (lf 3408255))) (node (node (node (lf 11342520453) (lf 1135002774548742190) (lf 11342520453) (lf 11342520453)) (node (lf 1089971177395601554) (lf 1080966172666970164) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369947) (lf 1044909887320358920) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719069) (lf 891813885987192880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220745) (lf 6862963500321660567580) (lf 1220745) (lf 1220745)) (node (lf 138001394393243) (lf 105012487651336) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047258149) (lf 882786895388868628) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 7674692312553558081592) (lf 3522847) (lf 3522847))) (node (node (lf 774711505958748292) (lf 9150359772062875484200) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14430036103) (lf 909832139498405930) (lf 14430036103) (lf 14430036103)) (node (lf 8389533805) (lf 936838887815643172) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 936856481880997956) (lf 3318163) (lf 3318163))) (node (node (lf 32438613270539) (lf 1116987273641361452) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327672045651) (lf 108864469827654) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 801732000385220646) (lf 139104933028069) (lf 139104933028069)) (lf 1134996726765027356)))) (node (node (node (node (lf 1204363) (lf 1134999476013858856) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 9298113870836938735660) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295802005) (lf 6124985639985762959368) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259515496) (lf 8117477210822571278374) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1704072) (lf 1116999922186387510) (lf 1704072) (lf 1704072)) (node (lf 64325524299813) (lf 1135030259721961524) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103053717661) (lf 8117414143935113560072) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105535) (lf 107759387836464) (lf 2105535) (lf 2105535))) (node (node (lf 33537051025429) (lf 1008892084880834588) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 860290892853379092) (lf 4094009373) (lf 4094009373)) (node (lf 108203214782563847118569510) (lf 8117414150532183326740) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162419) (lf 909828287046959160) (lf 3162419) (lf 3162419))) (node (node (lf 6715398561535624495238) (lf 819747495990444072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 860288695843356722) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722499121) (lf 9002839860469435924516) (lf 62129722499121) (lf 62129722499121)) (node (lf 3309933) (lf 9003056054142271029322) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1220741) (lf 1008913530458210348) (lf 1220741) (lf 1220741)) (node (lf 25841409253391) (lf 6863008546213539004462) (lf 25841409253391) (lf 25841409253391)) (node (lf 2040023) (lf 7231862342004387381256) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 7231970447087142141994) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801187861) (lf 1008922875703066708) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 8855446063959214129210) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821469) (lf 909801898767892488) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 115455969345584) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 1134992876326420508) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 891817740586237988) (lf 1564855) (lf 1564855)) (node (lf 66527500509225) (lf 8560235087493820203028) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 9002893916859104002108) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061861) (lf 8855392010868080934952) (lf 31339370061861) (lf 31339370061861)) (node (lf 130855844004038) (lf 990896933730746424) (lf 130855844004038) (lf 130855844004038)) (node (lf 7852679219) (lf 7453376408669798318116) (lf 7852679219) (lf 7852679219)) (lf 3408249))) (node (node (node (lf 891803995751907463) (lf 95668450951214) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 11216124826914795126824) (lf 837769590141796404) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 990912328639266970) (lf 7305676339897124077576) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727732084845) (lf 8560280135584721895466) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1761431) (lf 6346436651858344083484) (lf 1761431) (lf 1761431)) (node (lf 16711622839) (lf 8855446081551400173658) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 738671709997269012) (lf 1892547) (lf 1892547)) (node (lf 3260681) (lf 8560172053591711318066) (lf 3260681) (lf 3260681))) (node (node (lf 1368227) (lf 9298239962830412316700) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 936853736994242598) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449384) (lf 765702099828031524) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375433) (lf 9003002003250161090620) (lf 3375433) (lf 3375433))) (node (node (lf 101716168319113) (lf 8264925065921484406828) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410953392339) (lf 936856487451033668) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306159669) (lf 1098968476817391652) (lf 66528306159669) (lf 66528306159669)) (lf 878294296783290396))) (node (node (node (lf 2885902347) (lf 107214866432052) (lf 2885902347) (lf 2885902347)) (node (lf 31339638579237) (lf 123151745351732) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057749) (lf 7231925392399170682888) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 1044936275599491120) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 8855211860285916020764) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 882810539452432392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 1044916484390125588) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 7305793459875714990136) (lf 3260709) (lf 3260709))) (node (node (lf 1026915284114751620) (lf 6862972514117985091624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 1044940128319766570) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389500973) (lf 1098968476816900132) (lf 8389500973) (lf 8389500973)) (node (lf 3473761) (lf 8560280149878373056580) (lf 3473761) (lf 3473761))) (node (node (lf 90068884532267570048622626) (lf 9150404810258172526636) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327135158293) (lf 111063493083210) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 828753598149492774) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 783718705078321192))))) (node (node (node (node (node (lf 286725) (lf 837761900606865448) (lf 286725) (lf 286725)) (node (lf 129204361732267) (lf 9150422824656682041388) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832804051) (lf 990907379560972370) (lf 14832804051) (lf 14832804051)) (node (lf 8121147479) (lf 8560136018197622521894) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 119859854393396) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 1008922871206674484) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369941) (lf 7305739390291907379208) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609204125884) (lf 936852081955274800) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361555) (lf 7822203199355556839452) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 945860934235734024) (lf 1548349) (lf 1548349)) (node (lf 15638241445) (lf 7305712375291212873748) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 8560172056890246201400) (lf 3227943) (lf 3227943))) (node (node (lf 30239724199943) (lf 8855220874082240544808) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 105015977410608) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194343) (lf 7453286336677250744356) (lf 16175194343) (lf 16175194343)) (node (lf 3195235) (lf 7748542346939895201862) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7158066364012550996100) (lf 107213926858796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 9150666019036560490540) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470204565) (lf 7305577260705321746440) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710125199416) (lf 828755793683021866) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 1008913531397734458) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1008906378532159542) (lf 1499191) (lf 1499191)) (node (lf 1135030266232471708) (lf 7674728314962298044424) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023615) (lf 1044943972181000240) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 8264961085922410414108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95509714816837451367415836) (lf 990896931314827284) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911047) (lf 7748515297854340235284) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 8560235107285029503032) (lf 3391797) (lf 3391797))) (node (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 7315628107) (lf 936853737799548978) (lf 7315628107) (lf 7315628107)) (node (lf 111225898279995991730552880) (lf 7748479277853414228004) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3441009) (lf 9003002015344788996178) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221798021) (lf 1116987276527599660) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 7822257252446690033710) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354475983060) (lf 9002749773083725561864) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389615675) (lf 846770195682263082) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 1080981571400237142) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 1135023662652096584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 9003056017858387312648) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 127550597431344) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 9298113862040845713436) (lf 1564827) (lf 1564827)) (node (lf 1441222253529727024) (lf 1044940127917113380) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 136905372803303) (lf 1044916484659019796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506497) (lf 8560199080687033729084) (lf 3506497) (lf 3506497))) (node (node (lf 57727112224777) (lf 9150593959243499175976) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 891817742196850748) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 8560199067492894195748) (lf 16846332147) (lf 16846332147)) (lf 3539321))) (node (node (node (lf 9740205152082650513412) (lf 981880387217866798) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 92484965266054652776169490) (lf 1080963973643681844) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53332555817045) (lf 828737101985349640) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 882803388063301680) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 7822176177757792567324) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 105013293342740) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 747678909252026388) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 936846586276347954) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 6862963506918730334248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 116561454579844) (lf 1098983323579875366) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943787) (lf 8560054952304818077732) (lf 16040943787) (lf 16040943787)) (node (lf 3162451) (lf 7674737355146901635140) (lf 3162451) (lf 3162451))) (node (node (lf 1044936279962468516) (lf 837764092583641132) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929206034056162730178) (lf 107759388057668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329169461) (lf 846767993437683750) (lf 68727329169461) (lf 68727329169461)) (lf 107212853116956)))) (node (node (node (node (lf 1106053) (lf 963877533915988008) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 1008900880974020652) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134705007206611) (lf 1044956072647655516) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 7748515307749944885286) (lf 16577880279) (lf 16577880279))) (node (node (lf 1417355) (lf 136352529055796) (lf 1417355) (lf 1417355)) (node (lf 33538930286629) (lf 1008923970718318644) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103322218715) (lf 8560117987306438590472) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 1098981670956531760) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 9297942725255005323292) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 1098983321566609416) (lf 8389107771) (lf 8389107771)) (node (lf 1099005867796758692) (lf 6936804515414115024916) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3195179) (lf 7674737348549831868472) (lf 3195179) (lf 3195179))) (node (node (lf 88859811084653856798556166) (lf 954855485616848936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077023300) (lf 111063492804656) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943791) (lf 6936804524210208047140) (lf 16040943791) (lf 16040943791)) (node (lf 3424615) (lf 9002920943954426413126) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630585349) (lf 94562832375852) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 837765192095268910) (lf 103915460059301) (lf 103915460059301)) (node (lf 12618104422856248573974) (lf 9002677715489687502856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 936842186350526506) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 117660831105096) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8265105215404137693238) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 7674737322161552801800) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 1044946171204288560) (lf 8658067577) (lf 8658067577))) (node (node (lf 12684861595) (lf 8264979100320919928860) (lf 12684861595) (lf 12684861595)) (node (lf 139100905906333) (lf 860278799299035172) (lf 139100905906333) (lf 139100905906333)) (node (lf 15503777959) (lf 9002893894868871446548) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 9003056044246666379320) (lf 3506487) (lf 3506487))) (node (node (lf 57727112241189) (lf 8855274917277769089064) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495245659191197764) (lf 105015306715186) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 132507124957392) (lf 9002857874867945439268) (lf 132507124957392) (lf 132507124957392)) (lf 3539313))) (node (node (node (lf 4765048839) (lf 95668450787374) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688749) (lf 1080959575597318190) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510733439131) (lf 7231871349203642138632) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 882798992701292586) (lf 16980599003) (lf 16980599003))) (node (node (lf 14295408773) (lf 1135026965952036954) (lf 14295408773) (lf 14295408773)) (node (lf 3825655849) (lf 1135030259721961544) (lf 3825655849) (lf 3825655849)) (node (lf 1892581) (lf 6567779561946705330196) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 7305739413381651562546) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 8265123215508996046876) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 105014500917286) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 6936723459416915230756) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 8117504244514963456060) (lf 3195205) (lf 3195205))) (node (node (lf 57728185999369) (lf 783720896652492844) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 990896933999181884) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 936838889694953508) (lf 16577880243) (lf 16577880243)) (lf 3416479))) (node (node (node (lf 11342520455) (lf 1080971124630487086) (lf 11342520455) (lf 11342520455)) (node (lf 133603213598867) (lf 954865381221548084) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241869909) (lf 936823494652854280) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245789) (lf 1098976173398310960) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237129) (lf 9150341751067296202780) (lf 1237129) (lf 1237129)) (node (lf 103916399648923) (lf 860277697908342792) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 801722100888240148) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 9003056040948131495986) (lf 3440925) (lf 3440925))) (node (node (lf 88255274414894044026257412) (lf 8043555127638289121320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 860290894329774122) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1126030764498567338) (lf 846766893926055972) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3490135) (lf 8560199085085080240196) (lf 3490135) (lf 3490135))) (node (node (lf 1044936279962452104) (lf 981879282806980652) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8929206034056095482002) (lf 945864786217418822) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 91266713255974) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1008913529384468508)))) (node (node (node (node (lf 1138823) (lf 1080971124227833896) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 16443482325) (lf 1099005865245966440) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 7453376409769309945894) (lf 2039929) (lf 2039929))) (node (node (lf 94568470102148) (lf 963877534855512118) (lf 94568470102148) (lf 94568470102148)) (node (lf 64325255864357) (lf 1117012562409111604) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103053766813) (lf 7305757404690416893960) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 945863679390810160) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 954848888547082268) (lf 14698373275) (lf 14698373275)) (node (lf 4094074925) (lf 105013292957716) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 7748461254658811691028) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 9002902921859335503928) (lf 3359023) (lf 3359023))) (node (node (lf 100616656707719) (lf 1116985074618105896) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 127556167467056) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 7674674287159932289060) (lf 1974385) (lf 1974385)) (node (lf 3342697) (lf 1098987168515063878) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122437) (lf 963864889196724268) (lf 1122437) (lf 1122437)) (node (lf 103365704237220) (lf 1080959575597154350) (lf 103365704237220) (lf 103365704237220)) (node (lf 1108003719927611542) (lf 6567779555349635563528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114361) (lf 6936777505910978658346) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161436819) (lf 136352529055816) (lf 14161436819) (lf 14161436819)) (node (lf 11437512780695877238806) (lf 9150666024534118629430) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 106390194929471084095471648) (lf 7748542312855034740744) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 114356457701424) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730837) (lf 954848888547246108) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135011022429847708) (lf 860288694903832612) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 66528037642313) (lf 909808495837659156) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440955) (lf 8117450201319434911804) (lf 3440955) (lf 3440955))) (node (node (lf 31338833174537) (lf 1080956277062434856) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040730827) (lf 891817741928415288) (lf 16040730827) (lf 16040730827)) (node (lf 1990771) (lf 8560172045895129923620) (lf 1990771) (lf 1990771)) (lf 3342709))) (node (node (node (lf 11208417415) (lf 878301994572759086) (lf 11208417415) (lf 11208417415)) (node (lf 3288703017) (lf 9150593962542034059310) (lf 3288703017) (lf 3288703017)) (node (lf 138003407855771) (lf 765686706665242632) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 891806191956049962) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237139) (lf 1117024662070427760) (lf 1237139) (lf 1237139)) (node (lf 8120639541) (lf 8265123246295321624660) (lf 8120639541) (lf 8120639541)) (node (lf 1876131) (lf 7305649324896429572116) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 846774593728774194) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 8855446047466539712540) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 882810541465698342) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461608) (lf 8560036937906308562980) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211591) (lf 945859283089244220) (lf 3211591) (lf 3211591))) (node (node (lf 101716168335497) (lf 7822203208151649861676) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 891820491177246788) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 9003001990056021557284) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))) (node (node (node (lf 1384585) (lf 1135014320159031342) (lf 1384585) (lf 1384585)) (node (lf 1089973376418857106) (lf 1116994970222805044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241869853) (lf 74774038839304) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719037) (lf 936849882931986480) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1515669) (lf 774704902646890524) (lf 1515669) (lf 1515669)) (node (lf 102816351084699) (lf 860285394489851912) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 891794094777827348) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 8560136028093227171896) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284316102818) (lf 9297933724652820332584) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503777927) (lf 936853737262678058) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930605) (lf 990882084149395492) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375457) (lf 8117513256112264724548) (lf 3375457) (lf 3375457))) (node (node (lf 58827831877675) (lf 1135001672419278892) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995624981) (lf 108858899685446) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028053) (lf 6936804525309719674918) (lf 139104933028053) (lf 139104933028053)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335435) (lf 1135014319756378152) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 8855401020266358947884) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416725) (lf 6272559592575707807752) (lf 16443416725) (lf 16443416725)) (node (lf 113643749955258445950943288) (lf 8560226090190170095654) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 1117024657037197364) (lf 64325524299797) (lf 64325524299797)) (node (lf 1008927827197329564) (lf 8560136001704948105224) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056439) (lf 1098986069003108400) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477269) (lf 1080949679992504348) (lf 33537319477269) (lf 33537319477269)) (node (lf 8389107757) (lf 882810540257738772) (lf 8389107757) (lf 8389107757)) (node (lf 16040927463) (lf 8560136008302017871892) (lf 16040927463) (lf 16040927463)) (node (lf 3195187) (lf 7748569360841078079544) (lf 3195187) (lf 3195187))) (node (node (lf 8486322024707362447522) (lf 7822239234749645635624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436432453) (lf 860290894866645042) (lf 5436432453) (lf 5436432453)) (node (lf 62129454063665) (lf 7231970443788607258660) (lf 62129454063665) (lf 62129454063665)) (node (lf 3342701) (lf 1098989367538319434) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1351813) (lf 1080958476085461027) (lf 1351813) (lf 1351813)) (node (lf 61026049810471) (lf 7822239238048180518958) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711950549) (lf 7305649318299359805448) (lf 16711950549) (lf 16711950549)) (node (lf 16712016057) (lf 7453331375972059414570) (lf 16712016057) (lf 16712016057))) (node (node (lf 10182836931262867980292) (lf 1008922877850550356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 9298167921729048674362) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821457) (lf 9002920909869565952008) (lf 17248821457) (lf 17248821457)) (node (lf 1056881) (lf 1098993765584617520) (lf 1056881) (lf 1056881))) (node (node (lf 221207) (lf 7896161312436369653788) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 909832139095752740) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205487820840) (lf 9002956945263654748180) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375425) (lf 7674737350748855124028) (lf 3375425) (lf 3375425))) (node (node (lf 26940786647049) (lf 9150539916047970631720) (lf 26940786647049) (lf 26940786647049)) (node (lf 13960298694) (lf 1044940129259290680) (lf 13960298694) (lf 13960298694)) (node (lf 7986896947) (lf 8560181053094384680996) (lf 7986896947) (lf 7986896947)) (lf 3424633))) (node (node (node (lf 1122313) (lf 107214061240366) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 100060390408244) (lf 1466419) (lf 1466419)) (node (lf 1126020867820241050) (lf 7453250292487068925960) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 70926889558125) (lf 990885383758381098) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 6420223628153316507676) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 9298167939321234718810) (lf 16711622825) (lf 16711622825)) (node (lf 1892515) (lf 9002749779680795328532) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 882803390747803698) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 9298275991627431346204) (lf 1400995) (lf 1400995)) (node (lf 5704851525) (lf 945860936248999974) (lf 5704851525) (lf 5704851525)) (node (lf 1925227) (lf 6936741473815424745508) (lf 1925227) (lf 1925227)) (node (lf 3424585) (lf 1044938474891575356) (lf 3424585) (lf 3424585))) (node (node (lf 128105521160357) (lf 8855220876281263800364) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605361361107) (lf 945863686705791044) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329415221) (lf 765703199339659302) (lf 68727329415221) (lf 68727329415221)) (lf 774708756574732316))) (node (node (node (lf 5033517067) (lf 13086818356) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 131948912115764) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555767837) (lf 801715507710803976) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975676) (lf 101162317971504) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1946378259) (lf 9150359765465805717532) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029098) (lf 882780300131205128) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564517) (lf 81371108605972) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 7453367412465659838520) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 783718698971414568) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 105014769844266) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824881924623630630956) (lf 6789203550022498926628) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490145) (lf 9003002007648207601732) (lf 3490145) (lf 3490145))) (node (node (lf 90068884478223274941366282) (lf 9297978762848117375020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045637) (lf 1098989372571549770) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863572) (lf 7231970444888118886438) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 878297596123529256))))) (node (node (node (node (node (lf 90119) (lf 92369916067880) (lf 90119) (lf 90119)) (node (lf 129205167038635) (lf 9297996777246626889772) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916741) (lf 1044950575089516626) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 846767996659007526) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 123158389325876) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 1080980466318344244) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820701) (lf 7453313342881852227592) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 990895278289027120) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 8264925057125391384604) (lf 10537361547) (lf 10537361547)) (node (lf 4094124085) (lf 990896930509520904) (lf 4094124085) (lf 4094124085)) (node (lf 16443547845) (lf 8117369114535909539860) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 882806689282687032) (lf 3309863) (lf 3309863))) (node (node (lf 56628540203047) (lf 9150368779262130241576) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 103360468844592) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974511) (lf 8560090981101837107236) (lf 1974511) (lf 1974511)) (node (lf 3228003) (lf 8117477228414757322822) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1089541) (lf 819749701120606252) (lf 1089541) (lf 1089541)) (node (lf 59927477755949) (lf 9298239971626505338924) (lf 59927477755949) (lf 59927477755949)) (node (lf 9003002017000365523092) (lf 7453151213295266594824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554793) (lf 846770192460939306) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10403094675) (lf 1080971125435793466) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 1116992771199664182) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 8560172030501967134728) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 108858899480624) (lf 1958079) (lf 1958079))) (node (node (lf 10478164998020239958042) (lf 9150404801462079504412) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399599773) (lf 1044940126843371540) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911015) (lf 8117450179329202356244) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 9002956965054864048184) (lf 3424565) (lf 3424565))) (node (node (lf 26940786663461) (lf 837761894499958824) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241787973) (lf 945860937054306354) (lf 6241787973) (lf 6241787973)) (node (lf 111225898279994892218925104) (lf 8117414159328276348964) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457393) (lf 9003056058540317540434) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1105927) (lf 1116999921515298860) (lf 1105927) (lf 1105927)) (node (lf 130854635823274) (lf 8264979110216524578862) (lf 130854635823274) (lf 130854635823274)) (node (lf 1794139) (lf 747672308155727880) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9002857878166480322602) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295408787) (lf 1135024766928781398) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 1008926169741606984) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 1098953083654602760) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 1099005860212703280) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564823) (lf 8043744272225569259548) (lf 1564823) (lf 1564823)) (node (lf 1441222253529727008) (lf 105014367191076) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 132506789404841) (lf 9003056024455457079316) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 909830486070214716) (lf 3522881) (lf 3522881))) (node (node (lf 31339370061833) (lf 9298167911833444024360) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223433) (lf 909832140706365500) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 909817291930681380) (lf 16443662547) (lf 16443662547)) (lf 3187075))) (node (node (node (lf 1188989886728839174) (lf 1008901984982138926) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 92487031301390908245950482) (lf 1116992771199516724) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321755) (lf 846751500763267080) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 990889780730806320) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416376981) (lf 8043537106642709839900) (lf 12416376981) (lf 12416376981)) (node (lf 11585104750433446281242) (lf 107764958093380) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990819) (lf 9002758786880050085908) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 8560280139982768406578) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414894044227608610) (lf 774711499716657192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125357547602052) (lf 105014769352746) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 765702103854563364) (lf 16846250187) (lf 16846250187)) (node (lf 3293523) (lf 8560181070686570725444) (lf 3293523) (lf 3293523))) (node (node (lf 1044928033423917192) (lf 94562832252972) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8043744303020015894674) (lf 1098986074036666436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582389332) (lf 882796790993518630) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107212853280796)))) (node (node (node (node (lf 1204357) (lf 1008898686447255592) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1080958476085690412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330785941) (lf 120959097733212) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 8560172046994641551398) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286277) (lf 138549404860468) (lf 1286277) (lf 1286277)) (node (lf 33538930286613) (lf 1080981565829988404) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709890977949) (lf 828737105475076104) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 891820483057057840) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 819740897712701468) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 860277698713649172) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 7231952420594004721684) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 7748524324844804292664) (lf 3244331) (lf 3244331))) (node (node (lf 100617059377319) (lf 963862685005807656) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101424440460528091144) (lf 114362027737136) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1958119) (lf 7231952429390097743908) (lf 1958119) (lf 1958119)) (node (lf 3178857) (lf 8560226107782356140102) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483200005) (lf 107213927022636) (lf 2483200005) (lf 2483200005)) (node (lf 11611234469) (lf 95662343880750) (lf 11611234469) (lf 11611234469)) (node (lf 14430134471) (lf 6125057697579801018376) (lf 14430134471) (lf 14430134471)) (node (lf 141303956283625) (lf 990885382684278826) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 119859854393416) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 8855401025763917086774) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695248) (lf 8560181037701221892104) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067569) (lf 111057922768944) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832345243) (lf 8855274910680699322396) (lf 14832345243) (lf 14832345243)) (node (lf 103916332482716) (lf 860280998322323492) (lf 103916332482716) (lf 103916332482716)) (node (lf 9076870068535266164902) (lf 8560181044298291658772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 7305793462074738245692) (lf 3522871) (lf 3522871))) (node (node (lf 31339370061863) (lf 9150422822457658785832) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495254456089575498) (lf 1098983324385181746) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 140753663541456) (lf 7305793448880598712356) (lf 140753663541456) (lf 140753663541456)) (lf 3178869))) (node (node (node (lf 10134560903) (lf 95662008336430) (lf 10134560903) (lf 10134560903)) (node (lf 3288719401) (lf 1116988373153153070) (lf 3288719401) (lf 3288719401)) (node (lf 121510733373595) (lf 7453232278088559411208) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 9002893906963499352106) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848892909928580) (lf 1080987068958376032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 1117024657037197384) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 6789140490831622602772) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8560118010396182773810) (lf 3219847) (lf 3219847))) (node (node (lf 794657) (lf 8855419025868775440412) (lf 794657) (lf 794657)) (node (lf 581699) (lf 860285396503117862) (lf 581699) (lf 581699)) (node (lf 136905372803241) (lf 7231871364596804927524) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293509) (lf 8560226102284798001212) (lf 3293509) (lf 3293509))) (node (node (lf 101716168335525) (lf 6715398563727063498796) (lf 101716168335525) (lf 101716168335525)) (node (lf 1843409) (lf 1044940129527726140) (lf 1843409) (lf 1843409)) (node (lf 16846315731) (lf 9002947946860493013028) (lf 16846315731) (lf 16846315731)) (lf 3359103))) (node (node (node (lf 11342520455) (lf 1116988376039227438) (lf 11342520455) (lf 11342520455)) (node (lf 837769598262853778) (lf 963872580610506804) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605909) (lf 945830694041813000) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245757) (lf 846777889042399280) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1515671) (lf 6420241642551826022428) (lf 1515671) (lf 1515671)) (node (lf 103916399583387) (lf 860278797419986952) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 828743699055116308) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 7231970454783723536440) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 8264916056523206393896) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 882810541734133802) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194667) (lf 882795691481890852) (lf 7584194667) (lf 7584194667)) (node (lf 3359067) (lf 909834884116725828) (lf 3359067) (lf 3359067))) (node (node (lf 1400875) (lf 1008900880973856812) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 990900782491205702) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 1098969576328527910) (lf 139104933028083) (lf 139104933028083)) (lf 1080971123422527516)))) (node (node (node (node (lf 1204359) (lf 1116985077504344104) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 8855392013067104190508) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832803989) (lf 134153237332076) (lf 14832803989) (lf 14832803989)) (node (lf 66528440393785) (lf 8560181054193896308774) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3154239499) (lf 1008913531129298998) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864341) (lf 1080987063388209204) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218709) (lf 7453331357280361742344) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105591) (lf 990899676335603760) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 963856087936040988) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094074909) (lf 860285395295158292) (lf 4094074909) (lf 4094074909)) (node (lf 7986798631) (lf 8560117993903508357140) (lf 7986798631) (lf 7986798631)) (node (lf 3211569) (lf 7674755362948341383224) (lf 3211569) (lf 3211569))) (node (node (lf 100617059360903) (lf 1134999473396023336) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 12818677808) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695729) (lf 8560118002699601379364) (lf 62129722695729) (lf 62129722695729)) (node (lf 3178861) (lf 8560235117180634153034) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11074084997) (lf 981879287706239020) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 1116988373152989230) (lf 1433647) (lf 1433647)) (node (lf 1761493) (lf 6789140484234552836104) (lf 1761493) (lf 1761493)) (node (lf 17249018089) (lf 801734199408476202) (lf 17249018089) (lf 17249018089))) (node (node (lf 7748434236364146507923) (lf 138551552344136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9298276005921082507318) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450596896) (lf 8117477194329896861704) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034785) (lf 990907372917112880) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832607389) (lf 1008892084880998428) (lf 14832607389) (lf 14832607389)) (node (lf 138551150084252) (lf 860290893927120932) (lf 138551150084252) (lf 138551150084252)) (node (lf 66528037642281) (lf 936830093601931284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 8560172059089269456956) (lf 3506491) (lf 3506491))) (node (node (lf 57728185999399) (lf 1116985074618269736) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040730823) (lf 909832140437930040) (lf 16040730823) (lf 16040730823)) (node (lf 8255348851) (lf 882795694166409252) (lf 8255348851) (lf 8255348851)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 837765199141748782) (lf 13355901063) (lf 13355901063)) (node (lf 7583703085) (lf 9150666020136072118318) (lf 7583703085) (lf 7583703085)) (node (lf 138003407790235) (lf 6936741458422261956616) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 8560199070791429079082) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237127) (lf 1135039060579942512) (lf 1237127) (lf 1237127)) (node (lf 8120639529) (lf 9298167936022699835476) (lf 8120639529) (lf 8120639529)) (node (lf 1925351) (lf 7453223277486374420500) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 9002857882564526833714) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 9298167905236374257692) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 891817740720455718) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 747687705345048612) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293511) (lf 8560280145480326545468) (lf 3293511) (lf 3293511))) (node (node (lf 128105521160359) (lf 7895990184446622285868) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618231379) (lf 891820484734795844) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 1044925280752042020) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 1138699) (lf 107214597963828) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 1135009369000722484) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 1098953083654111240) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 945857082320945200) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1515657) (lf 7822194192156302082076) (lf 1515657) (lf 1515657)) (node (lf 138001260109979) (lf 860288693024784392) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 945837291111579668) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 846777892263657528) (lf 3195173) (lf 3195173))) (node (node (lf 8412490009117514285188) (lf 783718697629237288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 945860936517435434) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194605) (lf 1044925280483147812) (lf 7584194605) (lf 7584194605)) (node (lf 3408225) (lf 8560235113882099269700) (lf 3408225) (lf 3408225))) (node (node (lf 32438747488267) (lf 7822239236948668891180) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158341) (lf 1098987173548294214) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 7674674288259443916838) (lf 139104664461525) (lf 139104664461525)) (lf 774711505823563816)))) (node (node (node (node (lf 1597579) (lf 783720904101576748) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 8855419034664868462636) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206597) (lf 666607514862911496) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710259515448) (lf 9002956955159259398182) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422724115) (lf 1135014320695902262) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 1135039055815114804) (lf 64324987297813) (lf 64324987297813)) (node (lf 9298167940976811344028) (lf 846751503984590856) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056431) (lf 936857579513495600) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 1116978477548339228) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 891817739512496148) (lf 8389107741) (lf 8389107741)) (node (lf 16577798375) (lf 846758101054357524) (lf 16577798375) (lf 16577798375)) (node (lf 3309875) (lf 8560226100085774745656) (lf 3309875) (lf 3309875))) (node (node (lf 8486285992611741450374) (lf 7896026211044618059816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315529803) (lf 882810542271004722) (lf 7315529803) (lf 7315529803)) (node (lf 111225898279995991999184976) (lf 7305757420083579682852) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3285391) (lf 1044949470007853136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 1080958479508570156) (lf 1613957) (lf 1613957)) (node (lf 11142328842871013425166) (lf 8264961095818015064110) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1843413) (lf 7453223270889304653832) (lf 1843413) (lf 1843413)) (node (lf 9445854497302812360888) (lf 7674692304856976687146) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981059645083369476) (lf 1080980471888609364) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 1008922871206674504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589652176) (lf 8560226073697495678984) (lf 140752589652176) (lf 140752589652176)) (node (lf 1056865) (lf 1044956066809086000) (lf 1056865) (lf 1056865))) (node (node (lf 221199) (lf 8043735265026314502172) (lf 221199) (lf 221199)) (node (lf 4094107697) (lf 936853736860024868) (lf 4094107697) (lf 4094107697)) (node (lf 108807456308923179341512744) (lf 8560280123490093989908) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408193) (lf 8560181066288524214332) (lf 3408193) (lf 3408193))) (node (node (lf 57727649128485) (lf 8855401018067335692328) (lf 57727649128485) (lf 57727649128485)) (node (lf 15973613770) (lf 105015709368376) (lf 15973613770) (lf 15973613770)) (node (lf 8255332403) (lf 891802893421166628) (lf 8255332403) (lf 8255332403)) (lf 3449251))) (node (node (node (lf 1188972292462395396) (lf 954858789453594670) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 32439284441139) (lf 954863182198259764) (lf 32439284441139) (lf 32439284441139)) (node (lf 1126020867820175514) (lf 8560054936911655288840) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 70926889492541) (lf 1044928579286925354) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429642899) (lf 756690502795198492) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475176) (lf 9150666047623862812768) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990891) (lf 747678905225494548) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 9002893911361545863218) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 6420241649148895789096) (lf 1466531) (lf 1466531)) (node (lf 5704818693) (lf 990896932522786854) (lf 5704818693) (lf 5704818693)) (node (lf 7315742763) (lf 7231889378995314442276) (lf 7315742763) (lf 7315742763)) (node (lf 3457353) (lf 9003056046445689634876) (lf 3457353) (lf 3457353))) (node (node (lf 128104447385737) (lf 9150368781461153497132) (lf 128104447385737) (lf 128104447385737)) (node (lf 133604958691475) (lf 990899682979577924) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867093) (lf 765703203366191142) (lf 68727597867093) (lf 68727597867093)) (lf 783715955829489692))) (node (node (node (lf 1269899) (lf 116559171977268) (lf 1269899) (lf 1269899)) (node (lf 64325255864371) (lf 136347495497780) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389402717) (lf 9002812823478508863496) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 1098979471933243440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959660571) (lf 9297933718055750565916) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 891817738707189768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 1098959680723877908) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 7674728341350577111096) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 7822203205952626606120) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 1098983323848310826) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 6936777502612443775012) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 1044942872938086468) (lf 3514795) (lf 3514795))) (node (node (lf 90068884532266470469812234) (lf 837764093523214380) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995510293) (lf 945870283775557712) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498644) (lf 7453331373773036159014) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 92369915904040))))))
set_option maxRecDepth 524288 in
private def p27694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x132e3c384ca8f0b1e1426547838f06132a379c78b09951bc63c484ca82831bc40a046d38de60502005c6d300151b2e365800a889312a4224442b895610aa216c4ab08590f661a983d88967129c25944af894e12ba258c4a7096141ee0a7907aa0df0ce4837436986aa0da282fc15b20bd416619c90588dc3140c370503182b240c2819c1592065401635f9004a07f158481f500d86b240320bac15902e93fd61a78ff4a11300fc7e24fbb892a3eea7e6c5051f993f560208fd48e3b010c38e4245867a09120bcc15902f105ce0ac817284170574105420f82ba083a106c15d04190d961aa836486c70d541b1460382be180a161c33b05850b1619d82c487cb0d6c1f2430386720c0a17ec33905f90bee19c82fa8343056c0d0419d82b606720d1c15b034508460ae821084df057c137427382be09ca1f6c35b07d90f9e1ad83e68337056c0cd437786ae0dda15fc33b057d0b0619d82c084ef057c13b427182be09c213ac15f04e9084e0ae821287370d641cd43eb86b60faa83ec2db20f9412e0ae904aa03b142480e503b82b240ea7fdc15f1ff53f8619d8fe09f9700fc7e5442580861092843c5010bf5091e0cd81a10a4e091a396c72d0edb1dfc3b6472b8f7e1caa842c5890b55420e8338a9899cf066c0ce800d099a05e2498c09f1261338e6718ce6a1031b943d94361869a0d8283fc4db0032067a83ec33b0c160364160507b894e1afc2594e0d861641da1f4c35b07d1338e83d8ce30806383283dc3fb07ee338283cc31b20ef11f48334fd7867a3f5a83ac4cd02ed41ce0a5830b01fe04927bac3fb1ee93dde20183fb1eed41c60898148a0cf053c833506f8c9e0bf225bc4a7096d0da601c8368a0db148c2ab506b8b0a160c27450698676036415f5065820a009230dc14d08fa129c35b84b30c363e963bc87bd8f7e1ef27bec4a7029a11f42594e1f9a863df41fc8fa492630d3401880bf205a0d821f4c5d307d123f68328931061223f2673cce71c3e0fe47094ebd9d3a33fc1fc8ebc87d302d41f45067894e1afc25990090691419618d830b14090bfe19c82fea0c7050c07c47118e761c42830d05d20bf01440d0505d8a56149c354426782ae099a82dc35b01560fa282cc64f05fd3ffe3608ffea0af0d6c1f450558a22012c2a0806520a71e4c36ec7730db9414606c82c2a09f056c291819c86030ce4180504d8672193c180504b8ad6022410850498d5a17843334249867a09220bdc1590a1205ea823c4f10a8116462c8858d09d1409e54e8a95204e2a82822c38909e20d82821c6af0ccd410619c85c50b920bf281fc15500fa07fa81ec159046640c23a7c7730e9d40ee285804502f140e628485faa06f0284017829f07f63f7481ac6e3017d1b963b986e4a06700f40b95031807a05ea817c679082a17f2816c7510dcf1cec3734fb98a5a3ee2815c0bb024940a61e783bea04f1abc321857308e619a42d187cb0f9a1e8a812c6b3068d408e00286f48dc314146db46398e361b82315c62b0c721aa2810c07d03f9407e101820507351c6e3e3871aa03b05640208178a037406c27e84f91f05406e6db84f51b711d3636c874ca03314140bb426b804a3efc13582c0a02f08bc80ac03d02ed3f067e08025020a052238ac7d10e29404e25384b5024640463bb86eb8f9a1baa324c64b0c9213a20bbc15902ed067e0ad819e9f73056c7dc4ea99d6a0e8c754500f8b0209442d2500d81060e6a805c4a7029e401425a90098e8a1df63bf877ca00f0b34802c14f0695400e01d80a500494006323810305cd3ffe2c186a89ffb0ce432b86a89ff7174c05a82729ff30a2c201809f01813fde279816a9feb1464026836e9fe705a47f8c0631fdf1bdc36cc7c90db13fb62c485ae9fd7054437a874b0f1e05ac1b085e30a813fa60e281689fcf06fc10b81689fcb198420085ec8f331edc3cc4fe38cc617b2368c6d10f6217b27f0c61101ca0b027efc3fb014203027eec4fd053e05b27edc0c10dc71bec3cf86e28c4f189c31786a89fb3161c2d74fd78b1209220bac50502e9381e2a885b38c5218dc35445ad8b5a1a642d940a79dee073c70340a5814e02940a44fd582b2073c0b94fd38e361f1c3d74fb78b260efa3b0c33d048d1a162c983c28d071a0c34a86848e13057c7db46d58daa1c223abc7730ead1d4e3e387608d9b1b343a9470b81b20522212c355084900163e3870a80070014001855f03f93f4606d81488f2314441b646cf8d9e1e423aac6cf0ea91c761aa841b06c90d9e1aa850b06cd1c0e38187c90e393f3e282850b1efd3f3628085031b71109628384249f970d542818366884b10941b44243867a090a7e4c7030f921c327e3c35506d11c063e387009f8b0d541b3470f8f6e1c3a7e1c15902f5102e055840b019d3f0606f80e300493efe07080dd00493ef606b80d500493eee326810b08b93ee602c81a08c0702a4139407380da01cc01245fd8c0613442fe49a585aa0b2416989a49f6f02a42e482729f6b04240838ed09f63056c00c84db034505a60a881689afb35f47d88fb51b5a09ec76b4d7d9afa0a4413c828d1b153ed613f82951afd3ece6b682891cc53ec66be8fb09da302a401284e504e935f67688285053635f2768cd9b05023b427d8cd8d1d960a2477c4faf80aa05227d6c03b019d356e11082270452356a7d5c14f068d) (q (ReplayFast.packedGroup 6 0x120435f909f123d423648f90bf1532423448f826d153a1af41948a7501fe123c446888b218e094c8658a36a19b3efc16150cb867a052c18280750122023411881271f7a090c37581910e7e299c1a380a521930b1c07c50c794ea03fc0a58305216e43163a286ef024d42fe54e900f153a09b41948a75123e120435e909f81fe052c182909e84db09b419b50918cae1182807c3cd14fd09b61368a9d07a242f42474a6781220234012468d8c120ad6069842c84db247c550826d056a2a622c1c0d905810ad624186b1029a123c18283cb0ae612d43bc87770e561e7c334868d0c82190c3228a9514ea045419c9091146e0804181824304ba05f40c78a67217e0ad2136c337201e123c446888b06661b1c1e985af0b5a1a7c2c185850a9613a4046823104da01cc04d426d821a09b418150918b02094c848509784021d82807ca9d066e2a8480783cf0ae608c475a8253212d42f603a809aa12342dc813d0910b45403e2d3900f15393f9e75a8fed0b5e087c2c1820d1c59123e86290bd204e2a644ca8305091e247c19689f30d7e053c12a90b4891f431424790bd0d823f9c8138a99132a0c140a684810d7e42bc25a81bb0f021cec7d550c5a04e2a64861c3c714fd42fe0688148a17b42f48138a991542265418290bea183024c4f950bf88fe419c853c093214d42f68138a991542247c19b833309060c148138a99132a426c833508f80a2067a810c6b108fe15ec81084b4a04f123c813908f07a642f2847c48f0d8e423c4ca50bd94fe42f4636843f00e22a241b2835d1d2542f602e809aa177148c0cf5027891e403e3638eb1878a3f62347c10b08bd12ee2968376891f123c34c86950d562a744ca830509762a641e586c904b219dc82a891f029e42bc195832d0692119c4f98743152a15dc3d3810b0b46117c2c0868ba0961d8451b44bb932a2a7424786c304b22a8434583cf097610fc54484851d611a2e54e85a7879229fa247ca9d132a0c1453f848f04b2169c48f909309322a622d3c995153a096453f853907920c1435e90b70e7a1d0c39887a70b42403c2d28577146e1a3c2bf89f3065229d407f82e903de1d822d0c5a70d161682247c995153a29fc29c83c915421abc2b982590b4e1eac3be848f15321e2623f84ae891f29fc4ca8a9d079214e455082590ae61abc2d387a30f3e1eb439d90bb123e0c143c486690d1e123c81350bb953a0c1485b50b9829a12d285bc14b0e2542d685890b38e8a1df425b5055860a053424090ae8e271af41a4448f891e3b02115c14f0d7e0d2439f871304553f9e1828fe720aa265419689f304aa126454c8a7f2127053c35f83490e8a1df41e384b687b70f6c7dd44998932424a858c6bf069142ae01b8178a0ab247c82a8a990902247c82a8a99029a0c148558a7f078e42be35f8349215b402425a50ab932a429c7f3891f20aa2a6453f83c7029a0c141948a7521531afc07f909ea14f09544f950a58a02155a851c7a70b4942860418094a13f049c80884b4a11b10fc8465055a0aa424e1e784bea0ab3f9c24b8a890cf226548479055213d424639d87aca11f096454e83d31fda093c51b508d890e2a22841c0371ff13f9e8418aa11fce420c5508789887e1e22841d08d132a0c1404989f304aa420c4ca908d012627cc12a908f00e205cc09b8d74a11f42344ca809313e60954849508d9542247c847891f14fe2a8419b83330d66052c182899521360d243a2877d211a2a644ca909b21220f3c25f843f205e2a2484fd061087e30cc6bd80f300e2332c20183651add424602e8233212142763be87aaa13709641278a9d146e080484cc5890ec1425e51b90958b261d82849d061212335d482a8c32a11f120c2448a99087e2a22846c3c70969422e2908556a0c308cc819505580ba12e404d50518a060d8a822c643089140de3bc876b08554086334901f8f3e1dda809c1b91aed401e3a2877d20f53ffe3a786f08e231c443794ff98a0a05e2027c04f02911e262428a888017002c378414182821e227fbc58707813fae01b81729fcf11fc54c4fe587ee33ca7eec0b50ba609d27dac00d002e033a768c4fb1fd51f5e19e814884d70cec135424782b6091a3eac33b20a11f4e1c190548fa3056c83047cf829a404a3e6c4f51fc91f2e0af8fb48f93057c76847c7805a4112325c64b1ffd1efe0a890368f6f158481047b186b2407a3c8c34f0f211ea60178fdc8eff05447fb47738d7e401a3a4c0311ff11d1e2798fe684cb055c132416582a205920fdc15503f507fe0aa81fe83fb05540fe439786a20e5a25ac4a709690dbe1a7836e8317054c0c5418d82a606320c4c153031105ae0a8816a82cf05440b3416d82a205b2134c15704d10db61a7836c8da71d24369473b8e921d1a397c7490e5d05063bf81408ddf1dfc37746ff8e761bfa36fc73b0dbd1c8639d872080171dcc00547678ee61d9a3d3c7a90f4d1d7e3d4875e8a371efc28d47278f7e1c9a3b5c7bf0ed51d763df875c8f3f1f343e547718f9a1dc23b1c7cd0ec51cce3e687328e4b1f3439247138f9a1c4a3c3c7d10f0d1dbe3e8876e8ed31f443b447318fa21cc2394c7d10e511e363cf87b08e731e7c39c47198f6e1c6238bc7c90e2d1e0e3e387828d971f1c36547658f8e1d92349c7d70d251e2e3e986928f131f5434947878f9e1a4a28dc78d0a35) (ReplayFast.packedGroup 6 0x445619c833b04e209bc48f84d10b92003c588817916ca0a7c596511386760cf4888c05103353fde1e88ff6a21f19143c3510d92262a041898a6aa13f427c0b4424582ba056c122510b87c610d2884c6c50a9e16aa86ac5d121a919a632286688af315e401251078a0e4222882c6c707a612fa881c761049208140c984e8a20300ac0e084fd052a43fe03290fd9fde05aa87dc1150cae1172446c6b11119041e083810521f301c40358024a1ef03fc32282e6a09b0ca482650f58c12034c15950f38906049a3c5cdab193e06f474547338e661e2a878c6ff0de543be752837d1d3143b67628cc3037a375a80fc1c11aed19ae80f866aa1d743ac8768d97037a39ea876c1cb038a35aa875cc65191a06fc61b50e98ef21dec3de87a70c461a442cf50e7815e0092801c08102ba400a872c0810129156e0a6855aa1c7039421a50e18c0a187a057c0b3015e05224a9c47f0902119c4a950df88fe120423c8944a1b7003400a8094a1870ce4858c109029142be08483008d87034c30486c30e8104fe107858b027d429e2c983c08e6f034c39b509b8aa207a2174c91f1af9040e0f883090c8e040c85882e90e661cfa82cc081041d400619590de9e9b053c8584f4b821241622d0d0590b9217fa2adc0ff0c8e11ac17485a1024d15662ac84cd0ab51ec62c9909504921ec40c881931d630ddc1e14ea9832e0922742c0c7019a0092550c0cb02712a762c98248953315a41084a75829a0f2c7b949f381ba0afa4cac25f2001247e054826e911b12cc80f86668e5f1cbc349488b86b60d6422d47378c120ac22d3c10f0291168637787368af3080c3b0454b8d9e1e1207ec18f0485013e07e8a9d0a962a643638eb1009d152e861804e8a8f1a84340422b80720d9209fc56b077d03f62d3804f827e03f402790a721c5081e0a790ae809f03f409f822b111a222c5c78e85040e27cc18e8309154229d4084864f05fe022c047809b0292013c0568024840f024c07ec0fd027e081c54e84ad8d823f62103d0e5040e436c48f830b14ea04fc5c7888d1116026c04680911f7a01ac2d0814887bb3aa47494207840e27ca191c5092029081e48f813f04560c6c74240fd923e04fc1158aa101fa27cc191857b1ea103f648f8aa1063e247c55090e7153a03f454c86c7027e3f6207ec91f1542439c54e86b3045604fc2458f4d042a43840a5888d111612b425a84a509421ddc1f784470dd6049c094902101f603f453a909b0cae2654180822f040e368c7a885ad005e15e42a5854702da13a437a85b507ba1d941ec8f4aa1cf4384872c13f04b2438e85e8994a1c304fc115831f1d09436e09f822b1d090d268628348a1271bbc3a24a95a13e0d8209fc3d1027d29fe3b48775096d28de06d84348e2b014401247138efa12d209fc3cf153a04fc12b89f30e2604fc54e8253146e095c4f98259132a2a640a786bb090212d43bb86eb04562234445902114ea425c100869f04860c040c885a1821a299a136c08f1f8107be0f780ff04d904fe54c814f153a2a6409f891f0d7608ac446888b0e2a27cc2bb90db15422a542d185a10afe160451b833d0ec2092453f853921262654184819114ea0424327820902920bfc056808f00492a56115888d11161eac3d6877d0e7612d4858846706122a54045808f14ea042c7dd864d0672052417f8fbf1ff51c5654e8a99027e1c4e049891e847f04140838024827f1aec24084b5215e1dd43bd830b063e0c6c38a87a714ea2a844f9864f0d76402c115813f146e1c4c84b82010afe41342d280fb0a6219f411a8509012243840bc413f8d76402c11585810b4a14c411f813f14fe14e44ca90e1858e02643e781ed017208bc831904c847f14c4163823f02fa06dc4ca809903d509b6189826ca1bf042482650dd8d2e1a7434050db863a3a2a86cc60d0d5143562e686a8a18301047e1508d8d9e1bda345c1090d15408607f830b024d3f9e02080f89ee7120c35884b48e271a6484b468b8402425c320c69f0601123e07f826d8c8a0ba2115c26d0d1608ac1e28137091e430c115c68b21821c4c115848f95320ebe36384be84574304136868b091e0c1484689f3075e2a8419586c114ea190451b824b03e23f9c11546418b1216c47b9809a875f42344f9814f0d7e1c4c13683050cb2408423f857b0662190432184b502122a543bb845f0ec60e541d750c78a0e3f1a860c3d10d154236049826ca0ab1acc1a486690f3e1cfa807c75f0ef53dce0ec8fd68d172a742d3826d153a3dcc34546c38ed610b2345c26d0d16403c24cc6c30931403e54e8aa10ae61a2c1e78eb48e2704dc136468b953a09b41828a990d76403c82a832b065a27cc0a782570e2642bc3a184630f4e15dc23385a3152a15fc2c0864d02161a2c22f505595422a6454e826d060a11fc0a790af1ee7095c8604a898efa12ba136c26d20aa2a643618a890b4e3ac454e4a8984da415454c86c31512431c54e4a89a11a27cc136905515321b0c53f857721aa12fc24b8a8906ba3dcc86bc03f06c9435682a83cf15314156861848f20aa2a74869c07521a30f4404d5055a11a27cc12b90548b1b090c124858d0421433e09386eb0eee12c282ad055123d432e0b5909f8dfe1d42846c26d211a1b0484f8a99218f0f4c7ec509f84da42343608eb1213d42fe21f85fea13f09b41948a75123e))) (q (q (ReplayFast.packedGroup 6 0x1dfc0b482870502085410f8b1304fa2db289fc38300963fc289ec02b0706012c7f883390efe05a41438281042a2ca413e8bd0a27300ac1c1804b0dae01921b7c511069e055c19c833b067a44e45888081042a084c0b4855d09ae137c37a81a30d9a1e0c00b836f0b8210a482b8c08a2770ce419e872ca2730e8c0408339067a084c105856b042a2e360b486f7171a1b3c89bc5970a7d43c619c833d17ce2fdc5a48c1700660e248788b7f07462ff4396c0830e5944d63a886df00c943c6025821f1fe53f1e36e8064855308b45af908909d6142c2818507067a0cec266819d034a068c0288339099e005410984d1002e09dc89a8047001a0d947e382a917e6104c5b08bef07360e945f44fc7968a30546098b7b080e106c10f8c070f7e2c9a154c339067a084c7e38b2f16fe2da45be841b082600ac89b828916262de43bf82a90f993f1e288834f02aa43c45a48b47166644dc20d855f0f062c3c7e387af05161f32878c155070614441a7802b22722ebc60b84070abe087c60581690b8243c289cc511069e44e41448b650efd44e689b8155175a106c209855f162e2ea43c1829f0f5e1f3289bc5bb0b72101c5d35135961a2c2c57f8b0915da2bc457a855f069e14440a8821f0b760a243c186f502cd44ce846853ea263157c3c1512f8dca0302896c6cb0dea05aa890c4d904ed447e5a281cf177943261058b68a10308345b446e3813e0a1c3714fc788262d0a5b2c6f516c71b343c84b618d420514203841308b92d7e19d833d16bb14b402c81a296b7135c00a81a296b308d404a4b57889640325aac05306ed2d4e2cb857c96a340d40b6441f8a0e107c1b14b4f86720cec5a6c0b50ba609da596c50306d12c4619c833d22492ae6022850b1f8d109610c82e3140d0aae16780bf210217aa13ec131065d08b619c86a70d3608b45888b6315722d4c2128b4d044e09f45b085ab0b2e27c453980930616247213ec22d05562cb413e81dd03be2d440a390c895730aac5968ab90d420ce434d8233207a0cbc2848b4b826e19ea577c14701f12ae61558b2d067208cc198442586720cec14e828316ca2d3c211c5c904e108b65b1822d08462d9419d8339123e2d3c350869b084a2d4c33e82850cc62484517c30b14ed1096116833905562cb4119832e845b108c19d8339123e2d3c1558b2d00821a8434d833d045a3f0c267820d16c62d2c21281350cf60cc2116cb6306760ce448f8b4f084608b45a5827d05562cb40b7903d084b2d9435083390d362d4c33e82850cc60b8c53b422d96ca0aac596827d0d421a9c34d833d045a2d345b1867d16a60a143318a39067e094c5a88a9f03ba16aa211cb6305562cb402085091f860cec19c891f169e09f42128b5507560e8c1d48b5f16b22d6c119822f08462d4c5a68b4b05c601d45778a2f0bfe13641d983d10aa22d5c5b083830b2e2ae2517c07505ba18c40f5472d8ad6084a155c72d169e0aac1438b1104f6447a155c27d145e44840f08aef00562d745aa850301ea2c44155912d0dfa1b9405f83ef06c544b68908a2f04fa0784577802b034a05ac27c8b6296bb28bc13e912103c22bbc01581a509fe05ac37e86e50c7a03d458882ab017e0fe41f7840316ba2d942e3912b8a0217fa894c1331f59449e488830d1241448613e81612242079a892c08104151b8e05f86e30efd448603a827ca23b0e0c288804b06dd1c7e017871e945f09f40a38a2f223701d407c511586f614448234a2f84fa058407981e2931f14841bb498d945e094c53e472d84fa069419c833b04e209bc7fd891f0b9202745ae8b1116ca0fec14f802f09fa1c7e81a816a85531e3437d427d84fa2cb488e833b0552262419e872c84fb0aa419d833d04fa29fc5a7903b16aa0aa45b2898d16220aac0188403131e16ec133871f206f1b9405f4a7f86720cec138826f09a2003c0bc498fa22a0a2c5a7498d96ca0ce419d891f008244945a7817904fe14145a887d3a2460b7a13ec27d13121cb688d8a2a86d300e47e242ab86720cec04e809f04de2d3a154c2a9058e44a459691270c2a448407a863d01ee10ec5888b6115de00bc27981c50fa6263c30480d321ea1cb421642a9a24e051c34d86a514fe18fc22082a916aa140c7e38369008603e2154d12116a2449c53f8441131a110c21d8b6522522cb419c833b08060fdc1fe8b11123e03cc5a78aef05520aac0e0898f206e26424c6c2cd13190da6281836894ff2d448948b2d14fe06ec5a64a7f96a20cec19c912b123e2d3c15582a92242449c31880f30876110c5b08aef131e26444c5814f0d7e0e0c1c58a7f085944ae8908b5122522cb48938147162203e4318843b0882110c5b081c3131e26344c8860901a601c489590c716a944ae1ff83f9206f40dc83d5129a24e051c894901d0a1205e401b863501f144a681d8b55224e44845b291251622100c894863d16c203dc2208aef071229e2894d121224a449c0a3869b0d4a18fc2828179006e03e2893d1210676013c16f82cf16a144965b2833b008205e42828b612246013c16f861916a1448e34d86a501ea18fa88ed115169e0cec88e5121a22a2d3c19d9121165a447613d828916a244745b25121a22a2d3c13e8b65051609fc588911f81ea2d4213ed115169e0cec80e8b1104fa2d4488ec63505bd446e1278b4ca23300dc88bc50902f1) (ReplayFast.packedGroup 6 0x12c1a6833b067a157c5c68ed1034a066c0ce8be9002a135c2878bab07462fe41cd836d0eaa1e142e083ab180e112c6064b8d97c22fdc5bd8b5f17e22aac584837d0096058419d833d0dae1b341198b8d179e067488f914706de2eaa768cb5f17e22aac584837d009600b40324bf7a2762fe41d18c1296b70ce419d833d041a2d6c1054bed97da2f8427b8c1297db13b42788be286df09e41b74aab83a2444a0abc2a902ae2aac27984f116712aae5f084ff1689055e1548157045924c619c833b015209da3e9c2cd15551e461be91008eaf027c05f45f9880624c22eccb0d0c322bda2b6c02f038243fa206c4d903390dbe19c82e314d50d3e26f85fa84fb44d41b041d586761f4a0abc27d02ae451c0ea834f168a0a245d5434fa28e175c5af833b069e2cec5a38b3306f616ec13f828b17da2cd45878aed17ee06943e9434fa28e2d7c19d833d051200cc5d08bad06f60dbc0cd81a5229205a41128b8083ab2ce41448b9e82af09f45af815717aa2f8459c8be30a22075457d8383038a00ac864816a83ab2d7c5ea8511222607540d28b89176608942cb861902ce423429e415784fa2d7c20685bb0bf2055c59d8bf30ada07141a7456d96be2fcc1d187910ada157c89d8b7082af17e40ab8b4700661764585911303aa06945df816b0c321bdc36791148bb30dec288804b038a44e4366836c82af17e41bd85110b76055c1a6833906760cf42ec8bed15da012c5fb81a50336067400a84d704262cbc2af86f10eae0db25fbc51102ae0d341d18b3d22762cbc2af913f0de12fb62eb86a70d361a9488981d50b562cc459a863f0b2e186456745d98b760ce419d833d0bb206940e2819b033a444c3c8801509ae157c1098af0881b09f45af8bed17e22d145d58033169e2fa460381a507ee05ac37e874f06c20df41bc840d16112fb61a68b5f17ee2cec5d08bf302a200cc5a78be917da06942dc83f702d61bd437e86fb0e9e1e343e385ed228615c43c14bf786f642045a78be9034a2fdc5a38c0900660fdc54aca9502d52fde5f481a5169e0dec288834d06720cec19e85d9168216e41fb8bf70346135c26c8277003602a41098b0f165e00c40aa855f1ffe0d825fbc37b069a011c0288aed0f8e2d8c3a54be986720cec19e819b033a005c89045d9806605441bd8511069a05ac76886fd0dee1d3c3678361222a14fc2ec856f0f0509f613e8be922662fda864c6f70d9e14fc2cb8b88a1032d7c19d833d173e2e845998bad00660dbc0cd81a522921dfa5fbcb5f06720cec19e8bf72282451c5998bad0066432426b836f033606948a48169042a087c8405149834a144437b86cf0a7e165c5c0436fa192135c0198339067a0054028821315ea2da40e2836f043e05a2864c03306720cec19e819d0346069400a805115ea0dbc0b48215043e43228a3c33906760cf4138826f09b2005c0d14bf786720cec5fb514186720cec8a0513386720cec899914197ce108c5cf513396be0ce419d837b17ef2e842118bf697d30ce419d8c1508462eaa13ec27d17c217e62fc8be9161143c6040821297d32d7c5f8837d00962d140198c13172a06f41128ff2971b143c1b645f998260ea4206c099180109f619d833d04fa10348a185f917ce2bec5f1911303aa01440d28b891766068c112859704f6133426c81670dee1b3c29e86150bfe0fbc20e8b1d160300bc37145f996be0cec19e80330bf22c2c60b8bf322260754028837b034a2efc0d1827b099a13643bf86fd0dee1d3c3678361222a0fbc30a85fe8bf300cc8a18b5f074615b489d85f90aba157c8788af1222607545b38b6b0b2e09ec5b8837b034a44cc0b645f9874615b43c885b50b8217e22b6c03322862d7c5808be90ada444c1bd81a5171917e619d833d0bf206940cd819d2226005426b8b050736112c1d58b068bf344ec0198b5f06760cf42fc8aff15e22c141bd821f02d21bf43a7836107560fbc8a08b068bf300cc8a18b5f06760cf402881a3099a135c87881690df21bdc3cc86cf0bf2165c5c883ab16ae2e4a2fcc53f0a7a15f41bd86150cb22fdc5f684090bf145165da8b8306f644da3c8c033069a450c0ab83390f0a1bcc3aa86ff0f2206943bf816904f6085410f856d20962dac0ea8af08f232d7c19d833d0336444c0238aff06f61e428a1cb5f06760cf428785110346014457f456d8d420ce4353833b067a085487884d70ada068c00a820aa1e30ce419e8215044a087c1068b66881b09f45af833b067a2ce45768b3b16922d1c1bd911300a214440d28b310346165c26c853f0f1e10341d18b3c881b0d340ab913b165e157c206878284fb055c5af833906760cf413e81a5038a066c0ce8b3916762d245a38047002a135c26c850f069a0e241098b2f0abe0e8c59e87910eaa10343c2427d96be43c413e8bd516762fcc1a7c34f07462fa21a7c38900662d7c89d8b71043e05a437e86f70dba1b3c1a7859717150d3e19d833d0a7e143c0d1804700c909f613e8b39168e0e8c59e8511069e055c89d8b2f0abe44fc37885b5081b17045a0833b067a0eac5a1840d2283112c04183eb0736005c26b81a2a27f00b41c1804b1f8d0dbe016913e84fb0e0c025802b06de3fc419c877f02d20a1c1408215163a09f45e1436f80560e0c025834f06de44f689a87c686df00ac1c1804b06720fbc1b7913d227e)) (q (ReplayFast.packedGroup 6 0xa4c0b586fd0dba2bc437c87190e9e0d840ab81a916e2055c26f85c90e9a1a945cc8b7f079208e410b825a83372d3c2018b6303362c125b1c403169e2dc42da85eb0c2a2d8c0cd8c0696e30ce419d827096c70264353869b00ea16bc2ac4b098f2a1e4c5848033169e055c5b88b8d16c60a7c0b586fd0dba2dec5788b0496c72d7c0198157161a01245cc8b63182d2e365b88033169e0ce419d80f717722dec2118bc096f70a7c57f816a96e32c645b880f715d52dc658a803302ae01245948b63844a17662ec816896bf0ce419d84229613055c0d581a715e603dc5c147958f261e5458e4b07834e2e2257fc3fb014240d2578c04900bd1efe1fd85b91fc51e565c4825d169e2f743ca82150f7e2aae12e91408f2b2c445b782170f7e45023c9c3390676247a0fcc18703f21e0a3bfc16b034e06a45c1474d86720cf4878435386720cec48f83528e8f0fdc2f5453f8c3217aa1a9c353169e0ce419d853f16461d1c1fb874c8e8f00cc1a68157035a1d1c5758049071244f23a3c33906761d1c3a6c42316551d1e5a78b230b72150c07b81648a8700cc0ab81ad0efe1bec3c685eb0c3203dc58c453f86a600cc1a68157035a2d3c19c833b0a861dfc37e86fb0dca1d3c3c6853f08061f1c0cd8b0501ee02fc5dc809d0c3209dc2da85ea8a7f00cc0ab81ad0efe1bf43a7853f0e8e0ce419d833d0102084c26f82708e8f0d345a78b7707f21f1c1b08af1070a02645ba453f8066055c0d6853f0efd1c262118c0a8a7f055c2898339067614fc13846a5961a0264601453f8b6a172429f454386a600cc0ab851306720cec19e829f04de09c400d85b509be17241098b7f0a7e1d1c5cc453f869a055c0a986f50f06157c60b435384ba0ce419d8353123e450414f8b1c86a72d3c5ee835302ae144c0d6815306720cec19e826f123e09c400d8b1d0b6a137c01782130efe2dbc37a87830abe2f8a154c239171108b6112821f16cd074e03190530a7d040e12581028337028405f4165852a0a7c58c4157845a0cec19e82a902ae413c0e981d90a861a940cd81650e1200cc0168aec8e130cec19e85230346005c006904f03a61d345988b490e120cfc59b479196860eac5a3474d86760cf429181a3002e00343a6828d04f6451c5ce8709175d1d3627f833b067a148c0d18047209e06940ec8b5f02d61bf436e874d17162bcc1be80648e9b13fc19d833d209e06943a6816a8f1f04c404a474d8dfa1b7419d833d0a46068c023904f034a017c19d833d0a46068c00b800d209e07645868709067e2be2384c41d0262033a0b2c19b0d4a150c19d833d0a46068c023904f034a07640e98b3915f62e245f3802b0e122e7c13d874d02ca17662ec86fc8eab137c109474d842a085c5ad8b6e8d4b0cec19e904f03ae07643528aee8e231d341b046a58a860cec19e85230346413c0d281d903a61a9459c84fd15f600ac14a816b0dfa1b74023805e8d4b0cec19e85230346011c82781a503b2074c5af86a50e220ff45a18b070f222fba388c4fb0e221d5413e4785966e0cfc598475586fa2fbc1d58bf28e232c1c1d58b0a8d4b0cec19e85230346005c0068133082e033a2ecc6dd00bd09f6016827c8a870cec19e85230346011c82781a503ae07640e98b5f166a2e0c5d98af7176a13fc019837d1fe6085410b8b5b16d5066e19d833d209e075c0ec8aee82af0aa41168b5f02ae2aac5f687550336150c0d281cf17662ed43ca85110bb21a9236bc40920ad17665af8bb515ee012c2ec46a58f1e1e122ecc6cd06da2ed21b7c5610e2240fa0cdc15b06760cf46738b5f15561d542ec87950336451c3528af5046608bc578836f15f11a960cd914716be2aac3aa85d90f2a1a945d08233045e2dc41b78bc48d4b17640168b5f15561d543ca81a50096018c5b186d68bb3066c3aa8aab16be2f5457d8383228e2e7c119822f17860dbc5b7454382b60cec19e8ce683371d545f68aab16be2d6c0cd81a5039e150c5ea8afb00960e0c2ec87930dba1a9401380648d4b2dbc5c48bb30d4e1a6c352817b17ce18fc30c8be30b56165c10d8a248bb32d7c5ea8aab15f60e0c2888b89034a2fb429f859717c5150e5af8aab0f2a150c0cd81cf0bb200b40d2833b067a019402381a3099a40c20cdc33b067a066c0068afe8bb31764498c509206117665558af7028e1a6c352863f161a17647f38b091556450c5af879515fe069482387930e9e0d84201893096132aac013803112632bac7e184d11262013c13f8af495ff0cec19e907503391e561bd838915fd150e36f87951556150c013802d0062450c5758fd515ee05ec2ec904703922bca2a1c6df0f2a1d441b08b7b07de2aac5af814706760cf42668509033a068c0d281cf02e2005c3c280f90a86033a3c2cbbf176a14448a24543828e03e409987850756150c5c94785982e0ff460745438756165c60886190a851d565f68aab16be0cec19e8be117e22c24016837d0eaa1e1436f8b7b0ea213342848361033a30541fe840307ee073c0b88c0d164e301c5c6840a8f0b2d7c5f88aab16120df4025802d06760cf43c284cd17d206723c2cb5f17e22aac584837d009600b43c28be9834a01925bdcaab0f0a073c5bd8fc2971b051c09980f896f7051c7f3478586760cf40cd800d02ed1d566098bed17c22fdc5bd815516be2fc45558b0906fa) (ReplayFast.packedGroup 6 0x28c413181f88283055c0b581a717090196055816500ca2c740a08215043a2c445b7414182ca2e7c140815706720cf40a08b6f05c60aa45164141813e00bc14086a10d3644ec3a68bd917c6157426784df17120d4427c840f0dea1be437f871b0f32061c32c867d0afa05042cb863117c1061e0ab8153067a18045f385bb0cc61bcc133818714710506017828115ce13e4114840f0dea1bec37c80050e361ce43cc814116de1d342ae84d7171215f42cb85950aa22f820a0c09f02ae0b8c2af81fb03fe09a419282650afa08f411d807b0b7a16fc35e811d055a0502004c00904d1103e0ab816b02da069c10a821d16222d9a155c2391629019619c806505562c5c1408a6d05c6103a155c4ff00660ce414c8a6d06120c2c0b686fd0dca030a032c4ff0066055c19d82ab162e0a641fc840307fe2e9c5d785c70bd22e6c2f38635043a0b7c2ff816d01ee069428086fd15ea2eac36e8049071201922f4cb17053213fc0198157035205ac37e86dd175a0d741d48ba501322bd40248064855713fc019815706720cec14082ab081e027c1fc840307fe179c15381a914b605ac18586fd0dca02f22f3c5e90746305c5df8c0916fa171c31a85e70e9917a62f4913b0e9a2ff45db84cf09be18d42ff45e996fe2ddc5b58b7916e6171c5ab86350bcf133c2ff440f96260cd689d8b2107462ca2155c28105c60ce41ae8a6a83371cec3e240ab82ca2ccc055819b161e2cdc1418b3902ae0ce419e82ab165e0b8c19a419b82ca2ce40cd80f516690cd62f48a2c855744ec59e83a3168d02ae0b28b391666066c59a80ab168217041558339168e03d458783350ece0cca19acb4709ee19643a58b490516179c2f640ab8d420ce434d8335161e00ec09880ab0666033c208840f0cf50cd615587090f661d2c5a485bb05161b9c19a474b86721d2a3b3c13707562d0a384c3390dca1c245a4874b8e960ccc09b87908e9719e43c8470986720a2c3a486e702320cba19ac4fb067217b432c8335026e2d0c3e68b468dcf16ec27d8031069a055c0a98231168e2cbc2af86e70de614641d483a316762cfc1d98b3c8dcf027c37380be8bcf00c404f90370f650aae2f38b4107de0ce41558b43026e0ccc33c8b4908062c3c0558fac8bcf0fe407a8b0e83370ce40cd85e70f0a1c245a083f9161e04c419947098f0a179c19c82ab066604dc5a145e78f0a2ccc2f38b4102ae0a9c19c833b067a0aac5a18679026e2d24197827f046228ac2f48b2e85570ffc587803b0555179e1fb83f1169219e45a144c986720cec52d830b121d0aae098840a84f3016c012419b96660aac587819b02ae0a9c19c833b067a09e413f8b37169204c4199832f04622cbc5988239147a0b542fa8a428337066c0ab82a7167e0b1c0ab817d0676026459881e3035e2622155c0b9058e051c155809901f1108e0c584c904cd0aae59f819b87522d1a0b2c16503360aac5a78b4116720ce419d833d04de247c138809d00362c3c26c85b509be13442e4821316922cbc211870906660cc409b85e7168619845a3470996922d0459c8b0f0d420ce434d86590bce1bc65a5832e8bcf0fe410a8b470abe1c241a6815702a61e6c3d986f10afa179c28985950c2a15445a2470987f21d9c1ec84470746403459e44238672137c19e8213165e2d245a08b39161e0fe40ab8b37053a108c2f4c2391661108e19c833d146228b4213830d061628e424d89008557066c5a7815702a60ce419d833d0f262d7c211826f04e229fc00d85b509be134410982ab15562cac6058b7f069a40f41fc855f17a62e6419f8bc103b60774586874b18290aae19c833b04e2134481e879316be108c19d833904e2134426f833d04de006c10987950f7e16d404e819b169e1a8434d867d05562dbc5bb870916d90aae14b81570abe17a43318bc3055608e45c242ab880600c414b833b067a0aac51545e982ae054c19d833d147229a44488187059e1e0c3d785e88f7f055c350869b067a2c4c81e867d16362c541488af08f2b0ce419d826f04e2134426f833d0036084c53f842316be1e4c0ab86a10d4e1a6c3ca8b19162640f40ee867d16362c5459385ab0cc608e42cb8a588f2b0ce419d826f04e2134426f833d0036084c2da809d14fe108c5af819b169e055c350869b0f2a2dbc81e867d17861efc5c44af18cc608e451c479582ae1a8434d833d207a19f43ca8b9117962ddc3dfc239053a198c51c479588060d340ab81530d421a6c33e870917622db40ed81dd0abe2be45e7874b8f8e144c7ff4709880600c419c829d0cc61efc53b87b3061644ba211cb5f182e1e4c5f18b290806108c5df8339067609c4268903d17a20cfc5cb4423869a055c19c833b04e229fc26f81a503b607743a68b0b18262e5c5be80490f8e144c11c874b06a71c040c6419b833613ec27a8be283370ce419d8aab09ee108c60b416584ba059427f84fd228105963ca80330f262d3c0ab833916120b1c0d4819b16462d7c595816507ee16e40b586fb0df22c543c687190bda19641a98709066a08541188b13165208e42b9825a8e13055c3508145067a024c09b8b1108ba2c9458984730472085c4ec46a586720cc4049833286a70cfc58d419b82ae2c240d4879500660d4c5a7833906760a4c0b586fd0df61b9436e878d15e2066c35283f90e111a960ab80330352)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c08f81f6812f13fc01983ef02ae0ce419e818116562f4c574809f081e1bf4372874f01820d8408c811f023a046c2648c11055a0c2c516831f030a29dc04b84970da629c43c083c7096106060ab8339067a060458d8187866a2c4c17182ab1459060627f8033013e060481a81408303027c2dd84ff0066103c37a86fd0df61c6c372878d04d21d2418985ec8017019400380ab02ca060400581f5060a00cc1f78339030608b437e86e5030e118c09b8333092e12440c581f30a862ca20f9c157075207cc1538543163107ce0ab833906760cf452d890f1456298c53082070472156a0c5c15702fa0cf45b48b9b175a2e040d483a9047225dc5d2809903c5061e35083390d36061c33d8333023207cc060400b801609940c5400b801609940c3400b845a002c5d683ab04c310545d4423b87de03040508409174d08b627f80330efe055a005c09f0066002a0fcc47503f106060558065000e05940c182c709fe00cc1a683ef02ae054c0c081f5045a2c5c5728b1316522cac10f855f0b7605b413086f50df61e0c3c685170a2a17b42f5865b0cba1e1c3dc8622845b06040fa818307de08ec27f8033045a098c2a1816c84c7060c2f38b7c845b060c27f80330a8608b40b6423b83ea00cc0ab815316d22eb45d7821f0f522bfc5d383ab03ef10145d441f589462c5c14f8bae830309940c0818b83162ca41438bac8317061c1438324830313fc019818b0dfa1b940c3818103e7027c1928bac830f061c592418b86720cec0b6816b042a069419885f505bd06061f780be80cb001c1f780ab02ca2e7c58e802f050e027c032818316de06045f1821f16a101965cf8b1d050e00bc5e18065081e060627c8be280cb2e7c58e809f050e00bc005c3ef2069001e055816502ae01940058b9f163a060c0178287013e2dbc003818b055206020c5cb0702ad06060c086f502d6131426082670e06062a0c0c7010e36108a003c0ab03e6060c5b78165173e0a1c0178ae702ae054c19c833b067a0a9c1578bb30302001c5f38635109e28b416f804f05ca098c0d286b917c6187c27c855f0f7205ac3c386f50a2a1e0a003c15703062dbc0a983fb08022f745ef813703ea08543d48be317121bd42af81a7000a1c043db81fd17b2001c5ab844b031a137c1f28519085e2f520fac339065d07ce0c08165173e0a1c19e8a308303060c5b782a902ad002e03280ab02ca002a05ec635205d002e00580bd162e0ffc2018ba904ca2eba05ec00b030202f40f983ff07fa0fc45938b2b03ee2c8a0f9c00b030202f40f983f9080607d46088c0d180a07de28085c70c6217fa0fac40307f2027c143818109fe00cc1a6815702a61a9c09b81f502d61bd41328c0b03ee03dc58680490d9601f45fe844b16ae127426f84b907ca10bc1e041f782ae0cec19e8bc1054e28ac11c8b9883eb055c0d38265173107ce0ab8b2504ca128c59581f3034e2c520f9c3f7164613fc019815702d607cc37a84c70a1e14643a98b1f085e0ddc00b83e7088e112c590807d072d02f60ab81ad0a2602f40c38b2503e6099459541f389fe00cc1a6815702a616ec14483f702d62c8c37a87830aba15845ab8b20830f0eac59440bd82ae06b427f8033050e027c1ff840302d61bf43728187023202f20c3c157035a13fc019816b0df21e6437a8701000a1bfc1a68339030e0cba0f8c14b0691061e0ab851302a608540c38c171732157c11c86f303f6098c0c54187867209941998c0f172619642af8b528303060c58983ff08062de41328b7e8017060c019815700162da4589818103062da41438187067a28c44f4824b16cd061e0c18b69013e0a1c27f8033060a055c10a816d16fa1bd437e86fb0e361d94372878d01820e8c1d583a916e62de40c3823b16fd061e2dd826704d217b42f582a7055e123c32e86230f7a1cd20c1c2311621002e0058157030e2c5c5d7829f067a2e0411c8a30830306b4371400b830e07dc251800b030e128c27f8033069a0f6410b8b988017027c27f8033069a055c0a98339067a16ec2a187a902d608540f88181030605fc52281f303ea002a2a1c09f206907de25184ff00660d342de85bf03ed098627f803302ae06b4865854283ef07c40ab8339067a28044ea826103ee06122a1c4ff069a1f1c2a18aea89470a241438b2a830f061c251826507422c922dfc21f1651128e03e8157067a0e8c5d68287013e16fc0f88a31030b13fc019834d02a605fc0c2912c83e30ce419d833d154628f40f889f6830f061c27f8033069a2e8c590828717f6087c1ec418789462ca45d684ff00660a1c0c3816d0bcf085c5cb4187869a061a2dfc4ff00660d342dec21507b1128e10f85bd162e16fc37a876507562c9409b86790946111c2258b2303f3028c0fc45bf89fe00cc0ab833b02da05a413d81a5035a2c6416f8633164d16f610f84ff00660d341328325050e0f660b68187830e1bd2192c3ab1751099619c81370cf20cca11dc1370cf2128c2528447089608ec05081f909722e9211dc4b917fd07e62e083d880cb02ac0b28065173a2f0c58d834d006613fc14381410dea2f440fc83a3178e44ec0c38b6c83f32c6c2018bd307f22f2c2e383ff179a2f4401984ff173a0a1c0a086f50d9a055c1d18bc707520d742258bc907ca0ecc2148ff51789061e0ab815306720cec19e8a5f14da) (ReplayFast.packedGroup 6 0x8366d584d1099e1a7c34c820d1ace143c6c482e3084a279434085f70506336c099c13300c9109658483190849280e4f88307140500e61af848f0a62134434f86990a1a19f46ed8b0d03ce00e42a18b0a9627094c4774b0d891e376c34f86990cfa14c428684d1099e2bc4585cdab16120a1414e8d8907b2336a578c69f007e29dc586448f8a12073c0ed817115e22b942ce8b0b091e150e268869f1625123e34f86990cfa13445848b17091e331c142829d18fa0f64615448f89a2133c36683b51632123c7308285053a38dc1ec8cea891f08e42a18fc9091d2c667ce8285053a3b8c1ec8d34962f3e84142829d1dca0f6469b4b0b8d3e1a6433e84d11c462c2c589cb0d0102025408482ff21860ae4587c0ad04e52c3618090af02220252585cb09050a0a746f983d919c92c264fa830d13c92bc60ed850b034a0b1c79c80a7193e133c3a78e450102083c11b87068e9f08e4383435fa0660d7c2cb8a050366072c3a782270436353452d8d5c8e9f133c2668b0b0e9e141c57883a91a9e2c2461d4af18a0e27c41838a0315e2353c6a983a3076a35423a7c69f0d3219f45138a610cc63564622874f14792c2e07b8c38940b1a7c34c8b0b12e219f411385070bcf36741d183a91b420ed46d1435fa066133c6d585e706be16745028aeb8432359c518c0810b26083a2f3cdab0d3e1a640d981cb1aae296c6b382190bcd0d7e8198dcd1b56133c34f869906be08646b38a5b0102355c1078237146219f42838db70132310c383c02d071201243834a31a0662c1c6d5435fa0663734267869f0d322814586867d0be617dc283897312d236dc29a835f1462355c5758b0f0132310a587c0490102083c11b8707891e3f1c3834aeb9aae359c11c824312bd28c66d584d1099e1a7c52d8d6715d628c44b282e31b112c368198b051b552c2e4b889cb8af6272a584c593211d2c1e12b8ae8960b25d418c8960952b25d4186896502122a5257fcdfd070a283a57ac5e513e128166d5869f0d3225c40d981cb1aae179e2f38a050be619f2578c4d1099e1a7c52d8aeb947a0c0415b80b104e52ba618e8315153d2b9634f86990a1219f4555ca75144d296e26784cd14b52a8e0208172940b133c2668c4300a2423c0c08241147a36246b382e3140614dc50245e7899e13346218051030228f412c8a60813f027c2f34a9592ea0c7c46d4a778482416253ac31913e12986513830d1405297e3318a2694b709040cf8015041d28f634f82fd05fe0904042820e8e9f0adc3a7420d84820832518c4d1099a0adc0c0801704ed1cd639a82270432396239acf51043638fa1b7c02b0e690d461a8836e8af309142bc45918b22440a135c4e504d514fe277853e83f313b40fc456d852615b23e8c14d21e51d3e88987d08d170c9c34540e181c21d3a223c02b088d08b606c822c8c1b18348854a2d862643da3dbc14d1ee505560aa87b6932b1afc7d54791806e1e42448c24b049e1fda427c03f21411f36285903c8f8f43ac0dd81c918811efe225839a8f67163410547a9814a033a3cdc51d0a3e1aa2158c60705611e560f1850503d51e4e04087608cd71aec2b9866b14e91e460ef90188eaf136c26985508e9f065416141cd838e073480f474b8f221d2c3ab83830e9d1d2e3c8874b194a0dfc65347918f261d5c3c8874e8f271d2c65047918eae0e2c7b2474f8e9e3dc23abc3870ead1e16289818c8eff1dfc14482871a611dfe682829f1dc11d9e3b38eed053e34223b3c289050e351a3b2cf6b05123b623abc38906fa3e3a3a7c38b07023d9a3a5c74b197e0dec656474b870a0de4657473983be420a39ac1ab0bb11cce0ab81ab034e2bca384c70907560e8c7a147099e6a0e947984705860e0c2c48d4703860e0c2c48b46f38ad6022424a839a8dcf162c27446e3811e022c7de46d78d7e402a36ac087089e0e6a366c08104211b2e34c869f0cf5197683885a721f118e603a808f011617d67de80f88bd7052c81045e98d6e43822f3c5bb04cd05ae0178fdb02d516fe0a887a920461eda2dec0a9019d157615b82de8ab700cc54a454382aa086411c87b68a7b04c47d6450f856e09c2264c417093913160aa84ed226112ee13983028947152c29e40978472025a247c513009206e40c6444789e63fa2211c14f0d7e401c1a5440f8b920f660548274818313fc060436d9f4a188a1b3c23312610d262678210866b172413a4325808a0d9a157c4150cf90aae3de8622855342742d242698c8e1ccc4ca4265a1461d0a131c657022a0c02130c15b02b2079211dc059097508b616c82c2817f027c2dd828b017e18e41344207815e1b5a0fcc1cb226d0136026818c83ef07dc144828b183107de610829f186907d6326845883e715ac1cd418b8096017a0c3c0ef02910616288838300960db20c0c2b70341050636a86f2823b0adc139411b810e022418040c38c22438a060c03302d9025e0c6825b0e321c12032c03b019e002e00d8094800f02ac0b2800700ca002c04b80c301820a041438b1a8183030c27f803307de046c58d8141013e1bd437e87650dca03041f78409082a2f2c0fc8bcc8237030c27f803307de103c37e86e50eae055c19c833d030d030e27f8033162e2e7414c840f0dfa1b9411d811f04c1025e27f803303ea025c5ce840f0dfa1b945ce8b1707de02fc0618b170142)) (q (ReplayFast.packedGroup 6 0x31f201cc4cf0072029c09f81e5044e086c1068d8d1aba0204107824104ae1984113821b1aba133c040820f048235340d78a04841b086c11384cf0a0a390c040820f0482198481941e58d3200e4053813f0d3e07942a5820d067e365c280867d14be366a106c6990d3e36a4280867d144e17744b8854d041a28922eecd8d05a627c22a5c6990d3e152c280867d0ae618621b6c36d096d152e2a5813f067e365a2a5c699027e1a7c3518da91b1a140433e85730a9615341298a2913c20b3c4fe8543831e08b20f2c6990d3e1a8c28485050cfa18fc0f28a27144a150c19f86631e59150e284820c83cb142435186990a0a18fc269869f03ca15cc2a5833f04a627d41268f2d13c20c5c14e828511fe345c76790af0152090410480730f2907962828ef50ae628a416a89f4827f079428085091b52089c2ee85090a0236a42838db50d3e1a6453a8a270d0227c4501813f062e23ec37985428bbb079428085090a0e36d42cd8dcb076a150e1d18dc483cb0b1c34f86990cfa07942a182270bce1774513865f0cca198c6ea8dd91f9a07842a68c45144a283c1c38dcf0c4a12e43e18a891441177634f86990cfa07942a185dd0cc61d3a3c2c6070c451d3e11386188e2b1c546d983a51b611c561d183ab1b851866129859313c117762f38dd903ae089c34f82530bba164c30c45e7844e2aac11385730a95150e0f285431b51152e12c89748a87140c2f341e58a0a40cc0b88543044e086c0f28e428a871a7c34c867d0a86152c81945719f4a12da2a1c5051ebe40cc2a18a2713e2178416e8a248a8740cc0e7817104a615cc4f0824303cb133c2a186cc814f00e4053857103ca046c282833f1e5515c628085091bad079601c80a70d3e1a6433e8b0703c90ae61c3837d1b9a0edc6df41e58072029c34f86990cfa07942b88ddb09a21a9c38a874f13ea0c5c14e828511fe336c15c8d888e9f0c6418f8543011e23c238ac69f0d3219f41264619899e41622eec5dd215e090c477831f13c1177612189e1061a27422b8c69f0d3219f4583854b82e2150c12642b98212180c15c814883cb1a7c34c867d0072029c5838039014e07941af8dd6891f1dec3d3859e86bf18f42ac41e58d3e1a6433e850515463ea46a2829d13e2096458240a79eba14146d54039899e14c401c80a70b2e0d7c113821b091e14246c68d5d01020724107824103ca2812247c0a700720d7c10d82270b2e14c4267869f0d321a8c33e863f091e36b46c68d5d010218640e4820f139209040f2448f8a621a8c34c863f0436089c2cb848f0a96092c2ee85710cc301d43ca4571848215c22eeca5714b207e451a45719c8e18642bd8ae28a97142c247821b044e165c2678eef1c72020410782410f2a15ec04c8ad1070a3bca247c5310d461a6431f821b044e165c24781c913920b3c30c89a31c8e036452d82c2891f086c11385971c72296c6fa81b313950d7e2cb8531099e0d7c284848f1b1a152c0f28a0313e229dc09f454b8a12123c6c689710366352c52d8a03027e27c2247c5090a6207244b883d980ea07b21afc5970d3214c434f86a30cfa18fc5138a2506be0cfc3318ae51b350d7e2cb820d93e207e62f082d51df1050629d8a0e814f00e405385090281029e053803902821a6434f867d160e14c435186990c7e134c268869f1ec23bdc30c81c903f205c4027827f052e3b5468f80a907b209cc070802502220c0410482570496295a0fcc2571391029e01c80a7028336ac08dc33f1b31029e34c85310d46142431f80a7041a2b942ce835f023602643ca411b8d321a7c33e824d04a6046c18c848e82371a7c4fa89cd063e090485788f0814f14c435186990a1218fc34f867d014e046c0a081f9094725c44b9853512cd123e18b89e111fe0904857435f867e3c82126cb0906320c1c503420d9ec23bdc30c8a25009e094c16489df13f6063c3ea41f9836607246fd41418a1214c435186990c7e029c34f867d09a6296c1808111021a2a540e481cb191e00dc38a411b94c209644ba830d12c9029e7b08ef70c3207244b94039899e0d7c01c80a7044e086c08d8a311ab9046e01c835f014e142c0b885430436089c267811b075208341da83a30d9a38f208dc6cd1c75029e2cb8531014e28f408d413f8d3e42bc18b88fa8237046c2838a030bcd046e298869f0d3219f42868a2714c236b43308af51b4e104c50b40a78b2e20f442081a509d61a7c34c850b0a12073c0ed8ae50cfa27c45138571049a07e40a0811b076a029c2c9813e828313ac2cb8841107a1a7c34c867d144e15c412681f9076a0502126cf3b1bfa17742f08513094507e62b883a31bfe325c7a48513071217742a581f88283133c27586cd014f15c42cb883d1082029c1d48aff192638ec2898049012d029e64c8e011ea638fc02485130bba08e40a087848073133c01c80a70a122bac6d540a780720d7c29884d3099e1a7c34c867d014e36ac2868219007e359c366808115e202540f380730212430c05682fe814f05c42a181db039e142c0d282c7099e029c10c8ae9049a1b346ef8e4d0e0e3182053c50b034a133c79c80a7193e1b343a78e44841b1b3439a403986be14c42478039041a28f621281e7006a150a212c4d1099e133434f8a3d056e09cc00b810d03460904180420d891e36ac2988a030b3a3734106809903cd) (ReplayFast.packedGroup 6 0x5a2026c51900990ace39482b28cf302c433c4ae982960c7c81247718ee21cfa544c9850a9625c253bce5f0a0639324afce1112be314a53ace550706397a4afc37d1c3105ce53b817283ef05840fb8c2d050e31fa0b9c95f04b205ca503c02f02d1257e50389708253120c3db901102511b862c98a5880732a2403a803880e70434039413f859e268a020c1c9035e355201cca75008200e42678a89027e140c28286e1076e164c530905912bd1b8628285930dc104fe0f68509007a1e5426884cd0d4e04fc51e814901ae03640d14ae580aa0682544c04114ef164c4c2495f92be29dc1be8a8895a3071c0d78c2e9557375c62183891b6d2a566e08cd50516360a53bca771b6d2a266b0821b1b7d29d607b8a7483b7076c7f546e18a06133c82c895f0f922984370838714ef086c6af4a6184ae2982370c6e118860e1c6e6498584ae26124fec25713f929d602080390136095c16383050b2604cc1e280a70be529861258a4c94bf04541814a5b8af62b4238ac7151b8e36dc1d08dd2930b0954125898494b301640cf4a31985e06cc62049fd84aa26d20a0c95f0282086c6b283831ac1257e621821b186123be0fb8c448f93373410d8d628f8b32cc662837b195510ce02b843306ed19e617682748be7092c52943d9849628d20a9c25f056104ce1e7809a808301040a981330be601d41ec45f387b207b42a68503144a283c0f28c371b1e125c1c383b71b29177635685e10c3d04ce07b82c702a604cc01c459b825a061a1ecc97102e7093c2c989dc82a7054c03a8a0682a700e4020815307b21a9c3518a070a9a166c0b9859d01c2160c06c814901f201fc176803b0f91167616a82c913f5166e4af8d98892f363c3e28c3687b30f6424b82590d321a8c4b082d505921774477863f0be603641a8c33121860cda0c6cfc903190ae62b98a1282a7166c28180390082133c275835f03c215340eb82b91452026c2c98713076a0edc38a89fd0b3a3f346d88d4f02a6146482c81371abe0cbc11c82e1139a176c1a8459d86fa0e8c61f42b983ae15340f081a50a0213ac3708c431bb6355c02482b913ce28442f1827c8b3700e402080f70b3a166c2cb8dcb1882281c0f383b71b7a19e41be8db5076a37141d28dd10826435a33cc4d104a6274c33c8507146119e62cb850d1b6a165c2b983ab142619e46e84a3d80fe04b404a459d9bae16746e68593076e050430c4a31807e04fa514c2530b26274a503c5930a9505066eb81411885281630b878693fb36bc1d18dba92bf140c4af8d8e9397012c13e495f8b3636541da83a31b251f161be8d908e27094c4ef44979b32165c6cb420da01e12da0c0c7b90f8a1ca439d82b302760d1a0b8c2ef042105061c18dbe808305c40a080410a0a14242858039060a1a7c34c86a313e2060431f8a2505aa1ae47968f050bc208345138a210cf6053c4ca84630e8a0ea4389418182e205040c08a252066076c16c89f90c0e1b8c51286b9058e026c1e7883d14410aae1a382ab0e81083634f8699092d05c610680410b36050428285090a1600e44e5903302e2257c16a8f051e3e0ed41d18f1892bf1a8c34c863f02e63c7c129895f1399272e28285090d461a6431f85dd02e2094c4ef80750136257e2688099027e1e52477c25912c5210605681488bcf15cc4fa420d80820504819817103b6073c2cc859b0bce094c10682c705b2026c4e783cf0c0e276c41ec14f06d91d3e0a6836c8cc3020412145e7a06605c40e782dd04a608344ef454b84a609644af414180821414284850b00720c1434c86a30b2e152c31f8a25028227c416a866100ea324464185e3142e10fc5108a0f029e0e142f346f38c0e187a330c5970cc23c242f18a17087e2884507814f0716179a0a0c5050a121a8c34c863f144a05044b844978bc6178450b8497144d152e01c80412066076c2cb82c702670c1404d83c5079e2884053c14f0bcd0106282850900721a6435180a7026618fc7958041144a079616a89f0808314140998f2b0a121a8c34c863f1f5201040b9827f052e3bac6a280a90d3e1a6409883371f5a105c33d4173809e094c16789cd0a86278a020cf2b02e6010401b8d4519860a5c0e389608267141481981db1986073c710804902e206942848fa91f9e134c275869f0d3208340f2867b026e152c7cf838704fa0fbc20181331a89152e1db80951f2202041be8e5f0472274a053c54b014e1bcc03a8feb0de7142428286a30d3218fc512850b13e20b547838c8f0cc30e24507448d87060e247b440a78a96133428480a703b6198424686e3878a026a246ca250d720b1c01c830509a61a7c34c81e50cf6118c09b88fb02960d1c3a2877d0dde12d40938a210202123450f4661899a142416e80a68cbf41ec80489948bcf1afc8598994892f125c33d40a793e22a8c4b881730366072c0068037198e314c0538c2a8a9700e42a585e7006e01d40b945e78d46141428486990c7e134401e90610f2a179c29a813f0c33094c4e9413f8d3e1a6409f45e78d3e1a6412989df027f063c120813f0cf604dc19784bb0129177612c89728977006c03f84ba827f090434f8331066e042409f87d68a9740cc0b881cf0302083412989df0a6a274a0f2c33103ca0cda106c4d3099e090c3668081012a079637190c283030b74819413f961e0c0a053c28b0302))) (q (q (ReplayFast.packedGroup 6 0x13a2247c48f03ed189630480d30d3e1a8c3b5872b0c491e0e6de837d1b691d9e29a853b12e11a260ae815b04851896215873707aa09742ea46218c4a1a2431041c78f8e071c87547238c0e1ae40f3817d0302187c2eb87230d951c963b387c88e47133428681ed03ce104c16c8365001a068a343c3d30b5900e62c380388c3b1ac43c442a184be181c150861d0e4604f43c1461d85421c8c39287310f760b9c343861c8f071ca4158474f8d6e1d3a3bfcad3158a178c5404767844a1d9a2f2c5e5009d1d9e72c82171b991d4e3de90e084ab092c12a89828e5f0954125897c8e2f0c6432f470f92e6093c4ef470d837e069c62846fb9e3e3c341bd8efe8b7f190c2df46cf8d9e372c0d38e1c8dcb423c04d46cf837e06cc6a9468f839606c40de8d54876312141ae83b08953125434742698c0e12a4134466188fe191444640e581ca0b1232dc5db084a0e0c0fb464781a610aa2c6c6610b19185e80884b2891f072c0de848e8bb71d9c247c48f0bb637620fbc1f711dd176e145829f1b0d16fe304872f21e916e6241831f0cbd16de16787848b3f36d40de8ca68adf050c1624561862a029a2a5c6bf215a2652216c605085915063cf87ba8a371aec25b44a78d7612ba247c76719b110963bf8a94884301fc26a84d3011e41921d2c35d0176348c61183831a510e4e18b80a683cb2a244c2854b049e27720c5c389070636ba0b9c619141d00e60b980750071013687e805e8073164c26a8039009a085c11284cf03ca298482c8c611cbe0e0c3ce818a83cb135401c804d042e08942818a61099e4164630879d1c9a0df40c5ce59076e39520aac6bb091e12da026c17300ea01320a8c0b1029101f62cb8f1306f63c1a031c07f0106052421983bc809b05cc03182dd00c6013450784d5007205cc512813314420b1c0b083c7029e029c03e853103ce0c142128a0280fb1adc25b87790f7a0b1c312829b13e1018e02684d502e6069401c816109d607b40f185030a9a28940318237031e096c4fc8717059e1bdc0b4802b0066320a031c04d09aa05cc01c816103da153451286b90a0214c450781a509d615fc0998a21094e053c1e38063096e1de43ba875d0726026c1da807d03ca323a03ec3a30a82321c32d8cbc80c713ac0d2802b02d21bec3c686fd0dba1bd40b081ed0a9a289450784cf026628840a784a70d72078c0be85010a6215fc1e384b70ef21dd404d83b7076a01f482c806280fb053c35c84b70ef21d740c5838c80c705441be851b0bb60e8c785865b1f19013651485930136133c1da83b709aa04cc1d2807d058e0f140b981a5007213ac03190590a02140c0eb8155084231346508ca3009a3162210c4210746313c11c8c5c874b164c26a803909d605cc0d2807d058e026c1e28161099e04cc1db83b50ac2079c280850320b20e940aa456189aa00e40b9807d03ae018a03ec07d1451141e18b865e80fb164c03e439789aa134c2fa407d899e026c1da84d5007205840b981e3076e07b42a685030a0214c41e281a509d615fc82c871302661ad4283807d0b3e32ec65487ab07421df425784ca80fb1ad42b9856f0a82320c57e8ca318b232ac03e82950c2e059c1c986f50eb600143a983968a8300cc1ae83a3075605a45818c87197a32dc37d82950c2e1e342f685b70b721e1c2df8cb48a0f1c4c35a817d034a0544275857f005605a437a80050ea6141c2cf87a50f42146c5f28f071f063dbc726861700fa15841cbd03f0f0e191c1cb451b869a0df472a8f1317ea3e547c586170ac2146c2a087868a0f13ac0d2802b02d21bec3c686fd0dba1bd438986b50afe15cc2b785db03161d4c0028efb1ec639245eb85071ed5176e1be835d07460eac7858f8d17d63e1c14a86170bda16dc2dc87871f0a16fe3ba8405095e28522a0c5b70f05141e30b807d207e0e341cb875b0c8e1e1a265c25313b50e9601581690dea1bf400286dd0996062c7248e0b074a3d8a265c37d0842132c11c83a31ca1132e1d18e1488431a7c34c89db0ae6029c4f083050cf905564af836f18c232ec658804d847201347e4815486df01241b743a58472055203bc115021a0faa031c25302c2079c0d284cf09d6026c1db83b500c641644e984cb0b2e01dc62f8cb902aa0e8c1d28005194e330437a8507007e0d940b38cc508420a7c614407789d600ac03b44cb89d629d46308cb1198632ec1bd8ca90a0e1c7466385bf1855018e1da83b702fa13ac12084cb0b2e1504015806300ef05a437a86fd000a1b9403b8e531cae0df4725803f06ca104c1d28e5a80ef00ac2af815503fa3e2403b837d1eda141c01f83650e3a3e6c04a84071a6604647cb829f1fbd150662f8cb902aa001437a8169006600bc653871d1851018e01581690dea1bf400286dd00c6012c72981551f11132e1da815109d62bac4168a770f2e32c46618cbb0ac214440aa870d000a1c3c36786f5099605a40198ca90a0e15040b385db198d2bae1da84eb14ea1e5c6588cc319760dec0aa8ca9000a141c38e86f5198e30ac14f816694eb00ac0b486f5000a2bac0aa8a7495d73e641c18f8a94ef00ac0b486f50dfa001436e8063009639540aa8f8a940b0394161435386a61bd23cec38b070e29da3cbcc610482314a32dc65b14091bfe6618f7f06fa3e4228cc69f0d320cac34040038f2e1e7400286ff0006) (ReplayFast.packedGroup 6 0x24721efc0fb058e024c0b783df21120d6c213846313b22224129885093b311944ef80a70fd90f7e046809102b205bc0e786e700b627641ef46cb81de03d416c82c7087e161c1b1808d0122024c353857f060a1b2c41d8fcb0eae075c26a850102921eac07d805b004a02bc087810d084e118c44689f90d72029c4ef826904a6241a365c36304660c1407780f505b20b1c21b843f0b0e023404981a50d4e15fc0f3851d02fa08ec0238017013605241da86cb06660bb408a81850bae22343acc75913f3029c42247598d72029c2df85850e821ef430f90e10c0e2ab20c2c9f9009e176c0fb84250eb206124fcc6b9014e21142ed81f7084a24941c18605159a2a940c085dc8d971a7c19481170922116420486ca924b176c0fb8425124a1d661c187590dbe019a492c5db03ee4474212472385b20b1c05386b90e462aa453189250176245a4a5c5f70d9525261d18f1683f3234c443831903f124a664080a71de23bd41c18aca8b7f25244a6892512ae12ac2df491782960c5c2c290930241189635c80a7125210ac48b8625121d24a618b8319125218944a5495d862e0c644ae49df82960c5c862858493bb1a9c351805b086a0d6c87349db8e0a29c418b892c87bf1a7c35184e50baa0f7c01249d98162299c2728272845b035c077822c91e71194446c0a7111a23ca4ebc46512020c7c51c4903862e0c1c481495f91f624741858a7291f70c5c183892e88cb257c47d444991f62a1c549891d153e040432184650891257e12983170632243247dc3170632256a28ec6a70d3e1a6428e476d8d4e1a7c34c876c91e7029c56f488d84a62952423c2531495211654b825314650a8629a8a3f0542291a134cab115b609a455d451d83da079c16c876c845b1474116482d8fce0c5c43e47d18fd2231c441848309951f2e35387c780fe05223e1c0b105da09ba1b1c59306c6161c0f245658aca083a3d5c3b7013505060a08217044a397c72a838318c10d8e1b1807502651db682e81a286c7164c069825700ea161c01c85f306c6034c12b824b0b0e295c52082cf00ea28d4371856086c720ec1b1451d8a3a149c0f54727842e088c38bc2251c891c4e09580948e1f139c1f546f39992086c66d46178906185c3e8465f843635722d0c225042e33aa215c4810f9d0a8e0cd8994826b057c16240d38b0e0a8c09a859303ca034c2218a2081a710ec50e807505ba1a7c0a786bf013611041da83c5142e12dc3bc876b0b4227e4069860908560f541eb8a1f08c2418c03f810b007602522d0c07501b203e42d08064876314742aa42a3826a0a8c2c38a2485470a8c21f8587054604d42c980391442079403a883b06c627e41d8843714390ec6421883f0b1e162c27487ab01350d8e06c82d901f243040f642a3826a164c1d882a3144a1c3c1e990bc85470ec415183d3217a0d8a2c2c14b062e0d1a1b1c3b10546161401c85570d0d0a8e1d881350b2600e40f2883b142e283c03a86b913e20b542f182a311f60d8c1ae865f05b227e4303861f0f861db437984990bf91bce7c08cab08720e0c15a8a1c8cbf01d44ec42a38bc61ae40a580bb062e0d1c3a087270f7a0a8c30f81610c0e07b416c89f88c33056c0ac81e28763161c1d845a180ea1a9c35180d905b20b0407c80e10192141e3e58148876304d401c8a251442285c28388fb144a285c34f869913e20b5428c83b1144d146623d87168a0f11f44f884cb85aa141a1d8ca1708f2197c1828a030cfa04242d0415382a623c418589e482a70c5c18388f2826b04d42218135087e00e42ca81350b2620ec30c87130a6a1f1c1b1835d07920f3c7b84135826a11042c981530f7508b60d181ea82a7164c2ca81e500ea00e40a99031107607b20a9c5930b2a07942658713026a08b41e586bb058e0b644af86070762211c24d86190a6a188c1b687b902761464394815310890ec62f086bb13b61f0c3be847f094d08b62c987bb0b26132c589814d07961c4c28d87790d7616540f2807500721a9c34f86990d460ec411682d513bd0ec62c9859503ca0b644af8607058e2c4c265814d0d76146c3bc87bd105904d62c984cb0f8e0ec437987bb0b2616540f2843b111a0f2c16e8075007228a458989d9026a257c30480d313ae10ac3b4877513b9275e1ea83d71f76275a09ac69f0d32036407c86310cfa04d433d4a298d76164c2ca81e500ea00e4353814d08fa3df405d87770dd640c43e781e301f61c2c51446f38b26132c37987ba94eb036c2224a298d4e1a7c34c905d0346035c0a480f901f602e409149df8f7a164c4af860710591bce2c987c70e261aec2f183cb13be1f0c37985930e26276c2ca81e500ea00e4353869f0d321a8c11649df8efa277623c84a68de7257c16a86f293b716540f282c705b2187c303895e8763164c3e384cb108e0f2c265847b0c32129c3bb8763076108b606c822d01f24174860855103d90ec62b983b093b340c40f6430f81fe0c3c81549d784a627624afc253139d23be2b29058905b20b4311488d84a6275a423c25313c1211612989d0907714742a8482d8a6a18623e4c02b1fe2111a3e3c25313a91eee12989cc8dcf163c37347ab878a18960a786bf059e12dc31287788f4b004c00f80948f430c1434046258f7a18942eb90e08f3b064402d479785920e4a3c6c845108e13a23c4c8391076)) (q (ReplayFast.packedGroup 6 0x1a3e347870d146128764bf82531375285e27d8dd89407343c68c83f71a2907060e08c4682db00ac0308fef02d927fe27b84f11bad27e627984f909fe3dfa4eec527033d1c1e0dc870693b3276420183f91e4d276678483fb1e0124360d5890c92bb2764639895d186527664ec90131a9127660e281ab1bd5275e63981c31865260e75e83fb08063a52005c00f001525760e281ad188d256e67181b91bb23ddc66c495598ea253e619821f18a923ce4798e93129e31a2479c8f3129e0de463548f391e631b24a7c381070e3a3a4a1ceb5043e38b2499c14d219d24be4d6830b11d524b64e1825313051ff63fe8259049e21b23fec81504a61ff2495c92b18da3acc1c48e92925724ac1c2838b18d124ae63983871d3124a64948c7318d60dec6344929a1de0e0c1c48e8e924b25f412989b4923b28dc222413f827e272248bc58b201a0ef2486c049121515961208564921700ac87f434382be0d0a05ac5d30169241e27b901a91e70df474f488d9ce239cc1be8c64908f3a6c753837d18e91f3e3e887ce908b35dc718821f1d8920f61cf83a91d2120ee714821f1add20b66b8821f1c551b2e41686cb1d320de4752482d9d263a7c1bd8eb28fa3356c719821d1af11f3e7138e8b043e35b23d5c14d2151099635e8265216d1e863d0831b061627fa3d0c8f5061224aa3b7c14b0b7d1d6653a80f88eaf1bec1c2837f1df50f9e05783e68023004400e80948553146c29a82a88e4714d42d247059a720fdc69346ed9fca33da365c37f070a3a3a334d0b3200917a60a785718d7e42d2187c487061d0b9e35b85710bd10ac613984e51f7904f6158813d05cd066e0cd862083df1cc40f746618ae619a215dc1ed0576079a312c7b90bb9161616a858486870d0c01240b5816a0faa30bcc9106fa3c2213cc0d904f116fe30382cf0541147635c883c88cb0dcc02d444982961122226c14f096d112618b82a080fb01d403e4429845a44321efc37b1a1d0d0e3538321815a0542039c11100e5083610683908557172413942a18d720aaa13cc0550ed909ae2408467129d09a63028607155d09860a68481219d038605380e0845b0c1c18b8319126506163828abd125a0c84538415582de1432099c6bb085504a616a8aa681c3211c56440a98c0a2ab203ec07d0b0e0d8c046809101261a64353869f0afe1a8c054853110761d5c26784d109aa14040b781331f7a05243d584450136277407d8435078a075c05780f914ce0fac05c8195022a1134109867b046a0c140aa80e10296048437587770252094c28d8a5482532b7c0948ae282ab0614129822d120e24340a7857302a908b635c814b02421bb437587bd0eee16dc28d8a3e830b06144aa895b128624bc0a785df0cc1061635c814b02421bb437587bd0eee16dc25b8ab081530d8c049807d0d4602a4371818481530b6406c858301f202a47d6418586c601f42c38093045a09841638269009e09ac21c818484d70d8c03e809106ca161c3d5826b0e96293c1298ace84d701f41e7844484d30d8c049807d045a09841638587011a1a9c34f86990d461ae413484390f5610d41ad83d504f221140a780a7096e0c143ba8149015e162c3b7826b00b6073c11a8213022a127434089d704a6112213cc269045a1a8c1b184390f5610d4214807d012608b41308ffb06b603d40d286a70d3e1a640a480af01f609ac023805b039e24942fe85c70bfe0fac22687a10e4509ae28e815914cd09a603e81330889098607c81eb1f6a1db20c2c0e1062e2232070c90b04a6256203ec6e3086e10fc2c38363011a024404986990d4e1a7c2bf818504d201f441d8757099e1354280816f072e1e547de867d046a02e4742817d0292084c0ca80fb05ea04546be804f04f21ae442289d704a610ac48e407d84d206142c38363011a024404986a303da09840b7908900fa0a84070826b0dce235412988708543013c21b81eb047610fc34f8699045a03e420e867d12ba24a41648ab504a6290a0fcc0fb0f9d01f621b81eb0476098421f86990d4e1a7c35186b905420364070826b01f2052437380b9083a03ec33e81f9029e1f4425b86050eee1bac03e82d5067e04843f2407d8d72053c25b87790f7a029c3118465105a01f444442a183d605f41308437087e1a64353869f0afe08b47d880f90172102c20e84170136052433e83b501f61b9c22c827908ca0cfc312884484d3061421b843f0b0e0d8c046809101261a9c2bf8305046607b40f1883b0eae056c0be83971f7a02e420b8e850292252c0ca80fb0666045413c804f04d20b241a1834115662adc30b892684d3029c13486b315c109e635c8269059e0b541a08a6314d2185c4874269814e211448b85be830b161c1b1808d01221a9c07786cb030a20ec0ee875703ae133c26a8235042605243d5810d04f1061636582c7087e161c1b180930d321a7c0c2804f04d2105434088f284d3013c163836301261a7c34c867d11e506161b1809b076a1b2c16c82c7086e10fc2c380930d321a7c2bf818508121054340845904d221144ec80a684d31ae42eb8465014e1d640be81e702c20f7c13482530542292a1efc22f208240e20c2c7ab01de1a9c0a4858b0d9603d416c82c7087e161c1b1808d01261a640d2869f0cfa1ae41ef823503ce1474109817d008e0bd40c2846513b3275c1298a9f063e) (ReplayFast.packedGroup 6 0x7cc84a470f847225fa380c4d909a21542374c28905360a7c68046d38da60a1c14c8ed68da734841408d0a8d5f3d6c2018f348d23182c348469388fa1b5a0f7c6051569049e24581270dd207bc11a4313861642da093c0ff0626049a330d029077a026c2c7843916a9189620f81388b3308b4893425f84be3b2a28bc4d909a2155a28ac2d3009d018e04190290d4e163c03144ad8d6a1d043a187bd0f4e12b4311450384b219a227cc15715da06c459844c38d66040423b81f089830a2c6bd439f8d5e1982188c04905cb13c41c4827c827b0c4409e42cb835206ac63241c18382378a133c9d9140502d605a80c28147028c13342ad9e6e3ccc1bf8f2e84f715242a684e883f7137426a855083bf02cc387823e82c305842f28edf050e34b20c6c4f709e213ec7d4418989e2285a0c1c4d7099e15420a8cfbd020e052206ec3772052135c1cd407b867603740a8860b058101e6281908a8007055c19c833b067a2e24261818316de13040b28b9f04f6077c57d81b1000608cc5e182e3147625ec15381dd1765000e5c4815704f6077c57d81b1009205945cf8be303062dbc2af84c1098608545738339067a2ce4003823509f2000c0158131031a05a4165833300f601e437a85170a2a196400287010afa07ec0c4859905ca0ab412f86931202052c369427b82ca2e7c5c4818309822f8c19c86a70d360cec19e8be10b56165c5248a4104be28d20efc39f1712060c2608339067a077c13d81e10c4a25ea13dcb39030605945cf8b890982055c19d833d17660a9c13d8a2a8c4b060c0b28b9f1712130419d833d12f2097c4bb41df873e05945cf8b89030613045b784c306720cf411981df17860b8c4bd439f9712055c0d381b316721ce45f041839712055c261822f1672069c0c18bc302ca2e7c140821517c613e40b386fd0dba0cf419c872d17b20e7c5ed809915f60124263c02b00bd130e5888be317120ce419d833d16de130410d89d1139e130c4e6891f04be2e7a261c4c317860cec19e89cf0672274458e84c7173e097c4e644c78d420ce434d833b067a2d345af8bdd17ce0cc419783fb0cf6126c4ea44c3867a0ce44e886a10d360c1418682e313c22e7c5af867c831b2dbc0ab84c1034e0632260c15704722dba168c6c50b5d0ace31890a482771adc29d82d102fe1e141b687b902760aca25ac03b0f1d0d4e1e584b483fb043c05b418d86a6130c260818d03f90d4e0b482cb0dea131c00281fc85970d4c0b4413d8596097c30386450c4a1ca4398813c8227044c57545c1806a170257fc1d90ab12bf6280855095eb045432b82fe95e314845aa4aeb821e0092034c06909d11efe08a90908ca3194432a84e88897021c1cd43e5885e101422587bf09be0f9229fc2970a7d1706041802484cf1704133450b802e06541374045808a142c7e144b58d7612d2571d0ab099a423a2a5c14f0a952b8619d860b0d5107ce04481f29533036c32e809a8f073ebc0d145e58bca0a7c1448d028eff3924725838318b1062e3bf818b0f05196e07b80f50cb51dfe6208c3b06f630f2178c2f115311796669828b1b01177e26b84cf0aad173e3bf85cf14f2178456145cf8bbe17922e5c5cf0b961aa22e2c5230341170e2e285c30d512b6e0eb906c95b3193c1814ad58d8a3fb2334c6bd029e0f343344a958b124422348c2db0fa9150e3058542895b1a442d24069803a0e6a033c3d109590006034800100cd2a4e5498a95038606dc6a44ad3937626c23cdc79b0aa1185e30b8f14959f08ec54e4ac59252201a122c245004a01441244abd8a6a264a3cec1a7037637e2037c06f0f391c8e35a87229577036407c4ab782b6137426a8159213529b653689e9060e2802536c315061229b255ac5350c45260e4c18f80942720bc4f38319142520be18a831d150120ae415882f0049295652a8e971d86100c67c4a939cf62a4c6b542b182be035406c82b095633a5c1c48c70937726f429a89ba955f3ae474c83f919f50d9674b8eb707f233e2021c04306c90aa635a83cd05512ab635c895d829e19a2288c6bd204e0d121afc1d706bd074e025859709da072c288838303a5237646e825311d524b64ae892c955306bc0e48e04954f3ef432e46fb8df61d5c78283791e2129660d781c91c39261e12989868207053c08149ff89fe27fa254c64d095128163088a048c1b14b452c40df81be1832552c32b1e952a7e73d8e7106f639ca54acdeb035235da521ca430dc30b5c54a45278a4e1b8254ac2cd154d2a4e0d68de295133c7c6fb81ad1b2929de1cf8efc94eb38740d48dca94e702642d64a4f93ee05fc4ea48cb918a232c1eb88be949b26d41e589b28d9f1b3c5274925924a09641278a4c94e30f244e14a6986f20e1479f49dd80a22772522c47509022b52229c08708a6045a482ca45061624124c1cfa707f2351a376c9830dda3af252aca5519fe0ff46794a5588020ffc74e4a53849e09645284a4f9ae63acc0d68de8933b0b3c4ce4a4b859a0b5c5594a478a4e06724aec24f04b2294a347c68f12b9290e4db82cf1335268e4bc82531345242e27983830096242a51fc973059e258a51cc3a31d5928de474831b12dd28c64b3831b11c528a64d082cf1389289e73d8e7107123192510c38906fa3e4a50fc53b0a722b624adcce30356256a386c15d02b208d2383c2390e0d))))) (q (q (q (ReplayFast.packedGroup 6 0x2314480886280c70aa421f8449086e2254456806309570d641e689791189018e2cc886300c620341678aad08d701f42c14449855210dc46142a986ae0d64450843f055222c4154843f08d6221c16a860506b21fb4224853512f2233a235c2a901fa132c2eb843f110e22c430286b905aa187c3e087a705c6233c3da872306db166444b42e386b225e2154c0fd095611ac15486b7089a1e0439d87790f7a053c30280fd05aa0b9c0f7836d0696175c298853b09961fbc3ed86c105c616aa265c35506b6032c24dc49b084d11ae35b844d0f021cec1ef846b0b0a2212235c46b09960aa63ba814f06ae25fc7fb888904a60aa2255c3df10fa22bc25582a30fcd12ae43e835506b6032c24d84270bae0b9e0a782d505cd0f7e24885ca854711ac265418f9c4a35ac10f8e7c81fb03f446c889305aa1ae421b88c70c0a0d541ab843f11a622dc0a7818f014e1134173836d062e1de414e82850a761fd43958737103a032c44f82d907be34420c7c9a3079a235a07ec4e509a617ec3a380fd086e10fc0c786b10bba0a8c466877b0f4e12aa2eec8cd0c3a1e0439d85a386320b544ca457386ae15061ac83bc895708dc1ab8ff70b0623542b9857f0b46094403e881885470d5c1ac88a10d620d541ad84af0f6e118c4dd87f0831f234446186cf0d5a12ac151818f0f720b542ee42a386ae1ed47fb88ce831f0d641ad8787221e190c44540fd8e8e150421b843f01fa063c2f086ad0632166443188690546438207ec4e500460b1c16a887105a60b2440c80fd11351d1e02787470eeb16644284747887e221c3a386ad086e220c255887d13920f1c30e877512fe1e1a4e4c35906b61914321887b0f7e22124bfc3570b021e967fb88888e8f0d5c1ad86050c0e1d1a2a0c5410b830c6418e88248a830d5c1ac854106c60f0a2a0c4e509a617ec21f80131f86008c1ac835b0a821efc4bf8275066617046be89c908c6419c3d287ec93930d541ad80f5084d170644387e50906419a2a0c4e509a617ec1aa835b0a82118c2e089bb8196109a2a0d06711a2221c46486cf05aa178433385410bb921b6125825710d926b603a892893470f141dd479d8a720f3412c879d0b4926061ab85991fee1ff24bfc49308591b3e1ab835b0c0a181c367493f8d8e0f4c2d747a582321e92466c35706b222861e283bc912f21a412988ce911723243df88a490bb1af412985a48f6b16042cc88688ccf190c35986668e8f21dc06188828e4313ec2dd80a30e421ed43a3420d82120bea029c20d00a520061ab85991fee217412988b28fd713fc0b4479d8b02063e2cc887081fb063c07e9069040209d23aec04115250ac600f8013154a0ac486146618aee211a1ddc35706b20eea2e0c5c10cc21fd2374c6e90da51c3e1ac835b11421efc45746cf912e030c46146878d6e12ba330c8d308d623322e5c35906b607d22e0c5c108ee120c46445c18fda11a43f545998b26160e1ab8359078514967d183f91a7d12fe794838919150ee61dc87f88777161c1dd442d8216222a1dcc315100108b64b982d512c1083618f859880a716641168a2e803b007454e823b1f72034400e909502b6014c1ab820c871f347c6d5829f1ec10ad615a829b0da50ad615a8cdd050a333215ac283053a362a106c33d00e23f4407b808513aa160a0a8c5cb07d504ee16a80a681bb0f442d640d18a5218445aa40638c0e04ea00ec52501a21a1c06883cf00c6249412c801d049e295c29d82d70c1a034429280f7087e08ac4bf8f0480c7183400e85c101a201c402983570ff60f3c0318a671f7a03cc3308439087e08ac1dc80dd0cba044c34d8165097e0f9405b40d18d9e149406885870b55034600e805d06d6249449683c7029e1afc1c7870f0eba12dc3bc876b01a20cec4d184370c0e0ad44c040d186d6017400e8925078e1c3c3ae814f0d7e083429a84b70ef21ddc375876b00e2014c1ab81510f3a3f440a4898101a210b23cec7fb022608fc088826b0f3a23720a8c7fb00e205440128fbd0bca23740a4826b021a1e762f589ac8ebb261c4e4470f8d7e053c12c824f14ae14ec10646cf8a4a0074306805d06d61aac34c869b0e1e1704492892d013202341e3838f0eba056436787fa8ebb02641df83570bca403426b843716a90e3e4968925078e053c25b87790eba0e441c78a5313751d36233848108f224fa387c52514e517960388aa68a4b00741ab85590a42177c2c38b550aae25e41e884d50b5e1a6c54c900c803b026400e40418f3a01044e7438f86ba0e3a00ec01d0d8a161c29285b0803b0074292c52108762d5200ec05306ae24940f2843b088611040768377125a133426b84dd0a4a00748448a67077e0e6c1e385a702ae000c600874d16ea0d740d9870e82c317940b047fb9026094c3fd49d1866a0b124bbc99304a625da2e0c9d103c9007600d801d0b8127560588024937f13fc4df49d186c609221a7c4cf069d170602983570b820efa276c9f913fe36dc2768db4937f00cc84f8360930326fc1298980939f1e746a581b31b2d1e760df879c92ff25fc1d48f1f139b06cc6fb497f9e5606cc6fd42e38b1201f20ffc22f20b10026171800903fd156e27f855a92f3161c1e883be92031b04842478f879e10e411d90a68f0b036457240e58c2203923a1ce6d050e33fa0b0c1611b71142628481768e53) (q (ReplayFast.packedGroup 6 0xb1c164906910a508360af815d064e08321cfc873109a0c64241866a865b21ac1cf832d0fbe21341d0886710b6056c1e6813b10de1a443cb88528743139c26a8443217d0cb6196870c873f057c0ae830520de215c183884c86db10f4433435b82be05643698dac84cf045413343598026026c0358a6686af004c03a85f486ab148c0ec905e868310bc11d40978436025a189cacd126e11dc56340d1847603443ea430389fe13c46bb41ad835a2c02171c471091211f456e42b18d8a16aa133c15f02ba195c181417988c2116c32684a480c7018c18c83171289018e545831f1229006600c8c9307063cda00cc37d06f63272009c0630886004c00c88868027103c2cc801304a60064428404189f60d8200cc063119a006400983130886095c2b083150f6a15dc288401986ae1504031844300c60064020844111790106458831300c61394269835506ae0d641ad83ef02f202ec3f6843b1186010407b89d90c62180425488c907ae3c3c1dc8f0082f322c4189806306aa0d5c1ad804101ee03cc1338d111a1e18c41bd8d16808322c400985950626018c1aa835700820b741b6888c808322c400985950626134c1aa84db1022155429c859906ba41fc78283bb194d007e1c18efa80330f140098313073e029c1298319062e0c1c00c801f0b321f841588858803f21d43fa868b1151006606985828027006403180130a9e1b1400f82dd00ea07ac8428fb080330064009831300c60d641ad88890876110c22082dd00ea233c45f83410a32232c46b87bf074212a447d40198026007c031801909b622cc2a7804103460b7403a81ea808322cc0318a950027007c1ef842d05c6006426d81a109a6004c2aa844d02f20102226c0f7003e0f7c21682e30032136c0d087fd0486134c2aa90170d1d10b61718063081e110c467440f86ae0d64450839e87bf0b8c40a43bb80c6134c1aa801306b618d431e80f502f2256a1cfc31306971afc4ae42f184620bc2067cc8506f63232011c37d07123c4200fc34b00c61a4400f859920fd007e031844120fa0b6c305801f09c2153c2a184cb019e03cc01181ed045e083a067c06305b6036488d402389ca008c2698013019e103c8008600869722cc1cf806305b60d5c1ad80c306960c4c031835506ae0d6c22080f3117e232c1338f0f1e0218c41dcc37b1e490d2e031907d09ca008c1ac835b06950e86189835706b22284053439f80c641f416d835706b6030c272802306b21104459834111960d2e3df827486830c4c1aa835706b63c3c780837d19110a8e30482a286270e8403184430772233c3da86bd088222f41ad843b11860d0426984db119a0d2c2d2831311920f5c25b83df1d710c4e3d6873b0f461e7c03184430772233c1a0835906b61efc45283130fda10b4254846311a60c341cf434b80c6110c1dc83a1119e0d041a5835506ae14c429c892900ea20421d0c3b900c60e84220835b08760d041a5835506ae0d6435f83bb125212dc4798531078a11343bd87a70b06024c2bf85a5117e232c3f787bf1c1a229a1ddc3b909a6136c1dd83df80ea15521ddc34106960d541ab80990d950ee61dd850300c60e84220834106960d541ab8093013224a431883b910160b4c44043b980c611041a0802306aa0d6c7d686ec87430ee41ef83a108f50ee61ef851509560f7c18d83150612141c16683b88a0f21ec19c88770fca036485844ab8ff20b4c412447b90220b4c44343df86820d2c1aa835709560e8428183df08f60c7428a88cf00ea141a28ac34106ae0d640a788a10ae111ee1a0834b11a6235c0a783cd0a290f7e1d084ab0682139426984e109b60f7c4198789109611ec2e090668a2b15c418a88928a0f15d442344ab874212ac1a0834b0a06210c46783c7029e15c418d83090fde0ac4453450380c6153c1a0834b06aa0d5c4d644b786820d2c1aa835706b631bc750837d1d2912ae2ca83a106820d2c27284d309c20d5426d8357096e1e2403a8599029e12ac2988928896f01d41a0834b06aa0d5c33043df8882018a1a0c98106820b1c03184d300260f7c03a84431f8607b42cc80630a62153c43684aa87bf01d42cc806308820b1c011801900260f7c42882c90a0621521efc06308820b1c01180190026094c25b82c907be2264281c33b20fa036455d8507019d0f7e03184410046004c2a781eb1f622aec04980ce8697200403184431162053c22088ab087623342b8834b115a0d6c1eb83df115e383418687e71f7622da265c6c50a9e18fa25bc3570f4912ae27280230032134c00f84e109b6004c4158789108620841e686bf0b0212dc84e885c83830b2c0e0427f84fe1c82235c3891ca5112630582c287bf22b41eb870e87430d641ab83cf07790d2e1aa835906b63a5475583a31d7507c60808475063607c2154c7091e8e3ce41d08f5880c715cc1e7806285470f5c32340fd84a60b3c802406380c60d5c1ad85830d462472031c0fd09a6018c26d88b506aa0d5c151881900ea24a47fb85508547018c21f88d10d7e233422687810e76053c07e8515069503f6269806309b603f421f88d1116a233435f844d0ef61e9c15188190aae1e7412788d5120221c2151c59908d5018e03182a9087e112421b80fd07be230425582d900ea2aec06587e90546220a255c8ad09a6136c406855709560b5c5568503049e) (ReplayFast.packedGroup 6 0x164686a827288ab11541eb458585f2084a2c1c111021a00920efc10b03bd0f761ee883d1d5e0e7474d457f87a23f622bdc107029115e619d870a8aeb3dec1158cc089d31ba42748cd08a4f0e641e1450984120444320876089b73d841c784030ab50ff629084da806f00dc284404188061d24816804087e7149c3b0860c82571ea4095814887e315d41f88d3d07fa34921f8c3f107e634b22bac7051a850ae62ba82b9141d15d62bb8a5a8ae726944c481cd859e013a0e3c2c7039a071c4eb4571811e022c2088093067a0524861823f032216322b7c05103b242ea2a1c4d909a2155229fc4fb0a85027e2dd82a7013e3f4c29f456189b217fa2abc597012d153e282903c8a870a2c2fc454193da27bc23489f48a3314d429c88ec8a2b110416f451185ae1f4a283c253120513d63048646883f03dc54f43fb87f20fec79c841f1ec1002623f854a800b16ec27a86630abe17b43d780050e36002223bc15f02b60b64834436d82be056c1b6410188ee0402281ccff19da0a24665405780ae052227cc6bb21710226044856b041d13c618485e889d336b41458d7e8927022c0478410873f124c1cf4101820241143b88ae889cb3edc30642f389ba148c290805b00490606179833282bb1ae40ae82cf0c0e0602271c07f0e25138635186990c7d136e207864b0aa1134e291815b0a0218bc31385c30ad2103a265c2d30725004e00985e483bf004c0ef427b802609ea261c0130ca1044e0098112848b004c122426d802609b211fc013047d130600990cc896f004c2fa434380260d0a039c01300e512ce00986e68957004c32e44a9802618e224cc01321f1041e0098106892b004c2bc448980261642241c0131d0911ee009900288e3004c5334461802641aa226c0131f8110f60098648885b004c7df441180263ef2012c0130049103e00984e887bf13046b443db8d3e16c2081c10311450f5e0a286a8879b135426e855684cf099c3fd42b5860a0ad2165c1a7059507be35a81ee806700cc3f543bb8e6613e20c4c4ff031107460e88ae28773224403442f181020bc21d7c91707810e86298875686a707143e442078b8e081a183c487148908f60e2890a82bb1ae42db4127838235246b581b5186500864a18d7280230e8411e8011012620fc183815d075e20e47a687450efa053c093835308f2119c418883707b600821d7c0110932049a081c069117222ec08188308043004409384e700423eec24a810b20ae1a0c20881388743019c093430784a601a20aec30702be0574093906f0e1a20a418a8878860f05640ae8309060e08d4411430d82b2056c3ae80f70d1d0bee26a84dd0aa9099e127806880231c34008425f849601a2093c127047b01a40ac815d04961f3a0bfc3070592097a093c15f02ba1c344248127061a0c7c17d81090fb9049e093870d04ce0b7427384d5104617ec0bf823c84cf049c0ad815900ea078a11ec06902b6057411e417f82fe01a40af815902b605747d982891aba08e46a6423d9d1a382411c8e4682ff01a40af815b02ba38d473182391be1049e0ac815d046a01a4093824f04ce139c0af815909aa138c0ad84dd02ba2124414830d0d6637945c38d6d1c4e05fc11e81a9104e0d14072873d106a443c30286910f19049e133881b0fee20140ac80930fb2052c093439f82162a82133c26710360e7c44e815f02ba0bec08487f300d205fc127815b1bca0c5c447426782be057417d810904ce0e8418c87e287430c7c133c15904ce057c0ae82fb021208d40348891106e130c3ee439f82be056c0ae82fd05f61a742b740698d1201a21b6d06910050d6e56c832e865b0cb40ac815b151205640ad8a74865b05640ad8531151206dc0e18d52861b0c344144327858a0b7a090c15909aa056c26e855501ff18f40f1406981fe207c034886b0aee095c196815f02b200440988cfd1af239ac143884c80d301a4196812101fe004409b910510ce0c9c1b6854a864f0cb407f8011026e4414433847f00ce21ca034c013065a048407f881f09ce056426a84e309ba05741e28011026e0ebc433814f12f2019c034887304ce15ec23f8e5d1ba6215c10b8326865b048407f881f02b205743e7832d068f085c38b432d82b20574187c65f1b55048607f881f062a213207fc70d024203fc43383d3024b1b1c7ec40ff868e024c3ef86bf024a21cc1878857109a03fc19689de824b024c32c88730fbe2134199812504ce21921a3c0930fbe04842318481220a219a193c64520a908361e5854a8243048404987de8243052c43586bd109a0c5c19683470e8a1df409080bb10be10fc43384b3109a048405d885f087e1204433412182420c3c1068856861f057c0ae832920dd08364268317029621ac35e832d068e1d1437790730902219c4268317029621ac35e832d068e1d14377830f087e217a090c20d10e6024c3ef814b063e213419387450e7a1bbc398812510ca099c42b8333145a048405c828b06b504960a583270e7e1e7c3a286ef0e821cac196831f02b6040423b8643073e4124092886f05161a4421d88530e6e2182090c31f029603fc090436d909a0cb60ad82d5059221bc3488852841b21ac19684e709aa17ec300820d06d90e7e23b8666841b21cc42683190bae053c1cf87df041a215c32283270e7e1e7c23f9042864f0c640af815b204a))) (q (q (ReplayFast.packedGroup 6 0x18ec3544001800208548198215000240c4267830f20b2141402280a101ba2982050c2190236028407f838501321cd210cc219044e397c726838507121cd404c8c60861f0854000903100721e4c267803d002209243b081910d9a009408682ff867a0766208814882d7092c48440ff81fe02840ec838902d50ab60018af907122f3a11ec2ad14d23d3c1bd8f3c84471bfc2468ca906f632c210bc77f042e11ac62d421786f60df462f41d99eba0e2479c41d381d2052200cc0190b8e3cba0b5c21b1c85046e721821b1eb903fe64f821b18ad028671d821b1e71022636085ab00720d8c23085ef09c101ee0be8157029210b43c14055807a05f40ab9015099a133c01c87930ec20254108802900aa430a039c039206101b60868148800301ec0368089042a02640008fd7049200e41b1908900e602841138d9d01fe1792050c07300f608540448001049200e484483631fae026403680ff155501ce03d821501120004124803921121a641da83630d3e3f5c04c806d13fa079c0f186330cfa20bc6d585cb1b41000603d83d1000100a60d0823f085a0522000c07b013202240b5808100da0cf410a800100e630e401485231f9636741be80a11b3d00a604c8c39002236a42f283831b3a367c01f802880e7000403d8099011205ac040806d067a004410a8227188601cc2918fcb1b6e0df46df80a186be10cc02c814908f6418a039c0991886375c5558383007e36fc014c09504760164136400180f60264044816b00da0cf40398fcb13fa06940c8847b0142046c61c8dab1b3a00a427b80010dbe0e8c1d587511b42369c1b0856b16ae0fe46d2411b80da089c03989fd03ae046a039c07b013202240b5808100da0cf4008821500e630e46d58da90396165c4da819108f6028401481d31b3e0ecc11d8da104da025401f85ca80e702240b5821513fa0764047807283b302040088571012901ee0448a9d02d60224120809b006a020410a807b0b5a2b5429181d9068e177c108407b813602240b58081006a09041228223042e0d5457f82db00f5085e04d805102d6022401a8217010201b419e8011042a0bfc1138da9070a0dfc6ce823d1b3d0bfe0288035067a375c1c2837f1b6e36fc11ecacf089a213c7db4223813601d44fe421780da368c1138dcc81ff03fc1d8412f825e05220b5c06d0bea0c3a050c06d19b6089c668407384ae0c6c49c406d811208541118217044a3914040816b01423f5c12487b300720d8c1d880ff0d3e004401a806d00e60d0c17f40a182d6089411182171c8a022411e85dd067a13fc1c58c9f0f160df41c38f411ea20f4402c834106be11ec7aa8ef71a3e02841fc82930e3d0e2e04c81d91ea200741bc8f40847b02240b582250446085c72285dd04820cf427f838b193e1e2c1c783fb1e82012c13e83ef047a00ec23d8055025508f627f8d1f09b615b411e43fb8a46090419e83d100b211ec26d84d315f90e3e04d838b8482020419e803500a2091423d80af1a3e3d542fc81bb01ee3bda11ec4d30a022b6c77b416b81122a7411182251eba085c722808101120cf410a824102d608f479c803f071602648448c9f012a133426783830d9a3d0421990c2871708f479c803f00223d441bf838b1e82327c02c852d16aa113442783be847b0e141c48f510132327a0b5c2250446085c72280891eba13cc0df8081067a004410a823d1e7200fc04a81192112435c88384cf07de1b340848faf08f6009468f838f013a05aa11ec3fb193e3d740df833d047a156e01d8600847b347c26d823d05260a1c77b8ed5056e1724138827305ea210211ec55b047a0fe47a083411ea9180623d84e31f5d0fee1208f5d09e606fc040833d002200d40288245013a11ec0578d1f1eaa17e479c8095023208fc3128139071e0fec0b545f987f2156c07b82931ded136e26d8d1e8b8f3cfc1c48c948b873be414f8d0c868f417c122810d0af102261a385c7042a17e410c82271ace02244bc43478b86171c1a382150c1608641138d67168e1802305c5c70b860d1c10a8b371b56086c6ae860191de416426b84cf0ad218ac2a845c38b8e08542e185f90432089c6b388ef20b2133c8448aab14c216ac360882e8bf3171c10a8dab0436357482c84cf0112368484485ca8b87171c2fc8219044e359c10a85c28bf3171c10a8dab0436170c6ae45f58432089c6b345e59b520e2461c45c7868e08541118217044a171c7228bd1011223bc82c84d7099e15a431589790aa117767e58f388b8f088c1128f5d0b8e026464f8215042e391482c84cf21123ce41c483d114c1171e10a8727011223bc1df45a585b22d721a3c2150b4a0d1c04485dd1b4236ac2e38fcb0b970e8c6ce45c7868e085482c84cf0bba16942e390891b39171e2ee85a50b8e30e46d481ed0b95177610a834701122c44477905909ae133c2b485dd12f2381a2eec347042a416426785a5044a171c64f81ed1eba1cbc1c490891e71172e1c4872e8b8f08541a385c3811223bc04c83be8b830a5c6d643478b4a0c3c2d283468b7703b40a445a5867e169411182271b3116966c682251ded0f7e2d283de8b6f1eec4f8459d85260a5c6bd41cd8b3a07344f145b189861162224c11f0cca2482161c4490586147c2a845a5853e1d0a2ccc82d1d4d069e6ca8e75034e37da2cac1af0376354a010c7250041) (ReplayFast.packedGroup 6 0x83c2bc42b1834a087c230911300e201ac36282b10a8a15bc2e28785213205245708569041d087e07b8a7305a206941e68b2d1fae01c40108ff7003a2bc4218852101e610bc10f82b30dda10dc2978a4f1bc50b462c3809905a1069e0d3859507b915ce045808f0049109647a831713cd0b4e16984248adb0c7c478456b86320c5c47f43458d720d122b3c0af07d51596086849886b727d42dc88f083570d6c19b41a982ae06ac0da81a915d9153e2bc8087093114be16b82cd13f5145e19c85168357055c57b81ab166906760be819d0a5b055c82e451f814e28321edc4d7201900d601a83db0049145e2c185ba89ff0c5418e8920885b119c24088e685ef0bdc058827686130c2418d891086030c04086859105f90b1619d842d004a052405882c48897044c22544e389c63afa278c9c108ea23a20e3c1c721d5138e63883831d451306307852e88c316244ee43dd9ae637a40d48e74870f0ce40a44381934a1182010c3d1004216b203cc07918850d1e01d87a8809b00ac026422991da0b3c470421f8982020c4bc407980f2318210ec21d1862088461c421d843e08a462b4079843a327a010c3431f96434c10a8175000201e40108d7880f301e41a3909921a6148c1e886e480f30e04010834700f2434c10a81750a2e00040b88ded09fe243402481ab136e09f41f785e322563b221c0c347042a434c0ba83b9068e0f72010c21521a605d41a38021075205c2010c34721a608540ba83d1004101e686983d1042a05d41a384e3000200841dc8381070e166403c8171800205c2271c347165a0f7610a90d302ea0bc400083d1006a0f340ec809501060f721a3d0d30bbe08541e8808120b21b342c48fd70a46026c01a834689c315a435444db8bd226ca269c34b1365130e00089b309e2269a23dcf39193e0e247ae44618ae6109616b804e87f73a2463383891d010f667448c67037237920b8c1711d350ee60008954862700042cc884702e20df44a742f180022d9c5cb821f1661091628f8612841f0214108820f021a162412242bd80062bcc1c48b9484db00045b3821d166109564a98312831f244c2408a7a82e3000441d40e78002063a01cd06315761182014c0850421002e00381488003095419e80e7042a0ee4005800102e2022c096808f005209247eb80388053148c7d7802882e3095419e80e7042a002c00081710ab200e412483fb0ec100e601c83b082e30cf484c8fd70b120bc4040852321b6068413685a90d522b8415e85df02e20522136c26d1fd90e3e25b84110af50d8e1ae800284ab039c12a83d113090956073898504aa0d0e362857e84ab039c3978985042a002c0ba83630bbe24fc82c8255078e1c9217fc4fb09fe241c6ed425f8a0219bc3cd416b81060f0a0aec5052181039e000821502ba05ac073803b02620cbc19c833082d7002c0ae81d7042a0b741b1824903ba0b1c869807501de05ac7e5800682d700040b5824b825a05220b5c2ff00160004182821502d6060c82c83430176092c21f838f01360f14053415d80ea0004005815d0a9e078c0be8157026200ec10a819381d20cc20aed0d304be01d40d2800b000212a488d814701b63f2c23d854f03c605f40c983d90002085419b832f0c9e002c04d8acf15760d8c2a8876109d6134428082eb0c261aa425e844507de057412bc42502c207dc24689ca82bb002c2988001060a013c0ae825714c91236212816106fa07da23dd11b028e01d455d906300160004230846b8f2a40f40f144618a461e0a22fc2c9124d11360a483ff8076138a1fdc2f1010215942d943d9867a42542c982f10b6504260c1905880170f64084800b14e626121edc41100d9076601a8107011607621ecc07502110ed605783ec871f095c2f943678cae297a198c7c701290aee0c4816082134344084426d8d820cda10dc69507b5015e02b8376828305243e38116821305041928001028200f410a8a3d042a0004084814106ce002c530803d04da3f0c267905904361334112426d8d360ce435086f0844b10cc0a44141801626140f381ed14c20b640058215028104260058a61044a00f40ac800b000208543528331066e3f0c3e681090116133426790590436015c1368376844b002c4c28001042a079c0be8157044a0aec19890b1066d089610a800b14c226140f3814196ba05041129059007e133c7e2424b84ae092c528416b84ae05aa1b0c67106c10bfe12b83d88017425406e800a80ab029c4d9400b842a08dc0348001010201cc0058499153a015408d857880e708dc034812d011e0bfa02ac0731f72085411b806900aa020404a803f044a27f21c5c3ff07e10dfe1f884031c3d0cae86c860f081d082626f821081ff2a2c0048a8480e7085407f820900e61d8210dc2170436088a113cd451a560e24615420981fe000410a837f044e0cbc01e8208844f0cac113903c86ff085411b8069000215c419b437b815e415a1b0c6770d510bbe1778d2918520df469742ef85de0e241bd8c2485df308c1c18d22841308dc034833d04120bbc0ec43558986044c22f43438b421bca1a0c21109be09da187c5670d5103fe03a80fe844b062c1128222844f133c36640ff81fe07b410a82dd06c503fe000876103da08dc034833d042a15c407f832e843305840fb83890bb5046e177832e81ff0bbc0c340a18c5a)) (q (ReplayFast.packedGroup 6 0x177e5588ebe8bbb32ac1448c7a8b87170c6ba45cb88ea2b72134c7790f7a0ea41348622831f172c0c7448f891e0b42287c50f01be09ba2edc1910049072e0cb82de837f072c0df8c3a8ba742540f98684890f121c23c8936838b35bc74c81c518d110ae14185991ad1083649682470d7e10aa0c7ca7d14f6063c10645d184a62412140c2810532341a2e5ca6b0616244a2d2c5ff01110c1e52683a685c71d341718306888f35b47448c671d06111c0258b648b0716940f3424f848e0c2c2c1892f049e29222c1c2590b050aee15d82568b8f0b4412145c3937e3a5a2dcc0a7150916ce0be81568b5f380c64d8f351c821c1c7ab45ab9aea3afc0e28c708a230ce402944f18c1a291c1e144c1a0de413408682aa885b10b4278437186e2130227ec6d50291130e0c484fd09e63e0224fcc9b1e6a0e247ab43078e9a0c1a195c69706550c7e4a0831f15ad11be3578d1a85c711b4243894c830b061413182e312ae11bc4a64453862e25021fbc34b13710cae34e86a306550d260598452815b02b413942558b9e17f40338255093e3d6a0bbc9831eee34ec1fb8d2880371f145108f6b07063e02007c00f00360d240bb42d78986259a166cc9707123d12114c2cd0451004e2888012859b0b5c1668926825304a402782cf14c510f620e912a85ab3a5c638837d1d450b2621e867c82530b2416a8ab2819f00f42828fc2804704a402782cf14b9007e00f8023019d11962d58b04843b0d2c4b74079843a01e2187c30f2019038e07184648b5b314c11c8c6080cf0c6403344e196221384366401f9e0a007c64145ab863a0c544cb44a191ca26e424086d686cf0d9c25042d385a6262c16a89b6873b0e747838a771dfd14be2978a3e8b5314e451245a3864209ca0bfc96312c205fc4b242b19462136a0dec1310022124a093c52100ad045e09382b1037a2b4200ac015022e3eba030c02d00c113a62e18d8c84eb0c8413a43b589420ed4213442388462afa18cc319062e24ea183c3071281040648d8a9102022a6a200c2b509d10fc61e38a70871729342694069800201a2124c00903ca034c1244031962a2e640188b8081830a64060428b86760c844f9425199e23a341458e6280d301a43fb8251107d022604483f108020e2a2c5c56312ed11564b38a110a6e283a1c3c34b1321090e1a58a7a81630144121402188aa0082056c0b1015a0e1c138429f8b1635ac677829f1cfd168602785a1131614dc53e45a18a762af22cec30f0735166614c82871cc516266b689bf1d01158e12c8588861f158c187459599f6164614e8ec68b171674665829519fd06ee0e481bb1b9516261278a3487d31bb41f482d08a07140c6bb458796aa163c1df43d187a23652281ccfb053e3b1a168c2d10a05160e129897a8aff2a742b54247848e096446e427785ea1d5413b4199840a06622bdd09520961a122aac4d7099e15522bbca53143915b61e1856b83e62bd4396454b9ce233bc1fc8e7684cf1a2413345198a32256429d88ea892b3aa424a424791ba093c4844051a226014412341998332103a14bc29705320a0468442979da60a1c68e428599f635dc1438e68813f0a5c04f4005850a00122a2c0011089054e2bb85e680e701cc0a94309862a15aa039c315061101060458072806300c402041f1800207c2296c0010fa1149e00087ce89131a2424443d3800241e212dc00104b506d60da83d28a3f162c293406f81ae01ba17bc5d105ed12fe0be852c87531ad48744121824207ea069c00101a50a6e14c829b1a310e761ce83a912910e7678d839d1e4111866798d6f050e39921faceff1a26100c79143cd879a0c6418f891a87170fd41c58f7881bb037473a43dd8956026a1e8c1bf1e3d0f364ab831715350d0e2e980771fb904a616481288013434c00440dd9cfa0ea47384013933a26f2004c58707a216bc34d83430012023406e8979079a177c8068013013506d60ab81b5035e2bca1e9c157170606c457b41f992a6152a0e9c0b903f2074a1d3c98b11c60e4c4d9437f9dea39bc0e58c8081ff0e0405380fe86f3012404bc513012d08b65548de5036e3a2210dc3a7084506ce6fa8e6f03663bd2109cf1f139a39d2107c999059e26ba0f0ca63009e1dbc48d419b829616fc1508605133d05461bc8e1681ff26844e38991138a04f44d5406380c603fa092c0850425022670f837f1eea0fc2033c913063e2a02010c0af02a10026869820f00420024033822d0d8a1a441e883dd1fda086a033c20f004200244b182c912c100268698067041e0084004896f07a6083c0108125001300841078975068625cc004853103362582004d0d30686078410780210fee25cc2d683c507a625bc00480891559109625f8f0287bf109428f432b86561aa2159c56b05650f76028809a843705f40ab86e52176086c82e41e180ce0f440f0400987a6083c010896112ea25bc18c800883c316b41ee81e121a10f761ee85ad0a620b1c107802112c225d44b9819b024b04944b7419b8bc2066c2d143dd858e083c01086c508860b744b0897506320084107896f12ea3f64004c3c500110d6e2b689f485a302e41ef42cb853a3a72159c35b13dd0ac60de8d6b186e06c46a5421f83160bbc14c801883830ffc0e941bd83820b2c0de81bb1891083e868807100d6069410f82b114e615bc2ef85c52132) (ReplayFast.packedGroup 6 0xca407586750cde17dc2f884bf096616fa075c231001210fc84a82330b0600fc00380ef02921f0c16e81a5058e0fbc15d8383031d003601f800d01e203ac03881db00ff001c198400d801a020403f803f035605940c3400d896a0032015c5dd00561762006c437001a1452084c1e7153a0422006c32f0672061c3e1811b022a026c006803d012900361978339066e10fc04a82dd058e003484a835b080e079c3b681a307b60f0a203c3c5060a0024298818304be0e6c1e1807d04cb0b44132435b931e160a18dc31b06b50afe15f82c10a561b921d4c9b30a6e2b2a1cbc65307690da625184550ece16a214ac4410ab101ee197807b0a2d006e00f818b052a006a192c339085213fa12cc96104b227c2165c2cb19e50bc67ae8d45053a3ea2155c11505d101a60348ac483d3051419082aa81ab24a42e3403f81aa022c04780cb007e10dc84484cd09aa0e5c5aa81d901321a9c1e040d581aa026421b8369099a13545aa81e9075d0a7e0ad80690eba0a7c3ff41e981da2d8425541ad8702172a06ac0d5064a07a206ac03f035a035c06a847109aa42220f4c03f035a00240f4843f0882156404d884f0826050c203845b078a42240e384cd08660f0c4a580d305d2138c15841e9807e3f2c0f641ad883603e20a9c127047607a201fc0f7007d01ee18687f6807f00fc065807b02be124c209908909a2430c0a98139028a09d20a9c12d0af209c203dc09b007e422426784cd064a3f2c0778441087e104c049808b011e032c163841900120f1486186cd212a01ec1cf84010d06149c2a0804f13e227bc4f386870a6a054c1d4407b88260fbc125812d0d361a845b083bb035a0bc403d867b03ce11a201fc0f5007d04ce4c889930266237a233c247090224b21f8c14106520ba21dfc92109022a6a18fc623031d0b9e36b8a9685370efc1734211a1f6412c108865508b100fe07b803f013503fe1f88a4c807f03fc0d2903b001211042ac83c501ee03bc21f843708260b1c20c851506761a3c0ad823b056e123c2d08467029200fc876829b0d060c7c2b18449832e044c2e9431f8b5633ec2248e8885370c1411890950ac609961a58a33152e099448d41fd86960a6a07fc419082610dc21f8441080e187c1e280ef007e3f2c8448325099a133c26884d5063e0cf4567909504022a742c985d3046209d40fe8683092a080c02980fe863f0f1407b82c700120c7c25683938b16091c1c9892c895b002404683c501ee0b1c16c81e70b0601f40be807b0786055c80685a321f604945ac830501c20e0e18283c5058e002432d8622863f0b1c18f838709a6140c2568379862e146218fc2c705b2079c2c1817d02ae168c16882430706138c3118305023e1a0c18f83788c47029c2c0461f81de119a30ec055095b029c1a2c9c513860d1429a84ac8b03013c2c08a968b97029c0cd45bf8c260f5a29dc5bf069628da0cdc19b1365119e427803f2112133404a90db0f963ac214dc53708ce0a6a29bc53b0a6e2b222dfc2b1014e066e4e288e9138614d40cd459f92c2236c1c9896e8977020425d45818a6a07822b2c33900a62e12110c1490642088227ec4fd078514e619c8053179906b60ab8b4317522c940d68c0c805301d4888905f00a21f5c26b802888eb1f1c01a411182221592132c58104c9119e29c8aca85cf246c23a8a9085430efc15082e70b950a1e6e98d41050e3ba2150c48108ce251a054c5bf01520a822ccce9d1c5239940028e9a8b1f37846f68def000a37722b7ce871d863b0473380051c5d14fe6318c1f0a7e31da234c96d12de11a44ba44ff97a62e7429f8b1a89e731546338c77000a318a245c48b1e6d06fe0df859e89173e0476d8e4b000a3dfa181c3031ade13cc74c431d863a27a2136c26d17090c76545831d0b710c6e18d84fe890b298c3468a8c88ff33c42cc8d6c827b27dc50c8a1b13d204f45004479924624f44a086c30ee511ce05389ee87a3029c50a43678d1e12820e1c367066506ee0e181bb07a1070e7598d73038639d221ec6a30ec10de61df891a863f2bd402942e9863e254c4ab847312990a4e23f848b12350a461488a85090a2a6a148c47908fe2a2a0c2d0df03090a361498291051a37520d8c1b106f100e62b78038851f0ba4147431f89020c7a13bc631087908860428276800b088400243718b1e0dc22adc009102500d619c8034883f2d6c2ad43798b2e0de212fc67504bd00e6577803880f7056c03d412b807604aa116c41f125106ce11681b28c17292c51445c1839a1702300c28f0c0635f22fac2b30bea13fa2fcc139020a042c1f645f586360aca2edc5d315ea15ea2e0c9e913de1a4c47841f1922a27a45438a830d7a07c2274c2d9157509ce200828f05b209ca14dc34b15bd0a4e6d382951eb50a3e14d8293051e1704668428f85220a3c66e429b89d20a6c6cd829d199d0c2e18585e88b971204233895085270a4c14682951a41080e10185da84df0c8413744f18e561cda18fc48b0b9506160c2831e877f119c2408918877b0efc1de858f06ed06e60dc8cde89df3ee434284f08707307c67d838319e9130e3818a6e897b12f43644189898606246dc84ef1b6917ce29a81768bdf3a6467d8ec70a7e39a22f0c333067217822f3cac10a6e2b0a2f2c00315e60df45c5406d867201b22f1d09516b917860a481810d51)))) (q (q (q (ReplayFast.packedGroup 6 0xf140d28009007e01ec07a82c7088210fc21b808d001a004404884110292027404b804f0d72066c03e816b0d06118c0e6802d08e204344af89db0986129c7d281ee805b003434184630cb21104027818d078a10fc21b807b011a0044048841107de011c00b805b017e0dac1d985a302ce16d40ed8391005a017c1d186db0da23e6a0edc34d0712076c29985ed0f5e0e8c2628c5c839b07341348e5f1c4212bc11c8a32839b0e2429a85ad1469066e02783c512520ecc1db816b0d06118c173853514723b1204bc149212a00441f78009012e11c4086832112be141c2c7819b039a0124279409787de011c02d83b3039a078414e8227012e0e8c69940978712165c60e8097183507860ed82f107463e6a0edc389198e0e8c65e41cd83820a7467d81c38712307a0e0cc7705ca3b1a0cdc227053a3b2204ec149078a00441f78009013a066c02781c108e20434190895f0a6a122a0e0c04f02920f140088009002e016c1ba836b076e05ac34182c9017e118c355825d02ce0e3429a8a9720f6299454784f10ef1066e0cd81b183820a746948ce9184606c467041c19c263e0465581b11c9d066e1138181853a3e0a0b5c4bd00a60c0408a8396817f1a0c8378491028102762cc82cb1d3209bc0278535022a2a5c13582e6805710fc03d8009078a069401f80f5088210dc046800d00220244208821507de08d40038149013a14c41af81830e022a7487885a3048a0b84086811505f215ac23882f3008e016c2a8836b076e13ac28086a904e61aac14d8167071a0e44015802d02d60e8c6c28dc9017e335a0b5cd8919b602fc6ed41678eb61d7c3b4877b095e121204ec235034a00440f384ed0476062c494821f05de1c7c04e82030442052e03e856c80df10fc03d803f01ea110421b800d00de08bc0e781dd07f6006423d83b301520e8c16640a99e6e324c6fe81b11c7501be04680110122104411a8007029202a456787b100de044a054c0110822001c0a482c70012052c0c18701015243c4280810d02a70bcc2a8414b8b060062094c3c71321029e184831a80f701ec0538aa302ba03a406680f503d605f40ab8330814f026c03d80f5088210fc21b800d00120f14094841d082e03a407a8441087e00440f681e303061c040be860102ae1a0c3e38483032241642938181039a0aca03dc00d002201ec01e90331f86141426684d1014e03e457784b721b610cc2d18083078607ac2ed876c827701cc00c40a7886e03bc01e8fc3099a436c198809506ee1a9c0b5407b888210fc21b807b014e026c094c0090ab20f140e383810b3e000429d40a78a2a01ee01f8007088210dc006807b20c6054c00481e303da00e438085a30bb501ee01f8007088210fc21b800d00120b1c03d80a70e02026c1e283df0b4600041218101862a11fa053c1a507de079c11d86e307be00041818243062a3a0463389cb1d0501ee1638007001201ec1af8701014e421c2fa809b015300241e285a30802188a053c00900f6001c04d80090e0214c41e285a302021634892852700e6029c51188f9029602a2080c64f0012042417e407b83ce08ec3a58929043e0f14000804f13d627c44f788f113c6182429a874e801b01ec079800c81e30a4c1df402b82ce3fbc263400d888210fc0e08233001a10dc1828009005615640e3819a805701ec20e841701d203342058441087e0704119800d086e031c01f83ef001206940f6861908d6148c2a8835908e205f411d84eb09a2011c0c881570c06184c0a480fb00560ca487d84bd07e2178403e8e7905aa008a015c215001200ac011818f0202363c13e8c3680570f14182802b02520984078813b08bd03c602782cf121d00ae10a84970c2e03c4144802b1d9a0df463c41c180f60cbc19c81c080f701ec006808d0122044403a823100a208cc0068305001210dc21f84410ab21d740cd41ad96aa161c26b84dd0895066e1c081ad03360f1c5264111807e002407c84b709ba18640908267061a10cc56240e78786049c2f181ea80f70cbc19c81c30b76070c03a8feb00e201ac197800d0012046c08884dd09aa11042a9838101ce01ea0e1c337065e193c00681db0386026a0edc159007a3f0c25b84d10975070e1e2800d088210dc1978339066e10fc182800903b607b412f800d00120c1421f843708820f140ed81ed08d600e419781c305d642520edc559038e06b20e1c00d20c610fc00483c5088210dc1978339060a00fc1f781a508d607b40a985230a621544275825703c2060400085e883030734239400d81ea0032080c9bf03020402030c061005a1c42080c9bf203604020c0c76500961772080c9bf005503ae1a483c2801b03dc28a809b01de10fc16e8437007e00341198007058e00240a480eb0202060419986c9022a1e6c26885010769040600481830a6200fc119800702921f0c1189095078a069421b8091011a0854182832904be0994078807d020219c41b0867709fa14a430984d10f35040600481fb084e02cc1a48025008e00ca078c009078a0c1418f403383ee0584016805f0db21c5437b803281d700fc119800701de05243e18231087e42541e282dd034a0854163830507de160c07583330386045417480f1069e40341e1807d045a170a078c43f034a0fbc15d842707aa07e408040eb8466079c0ad803f000e03bc0a482dd086e) (ReplayFast.packedGroup 6 0x160c1d7800d001e00442b8858301de0b1c01f80cb087e024c0458009078a430c10585270036274c5078a0d04a60d2a00dc929043e16da007c00d01de00fc065800704950036004800d067603643e3801b00d601c403a80990882156400f8159004a00d4190800f01ee0b0421e82be801f08bc0074029826a0b1200fc01b013201d4038806b001a036419d87c7086e03dc068801f02b6009419090a7057d007e03a82a505161d741b684988037002401484410ab200ac054844100520024078843f082e107400d82d3060e071c119806706fd006e015800d083a105c21f80c7017202a4014803f0012006c0ac8233045e0d643418579078a03ec84a820d0bbe0fec1558052803700ac00680d901e2107420b80a90122102c21f8437018e02e4014833b0f8e0a9401f8009038e0db424183590af20f1407d8133003e006c1d9805920d21f5434e85cd08b219e4216828c81e303d401540cd9d020184633402b81520034220802901b200fc55d8437087e026c00482c701220cec1e28149019a0e9c0158233045e445c84a892502ce07f467d85911d1100ae16383a700aa004411a81410d1e08ec15b802b0892249202ac2c7060a08c402a90950d1e24940b382b701e20a12066c0fb00120f141638091042a0634066822f222e42541c9815392520fec1d981530b423b1451c8e9882a70de42ca40cd802203ec00484ed019a08ec494821f0892162a066c0090d1e2a740a980cd048e0c5c2c540cd8d1e002406683791bd631cc1b78d76831b0b1c1829061046242540a9868f047604a449441538c3a04a64968261048d03c61c583a903fa419c2408939079624da066c129070d02fe34b869d055e4372054c00d0052036419d8009015202fc55d82db0ab102a600680d9067602a405fc0cd066102a6014800d2066036421f8abb05b60b1c21b833b007e002486d80a9056e08ec05886e300a30f7c000805109a502c681980091252000406981e502921d8408d821f04b102a6819800904921a3c1c590330d1e0924004892912560ddc54e83c509ae187482c852d0b3d0146121802b83fa0a12014c00d01b20cec3e3800905b2446c23b8483032a07ac3ca82c2801b00240158075052a00ac04c807500e201ac0068011007e02a4014808d0906104421b8441016208bc00380510956290c0f9839c816300ac0548441087e026403a803f001202c405f8a43124a39d473d8e7104360ea205fc02b00ea02c4035800d002200a40468483015201c42088441086e00d42388099007e014405f80f1028a059405b911900a6101434140f1813201d4038806b001205240d6824f0d9502fe11e801d035a2e140a44051800e05240d683810df500a6015807100d600340088051010200d4208802880a3003401580a900ea0144124809900e201ac008803f086e110428b80bf0d96290c3d08e6e817f02648508586815303dc015402980521eca04ec16b013a02a413e82e509ee3d72054cc4b193a315c64f85130aad02760548f3880f735bc634836f1bcd00ae03d8091011a0034008803f07de002421b843f088200ac25b8417083a120c023809d0ab20e0405f801f8012007c5138acf08ce109204ec07b011a00340088091005612dc2418047018e107420b8441087e10dc208803f07de002404e8023017f02fc033c68300cd02fe6408eef1df213ec030409d8022027405f822f03da078c34187010476080c3018601029603c416a40bf846a05bc3418053079a098c4a9815303d6177c11d833f003d0276008809d0e020bcc301855102de1e5434182350c0208ec101814b01e23a1a04ec1eb04760062015c5150056026a037c18f02cd00ae0d2802b058e110421f807b001a00fc1f78009078a01bc0b7822f039e077484a8167013a02fc0c6818f92be276c283834a831b0024070818198ce3794024816a813b002421f82c700560f1403d806f045e42540b381dd039e069401f80f5011a0034008809108220fbc04e80670d06063c0b285a302920c8426f84710daa011c0cd8181031a09f40d883a3197a0a7461341b1998e0a74615418183620604695419b859607040c6829d04fa307a0c7c067001241bc4af85070b32163c2f783110a7d0276004843f058e00ac1e2807b00de08bc84a816703ba069401f80f5001a00441f7809d02ca0c84238804701c205ae7408c6705ca3a2204ec0090139059e4c68242813b0384128406f887e01ec00483c5005600fc07a82c7088210dc046800d002202442088235000e0524037809d00ce050415a84150bee17c486e8489096615ac1e183fd0b0505060168242813b08d40d2821500220fbc2c4802d0802105404e823b02961ec42d38202813b15fc154406f85ea09ba016c98d0402063a015c5150136069401f807b01ea110421f8437011a0034008809108220fbc037802b02de08bc0e781dd005a105420480bf00a60274086c69b0a8d02762eb805313b60434004895f0d760f14163814903d202740a081130542129c0b38779009e1d4c261416782ce165c77382831a7d050600b805b06ea05041d985b082cf089c1418c7d1dd60c446f9410d878a24a42ef83b303ea0a8204ec097009e130c29a86050a39025e04b809d0b2e34a41418eda817f130482085fa813b089c1418edc812f33cc1418e64805b0034016869b0d4219f4288402da12a)) (q (ReplayFast.packedGroup 6 0x2472028c1e700b2064400b804703da13b416383c5011a069410a8115093a0b8c022807d078607cc1cd823509be0bb419483eb0112095c031404598e224a475f83531ae9003e00780751fd6003c07980ed00e204e403f403b808a2b4a01ac0752226056c03584ab006a06847dc84d90a5600ec21a403580ea444c0ad800d1fc200d4190854f09c9012e1678668808b287c2f3403d9a263bfc1fc8f1c807700342558566806b02d47f0400f813600ec819803b006a003486b800f0876002401e86310a860114032800d15de03e455d837b01ae171408b82490dda25a2022c00d00ca0004007803b001200f42aa8035001a435c1e2844308762bbc07c8abb20c6035c09385c5022e2a741589059062500f601d8035078a003c221843b001a00240e3803d12d2236c4b8896f12d6259c0a786bd0a3611f43bc87770ed61bac3b185eb12ca0ce40e9800d12d2236c4b7847d1576418c4b184f505460d741ea896d075a0e540bc403d806a071c01d800d21ae0f1400784430876000415882bd12522b3c01e843300ae0ffc07c403d89ae41640b883b90712151201dc00f00761534818800f0076152431b8629006a10ec0f1817d02ae011411d80bf0b2602747fe857a807700d430c800f087607b40f5803d02fa055c02584e90075012e01e8192807705f40ab80f920c60d5c040808301ce425413c4035801a435c1e2800f088610ec16380f501de0b7416d86350c7a40cc0038187007600d41ef8fb9016100ee000802b0d1e3ee411680c702c60b4418a87c31ad900ae1fb83e9070d003e0079033013600ac007800d001215640e390d7007600344b4800906d2259c02580d3049207943b0841f06ba2aec2978f048097259c004836912d20d7474c403b805600240078559038e000400690d70012003c2ac83c500560f3c3ac82b1007603a415e83308057026c0079033005500fe1818c731d4a35dc116804a806b0924347821c805703d4006800f01de0b1c16f802b079e00241b490d7000e05242ac83c5088a0f7c01f859f0c2202c434783f3076e0ecc2178107155e05dc34a84bd0ce606fc22c82e30a4900ae1e7800d00c2003c16f80ef01ea435c0038149058e014401a85c90055018607a800d001e03bc1e7800105be435c0038149001215641e282c700a20d0c15b86ed06cd014622290d7000e05240048559078a039402880730162046c1f9402b8cf2149a007c00f019e00aa022c03b032500ae007802b03c605f40ab800d068e00e43c787588057026c1e782d90012003c38080ad001a44ac1e2905101ea07740eb82c70a622a7408480f100560f7c01f835d00f605842db402b800214b4132400f8136003c0f5802b087208ec0f6817d02ae00f425c833101d200f404a808102fa055c19880d90286003455c8009126240c426684d10f06018428486830276029a015c00f03da00f40f5817d02ae003422280db0661003e007903109a224c4022803d05b202b487280ef001a002419881450d360ce435081ab0cfa00ac053403f87a223dc18b89e8801f026c1e7800e804f1c5414082a8801f03bc0f3817d02ae1f1c16c80f5058e06940068009088a04e403b823701361f5c1e283310b264254013803f0236176c1d98431085e041c25e807307be03ac0078463093a044408a8135080227942c087ab11e1003e2768009001e084438a85d705c605a437c871904b6040402789ef03e2278c47886070a6a186a080c2970b2e0a1a075c5c107f61184142842b038501ce00080730202031a039c00107f601cc08a849d05c6177a03bc2d903ce0034222817d02ae03bc2c190db03461db426c860f001a111421a814900ee03aa09cc00d21ad04d653688fd0be6257a099c683011204f2025c04b02d9041e08383d6822319cc33683d6820f0be427040a7814e173c15c8f6081e30bfc80d402582b6016401240d180b600a2065c9c320ee23aa063c91313ce29ec1e98a78817f05f40ab8abb20c61e0a05cca050d221112054c4cd0ac1027e22b859c80c32aec83180ad035501062f48936807f021419082f5068100d604282f5041209d2007c6830802029c148846f063900360068093001e01ac00680cb007e03b401a8011020e07642b9813902ca018201ac009001e01d4220855901da00d400680cb007e0fbc020824b02ae001c0b281e522322e0458a8b83172a027c5cc409d959e174a01ac0f7001f0034049800f006a40ca033c003057a00c201ac00f02b200342b88093011e032c04584b71f86133c0ff84d1126207740e782d9034a124c21b803f218609c400f839f006a10842b9813900c3101405b403587de011c00b83ed084e126c097802b14260272015c2bd055a0004126401f812604dc12583510d361a8433d400f801a022c04780cb0222026c006808f001e0044077803f0196001c0a4823f008e430c21f8009078a0e7c220801f0ab20b1c04983ef00560b5c34780590ba6079418181fd038a0184639402b801a023c007801101de00fc0658007029208fc0048441003e15640498515005601640cb81e5125100ae00f8515001a03bc01f80cb000e052408290c3025e003c00484410ab2024c1f7868f0492060423280bf13a21a0a00fc0ef007e00340658007088210dc007801f00121c04045808f029204bc08285f905e62bf4213401f801a003c0088571073e) (ReplayFast.packedGroup 6 0x266c4d9897d090e009c27c402181da01c4035805d001200542ac800b001a145c255849d05c600a43058229027e083c1ae80210ae900a6171849d06ba3c0a00cc00b001e003400480150ab200640e38159036a02440468411025612da00cc3cf078a005400c8a43074d0066006800f00161d64004871d088a036c00a855900520cf43eb9095153a164c118820504023ee427784fd00320d2402990dd123900a6006800b0eb21c74004801500460d8c1a340278f021cec07e40238ab200ec00985771cf5008629a89871c19005e47184db062e262a005c0f70136002c31a82db0c7618f4221843b01de03d407b82c7002a003c0068009078a435c0158021028a005c1c98acf0b2600a2010c149004e001a00bc3c50c6a18ec31e82c7028a005c01489290d3e164c18382430cfa067418c83d8802f05141e286350c7618b431e82c706d62b3c11d83b7002e008405086ed05ee008c25084790ade00b408f83d880570f1400482330462001c84a81490f8600ac49282190b1500ae01580d504761a3a016ccfb0372307a014c63b0c5a0f0c0508087013d009e3508a7f000619f428882ad0649008e228849c802f02141eb85690b09002e07b809b079e003422280150016003c0489117011a0024883801716b203d400383c50ab203bc07b82df0c22008c01380c301a200cc05782410929009e1e280150016003c0489117002e008c006844505be184405485fd001202348838b59002203bc07a80070292175c2ac80f7058e0dcc1db83b308e2044c014819f212e044419082e300ae009c0164023802a0b7c152800d088a00242ac800f0016441c27680f501ee0b1c10a8023005e35dc6398cfb1d320dbc14c80c11bd600fc37a82b7085e1c6c73480a31d71005e0059107002a003c0489117001200342fe86750cde0f3c16f823101ea001c1e2855901ee0b1c22280550c22425435483b7006608b2005c0f70136003c00582330082003486b80ef002e1f5c004801501ea052425c800302ca1a0c192856500930d742bb4041801e002c119800d01de005c3eb8009002a052434d86a10cfa159425284670a71002e00690d701de005c07a800a806724942bb8247074a162a00bc0f701360f3c00780f7002e08bc04d8009212a00341e28233157203ec00a855901ea0b1c019804900820d0c0a983a702ce1bb449a84cb08a5012607d8015001a00242bb8467048e24b40a684b10eee1bac09180bb0b1501062ac802f000b38c47638e691d323b1467d8403000900ce09480238ab2008c744402f8b4207f41bc84d2804700ec0fe84d3019619a41a24017828a005c1908015001e008c0af80f708e20034017844501c60dcc84a82b70402143a017c15f01ee11c40778439159e157402d4023828a005c190815f01ee0054007800d013611c41e7844501c60adc206811c802f002400a855901ea03dc163800f001a04e4286809101360f141e7844500461a2454e90950b2608c416f81970332125408983e3093a022400b4023888a026c1e280090ab20b1c16f80e50c1a0354492848d0b150056007800900ea008c22180150a9218dc314863108760244090808d005e0d5c00683471f6a16f4205833d06761a844c785d5034609ec235851f0cfa132417185388047003c03a809100120054090808d005e0d5c00690d70e0244ac1a3833b0d360ce43508157000605f43ca846b0aa219f4290805317622f1457c837d004500be03a809b079e003400780750136435c00a81dd00120b74380912b05b202b4048808d0242104407a80070292060c0eb82c7078a069410a8445153a038c238844b022601b4057849d05c604940448235060a16e40b081f7050e00cc02483a31c350056007807501220234006801505ba18640f583570b660d1a00ac07501360f3c00780750122023400a815908220034222802f08e2010407c81eb0b660292020c00f002a0564048808d08220034222802f08e2435c07a8041093a169c08783e102ca02da020c00d088a003c03a8015039e0dc4048808d02b21044017847100da08cc0b790d70082037c2ff840f09661a0c1e180530732006412a4041801a1114007800900ea026c00a81cf06e203d41638091011a0564208802f08e201b41179095046605bc86b83c5085e0ecc1aa82e3008216bc03789db12be014c35d84af0ba2043434187790642175c3de8051009e0d7404b402f80ea00347da80e3039e03e200ac07501360f3c0078075013607b4077800d21ae03d4003814903ce056c16c8009058e0f1404881a5002a11c4089806d064202cc24e82e3005e175c05481a3212a1ca41188057004e050202bc49f13b6257c35d84af0ef21ef40288027009d014629a86208083177c1b28422805f022400b8305046216e42f182ba802f10043418062802b003c0048075013607b4077800d21ae03d4003814901f60b6416381e7078a069410a8047002e064402c805103d217f432c8057002a010403e83c30e5a113c11a830501c213b417782230316085c503855f005e1bf437c86dd0f32017c2be859719820eac6534041858e0024494806f088e010405e8261008a121c55f4057842a0454194849d05c608d40a5804480a3003c03a81e700b2064400b809b001a11140f680ef21ae03d4003814902b60b1c1e2815500a2142c00a80d500fa0f0c1a483990656))) (q (q (ReplayFast.packedGroup 5 0x4bc86180f5001a435c0498021002a008c16d862d0c760c3c27740238016024c00690d7004200540c48047001a002416f819703ca29544948a6d0199005602380110016003400481a50ae2142c200801514aa29b40b54021839e40ca00ec10b088a038c11f81df09aa139c2d28102803306f409540178016186425480c5002e035c2b94017889a024c0054015800216da009c25710fd003e380912a8017003c0068009002a002c00c8017028a1a6c35386a1028e00ec04d806b01e602340b2800702b208cc1178359016e004c21d8443077a0f041f2801d17261a040c28b848027000c19e855900262e0c5de801d07422492009c33b00260d7452140178032008421d8017159e429a00bc021088610ec00c800b002a002401f806b00e203b42dd81ad002e03fc1d783c107ba277426a815907621d7200bc03f01e600640058017005e00e40114017807e16ec07d8021001a08ac076806b0886006400a8009002e009c749802906ba202423a402780d600241338467048e24b423a824f1265008e39c81a68043006400780210d12026c1ac80ed0b4e1ca47db4021801200542ac80190016003c006809121ae0084013803f00d603b42dd8023087206b401582bf02be00f2015c559222200ac49286e101b9008e01f80f301da01ac00780150016006400485590042003486b8091088a00d405c875d02b208cc1ac8517095606cc057849d05c6008c1278364804f0244046832d0822026c24c802d06420afc8884021801a435c0078091001200542ac8019001600fc03580ed01e605240108439035a010c011802700821bec49288070a9612ac1f34043854a0afc1b6803d86420d62013c03f0032008421c800b01e6003486b8009002a008c1c0803c8043005400480ff0012003400a800b007e03b400c8445006a02e401390d70046008440b836d0ab6203c133804a8083290c1e4813e807f006404d403d807a081c1fa403b801a010c11580f880672f4c2018b1a8027156419d803b00262ef2017c1bb03a200b61098a591d6606dc6f4402b8d961bec0e481af02a2383a014c01706ba15dc4dc88e5061626a200cc0990032110c21d83c500160054007800d0012023404890d7005200ac30a83c5067a05140da800302ca005c01685430c62416c017849d02f20ecc02485e4805f055c350814508ba0b8c5dd8ba9180a3044153827e805b0cf41b18577057900ae00c8443002a002c1e2800f011a024400690d7068e00a200bc925002d00a600480f9096e13740ad81590022048413384330eba0c1449484da8033026400c80d90676002c006812b1575006604c8018804f26dc47189b51362) (ReplayFast.packedGroup 4 0x412680330279004e007800b001a023c0498013001e051c00f800a802705ec8638006801f002c0068019001e002c045808f002600441c74013801604b42dd800b026e04b4007800d002a4144045808f001203e425b8fd101ae05640af84e705f62adc4c7837b034a18c404480f10025003e00a80090016024c07b863d01ea03bc0908559030613a42b881dd20b2005c293801500160024049800d001e1c048288149218604bc082810b07d604ca00bc59b00150056005801503b2004409685ba802b026c005800d0032005c005808b011e005425b906309ba089200ac017002a002c045808f001a03bc31a81872186092c09785fd020a0cd400e90dd004a0c9a00bc00b001a006400a800b012624c400d800d21ae002c049808b011e002400b81c700d212da00dc0150016024c498800d21ae03bc31a81872186092c0978105021600442b9804700b6006c2b881ca80370024892801b0a4e24a40228a0908da282a00dc001003605ca00ac021001603bc0c38015049604bc005808b01de430c0498105011e009407a800d21ae0074819868f049229545368180803b002c082808f0116009407790c301ea003486b809305ba0f3c00e40218016005c049808b011e0034819801900120a7c25b401581de002c0c38105049600442b9805b0216)) (q (ReplayFast.packedGroup 3 0x3c0ab817d067607548918381012609245c1400380020024001800704ee18c438040038006004403a81a500160004062800f0d420ce434d833b001a001c0498b11225215cc0ae867f008e414407880ab000a0a3c0268af900f20932003c075001e055c0be81eb000b03d40004003801604c4000c00f02ae05f40058119001a004c0498b11000209245c28015013208ac5c78003000e05943c88037000a0e140184015801e055c0be800b012600041248119001a435c003816502ea0c8c03340018016003c0098093028e0464006807522360b7400090d7000d000635083390d360cec0ee8ab91262000c0b2867d00ce) (ReplayFast.packedGroup 2 0x80f30002000c003901d001e0ce419d800b123e03140ab817d001a00140d48093162214f4124826d02fd001e00080f30006002c00080c9000e3fe4062800f02ae05f4350869b001a024c894853d049219fc1dd84651709001e001800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27694 : (runProg 6 (evenMask 217) (s27694,get4 s27694 0) p27694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h103 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s27694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4200 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1051,Z5356,Z1051,Z1051⟩,⟨Z2155,Z6642,Z2155,Z2155⟩,⟨(R Z3016 u90 90),Z7346,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4396 u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1293,(R (R Z5550 u90 90) u100 100),Z1293,Z1293⟩,⟨(R u38 Z2363 38),Z6818,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3227 u118 118),(R Z7512 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5088 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,Z5998,Z1497,Z1497⟩,⟨(R u113 Z2569 113),Z7096,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,Z7646,Z3498,Z3498⟩⟩,⟨⟨Z925,Z5216,Z925,Z925⟩,⟨Z1825,(R Z6350 u88 88),Z1825,Z1825⟩,⟨(R u63 Z2815 63),Z7217,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7767,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4256,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1085,Z5412,Z1085,Z1085⟩,⟨Z2180,Z6735,Z2180,Z2180⟩,⟨(R Z3095 u44 44),(R Z7395 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4476 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1310,(R Z5586 u90 90),Z1310,Z1310⟩,⟨(R Z2398 u102 102),Z6839,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),(R Z7533 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z5114 u90 90),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1519,Z6138,Z1519,Z1519⟩,⟨(R u113 Z2623 113),Z7127,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3561,(R Z7671 u118 118),Z3561,Z3561⟩⟩,⟨⟨Z967,Z5243,Z967,Z967⟩,⟨(R u38 Z1929 38),Z6414,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2882,Z7240,Z2882,Z2882⟩,⟨Z3826,(R Z7832 u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1168,Z5440,Z1168,Z1168⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6761,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3124,Z7440,Z3124,Z3124⟩⟩,⟨⟨Z484,Z4676,Z484,Z484⟩,⟨Z1390,(R Z5771 u100 100),Z1390,Z1390⟩,⟨(R u49 Z2509 49),Z6878,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5174,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1623 32),Z6210,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2671,(R Z7168 u118 118),Z2671,Z2671⟩,⟨Z3616,(R Z7703 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z984,Z5303,Z984,Z984⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u111 111),Z6490,(R (R u103 (R Z2028 u71 71) 103) u111 111),(R (R u103 (R Z2028 u71 71) 103) u111 111)⟩,⟨(R u49 Z2932 49),Z7264,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4346,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1247,(R Z5516 u90 90),Z1247,Z1247⟩,⟨(R Z2347 u111 111),(R Z6791 u118 118),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3194,(R Z7488 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z5060,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z5871,Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z7058,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z7604,Z3412,Z3412⟩⟩,⟨⟨Z864,(R Z5194 u90 90),Z864,Z864⟩,⟨Z1736,Z6282,Z1736,Z1736⟩,⟨(R u49 Z2719 49),Z7193,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,(R Z7732 u118 118),Z3661,Z3661⟩⟩,⟨⟨Z1016,Z5326,Z1016,Z1016⟩,⟨Z2122,Z6558,Z2122,Z2122⟩,⟨Z2978,(R Z7307 u88 88),Z2978,Z2978⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4226,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1063,(R Z5375 u100 100),Z1063,Z1063⟩,⟨(R u108 Z2165 108),(R Z6666 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3037 63),Z7352,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4412 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R Z5570 u90 90),Z1297,Z1297⟩,⟨Z2367,Z6823,Z2367,Z2367⟩,⟨(R u63 Z3233 63),(R Z7519 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5099,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1502 32),Z6018,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2576 113),Z7104,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3506,Z7651,Z3506,Z3506⟩⟩,⟨⟨Z938,(R Z5222 u90 90),Z938,Z938⟩,⟨Z1834,(R Z6362 u88 88),Z1834,Z1834⟩,⟨(R u127 Z2841 127),(R Z7225 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3773,Z7773,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4266,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1094,Z5417,Z1094,Z1094⟩,⟨Z2189,Z6745,Z2189,Z2189⟩,⟨(R u108 Z3105 108),(R Z7401 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4512,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z5634,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6846 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7539 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z697 u6 6),Z5126,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1535,(R Z6162 u118 118),Z1535,Z1535⟩,⟨(R u113 Z2634 113),Z7134,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,Z7682,Z3572,Z3572⟩⟩,⟨⟨Z972,Z5251,Z972,Z972⟩,⟨(R u38 Z1936 38),Z6434,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2902,Z7245,Z2902,Z2902⟩,⟨Z3830,(R Z7852 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4310,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1180 u71 71) u88 88),Z5451,(R (R Z1180 u71 71) u88 88),(R (R Z1180 u71 71) u88 88)⟩,⟨Z2318,Z6767,Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z7444,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4696,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u32 Z1395 32),(R Z5783 u100 100),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u49 Z2515 49),Z7038,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3316 u96 96),(R (R Z7566 u88 88) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u111 111),Z5179,(R (R (R u79 (R Z757 u71 71) 79) u80 80) u111 111),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u111 111)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6230,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2682,(R Z7174 u88 88),Z2682,Z2682⟩,⟨Z3620,Z7711,Z3620,Z3620⟩⟩,⟨⟨Z988,Z5310,Z988,Z988⟩,⟨(R u38 Z2042 38),Z6506,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2947 113),Z7271,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4356,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1260,(R Z5520 u90 90),Z1260,Z1260⟩,⟨Z2351,(R Z6796 u88 88),Z2351,Z2351⟩,⟨Z3201,(R Z7498 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5069,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1471 u31 31),Z5951,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2540 113),Z7072,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R Z7628 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z887,Z5201,Z887,Z887⟩,⟨(R Z1762 u100 100),Z6298,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2744 113),(R Z7202 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R Z7739 u118 118),Z3716,Z3716⟩⟩,⟨⟨Z1020,(R Z5333 u90 90),Z1020,Z1020⟩,⟨Z2133,Z6570,Z2133,Z2133⟩,⟨Z2987,(R Z7313 u88 88),Z2987,Z2987⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4240,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1074,(R Z5380 u100 100),Z1074,Z1074⟩,⟨Z2172,Z6698,Z2172,Z2172⟩,⟨(R u127 Z3063 127),(R Z7360 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u72 (R u70 Z285 70) 72),(R Z4419 u90 90),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨Z1301,(R Z5577 u90 90),Z1301,Z1301⟩,⟨Z2380,Z6828,Z2380,Z2380⟩,⟨(R u63 Z3241 63),(R Z7523 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5103 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,Z6106,Z1507,Z1507⟩,⟨(R u49 Z2597 49),Z7109,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,Z7657,Z3525,Z3525⟩⟩,⟨⟨Z949,(R Z5231 u90 90),Z949,Z949⟩,⟨(R Z1843 u44 44),(R Z6378 u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u127 Z2850 127),Z7229,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3794,(R Z7794 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4286,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1110 70),(R Z5424 u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u108 Z2223 108),Z6749,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3111 108),(R Z7408 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4576 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1364 u31 31),Z5647,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2476 u44 44),(R Z6854 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3267 63),(R Z7548 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u70 Z714 70),Z5136,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6178 u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2647,Z7144,Z2647,Z2647⟩,⟨Z3589,Z7689,Z3589,Z3589⟩⟩,⟨⟨Z976,(R Z5270 u100 100),Z976,Z976⟩,⟨(R u38 (R Z1950 u6 6) 38),Z6450,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨(R Z2910 u88 88),Z7249,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4316 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1189,Z5491,Z1189,Z1189⟩,⟨Z2331,Z6776,Z2331,Z2331⟩,⟨(R u127 Z3162 127),Z7453,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,Z4716,Z512,Z512⟩,⟨Z1403,(R Z5787 u100 100),Z1403,Z1403⟩,⟨(R u113 Z2527 113),Z7042,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7577,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5185,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6246,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u100 100),Z7180,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3641,(R Z7716 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z999,Z5315,Z999,Z999⟩,⟨(R u103 (R u72 Z2066 72) 103),(R Z6526 u118 118),(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨(R u113 Z2956 113),Z7287,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4364,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R Z1283 u90 90),(R Z5528 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2355,(R Z6802 u88 88),Z2355,Z2355⟩,⟨Z3213,(R Z7502 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z605 76),(R Z5074 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1482,Z5970,Z1482,Z1482⟩,⟨(R u49 Z2544 49),(R Z7084 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,Z7634,Z3465,Z3465⟩⟩,⟨⟨Z906,Z5205,Z906,Z906⟩,⟨(R u103 Z1808 103),Z6314,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u38 Z2761 38),(R Z7206 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3735,Z7751,Z3735,Z3735⟩⟩,⟨⟨Z1025,(R Z5337 u90 90),Z1025,Z1025⟩,⟨Z2141,Z6590,Z2141,Z2141⟩,⟨Z2997,Z7321,Z2997,Z2997⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1078,Z5401,Z1078,Z1078⟩,⟨(R u108 Z2176 108),Z6731,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3086,(R Z7368 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z4460,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1305,(R Z5582 u90 90),Z1305,Z1305⟩,⟨Z2390,Z6832,Z2390,Z2390⟩,⟨(R u127 Z3250 127),(R Z7528 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R Z5110 u90 90),Z671,Z671⟩,⟨(R u32 Z1513 32),Z6122,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2610 49),Z7117,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,Z7664,Z3547,Z3547⟩⟩,⟨⟨Z961,Z5235,Z961,Z961⟩,⟨(R u103 Z1911 103),(R Z6398 u88 88),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2874,(R Z7236 u118 118),Z2874,Z2874⟩,⟨Z3813,(R Z7815 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4298,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1130,(R Z5430 u90 90),Z1130,Z1130⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6753,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3115,Z7423,Z3115,Z3115⟩⟩,⟨⟨Z459,Z4654,Z459,Z459⟩,⟨Z1370,(R Z5669 u100 100),Z1370,Z1370⟩,⟨(R u108 Z2491 108),Z6860,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7554 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z720 u80 80),(R Z5154 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6194,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2666,Z7159,Z2666,Z2666⟩,⟨Z3602,(R Z7695 u118 118),Z3602,Z3602⟩⟩,⟨⟨Z980,Z5294,Z980,Z980⟩,⟨(R u103 Z2015 103),Z6470,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2920 49),Z7256,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4324,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1200 32),Z5507,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2342 u111 111),Z6783,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3177,(R Z7472 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4732,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1428 76),Z5850,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2531 113),Z7050,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,Z7588,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5190,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2698 u100 100),Z7187,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3651,(R Z7728 u118 118),Z3651,Z3651⟩⟩,⟨⟨Z1006,Z5322,Z1006,Z1006⟩,⟨Z2108,Z6538,Z2108,Z2108⟩,⟨Z2968,Z7291,Z2968,Z2968⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4374 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1289,(R (R Z5544 u90 90) u100 100),Z1289,Z1289⟩,⟨(R u38 Z2359 38),Z6806,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3222,(R Z7508 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5084,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1493,Z5986,Z1493,Z1493⟩,⟨(R u49 Z2548 49),(R Z7091 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,Z7642,Z3491,Z3491⟩⟩,⟨⟨(R Z914 u90 90),Z5209,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1819,Z6334,Z1819,Z1819⟩,⟨(R u38 Z2770 38),(R (R Z7213 u88 88) u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3760,Z7758,Z3760,Z3760⟩⟩,⟨⟨Z1038,Z5349,Z1038,Z1038⟩,⟨Z2145,Z6618,Z2145,Z2145⟩,⟨Z3012,Z7340,Z3012,Z3012⟩,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4202,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1052,Z5360,Z1052,Z1052⟩,⟨Z2156,Z6650,Z2156,Z2156⟩,⟨(R Z3017 u90 90),Z7349,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4400 u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1294,(R Z5567 u90 90),Z1294,Z1294⟩,⟨Z2364,Z6819,Z2364,Z2364⟩,⟨(R Z3228 u118 118),(R Z7513 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z5090,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5999,Z1499,Z1499⟩,⟨(R u113 Z2570 113),Z7097,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,Z7648,Z3500,Z3500⟩⟩,⟨⟨Z926,Z5218,Z926,Z926⟩,⟨Z1828,(R Z6354 u88 88),Z1828,Z1828⟩,⟨(R u127 Z2834 127),Z7218,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,(R Z7768 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4258 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z5413,Z1087,Z1087⟩,⟨Z2181,Z6738,Z2181,Z2181⟩,⟨(R Z3096 u44 44),(R Z7397 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4486,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1314,Z5591,Z1314,Z1314⟩,⟨(R Z2399 u102 102),Z6840,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),(R Z7535 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z693 u6 6),Z5120,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1520,Z6146,Z1520,Z1520⟩,⟨(R u113 Z2624 113),Z7128,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3563,Z7672,Z3563,Z3563⟩⟩,⟨⟨Z969,Z5244,Z969,Z969⟩,⟨(R u38 Z1930 38),Z6418,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2883,Z7241,Z2883,Z2883⟩,⟨Z3827,Z7837,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4304,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1176 u71 71) u88 88),Z5441,(R (R Z1176 u71 71) u88 88),(R (R Z1176 u71 71) u88 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6762 u118 118),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3127 63),Z7441,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4680,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1392,(R Z5772 u100 100),Z1392,Z1392⟩,⟨(R u49 Z2510 49),(R Z6881 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R Z7563 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5175,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1624 32),Z6218,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2673,Z7169,Z2673,Z2673⟩,⟨Z3617,Z7708,Z3617,Z3617⟩⟩,⟨⟨Z985,Z5307,Z985,Z985⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u111 111),Z6494,(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R u103 (R Z2029 u71 71) 103) u111 111)⟩,⟨(R u113 Z2940 113),Z7268,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4348,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1248,(R Z5517 u90 90),Z1248,Z1248⟩,⟨Z2348,(R Z6793 u88 88),Z2348,Z2348⟩,⟨Z3195,(R Z7490 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R Z5063 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,Z5872,Z1452,Z1452⟩,⟨(R u113 Z2536 113),Z7062,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z7610 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z875,Z5195,Z875,Z875⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6286 u118 118),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),Z7195,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3672,Z7733,Z3672,Z3672⟩⟩,⟨⟨(R Z1017 u88 88),(R Z5327 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2125,(R Z6562 u118 118),Z2125,Z2125⟩,⟨Z2981,(R Z7308 u88 88),Z2981,Z2981⟩,(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4228,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R Z5377 u100 100),Z1070,Z1070⟩,⟨(R u108 Z2166 108),Z6670,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3051 127),Z7353,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u72 (R u70 Z275 70) 72),(R Z4414 u90 90),(R u72 (R u70 Z275 70) 72),(R u72 (R u70 Z275 70) 72)⟩,⟨Z1298,(R Z5571 u90 90),Z1298,Z1298⟩,⟨(R u38 Z2368 38),Z6825,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5100,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1503 32),(R Z6022 u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2577 113),Z7106,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,Z7652,Z3517,Z3517⟩⟩,⟨⟨Z939,(R (R Z5225 u90 90) u100 100),Z939,Z939⟩,⟨Z1837,(R Z6366 u88 88),Z1837,Z1837⟩,⟨(R u127 (R u103 Z2846 103) 127),Z7226,(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,⟨Z3774,(R Z7774 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4274 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1097 u6 6),(R Z5418 u90 90),(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨(R Z2212 u44 44),(R Z6746 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3106,(R Z7402 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R Z4564 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z5636,Z1345,Z1345⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6847,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z7540 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u70 Z702 70),(R Z5128 u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1536,Z6166,Z1536,Z1536⟩,⟨(R u113 Z2635 113),(R Z7135 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7685 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z973,Z5254,Z973,Z973⟩,⟨(R u38 Z1941 38),Z6438,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7246 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4312,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1184 32),(R Z5469 u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2326,Z6768,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z7450,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4700,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1398,(R Z5784 u100 100),Z1398,Z1398⟩,⟨(R u49 Z2524 49),(R Z7039 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7567,Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5182,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6234,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2686,Z7176,Z2686,Z2686⟩,⟨Z3632,Z7712,Z3632,Z3632⟩⟩,⟨⟨Z989,Z5311,Z989,Z989⟩,⟨(R u38 Z2044 38),Z6510,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2952 113),Z7275,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4358,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1277,(R (R Z5522 u90 90) u100 100),Z1277,Z1277⟩,⟨Z2352,(R Z6797 u88 88),Z2352,Z2352⟩,⟨Z3203,(R (R Z7499 u88 88) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z599 76),Z5070,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1478,Z5958,Z1478,Z1478⟩,⟨Z2541,(R Z7080 u118 118),Z2541,Z2541⟩,⟨Z3452,(R Z7630 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z888,Z5202,Z888,Z888⟩,⟨Z1765,Z6302,Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z7203 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,Z7740,Z3719,Z3719⟩⟩,⟨⟨(R Z1021 u88 88),(R Z5334 u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2134,Z6571,Z2134,Z2134⟩,⟨Z2989,(R Z7317 u88 88),Z2989,Z2989⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4242,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1075,(R Z5381 u100 100),Z1075,Z1075⟩,⟨(R u108 Z2173 108),(R Z6702 u118 118),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3068,Z7361,Z3068,Z3068⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),(R Z4420 u90 90),(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1302,(R Z5578 u90 90),Z1302,Z1302⟩,⟨Z2381,Z6829,Z2381,Z2381⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7524 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5105 u90 90) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,Z6110,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z7111,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3528,(R Z7658 u118 118),Z3528,Z3528⟩⟩,⟨⟨Z950,(R Z5232 u90 90),Z950,Z950⟩,⟨(R Z1844 u44 44),(R Z6386 u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 (R u103 Z2852 103) 127),Z7230,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩,⟨Z3799,Z7795,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4288,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1119 70),(R Z5427 u90 90),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R u108 Z2224 108),(R Z6750 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3112,(R (R Z7409 u88 88) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),(R Z4580 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1366 u31 31),Z5648,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2477 u44 44),Z6855,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7549 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u70 Z715 70),Z5137,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6182,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2655,Z7149,Z2655,Z2655⟩,⟨Z3591,Z7690,Z3591,Z3591⟩⟩,⟨⟨Z977,(R Z5273 u100 100),Z977,Z977⟩,⟨(R u103 Z2004 103),Z6454,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7253,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1191 32),Z5503,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2339,(R Z6777 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z7458,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4720,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1405 32),(R Z5788 u100 100),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u113 Z2528 113),Z7043,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7585,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5186,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6250,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2695,Z7181,Z2695,Z2695⟩,⟨Z3642,Z7717,Z3642,Z3642⟩⟩,⟨⟨Z1000,(R Z5317 u100 100),Z1000,Z1000⟩,⟨(R u72 Z2076 72),Z6530,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2958 113),(R Z7288 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4366,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1285 u90 90),(R Z5529 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2356 38),(R Z6803 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3215,(R Z7503 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5076,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1483,(R Z5974 u88 88),Z1483,Z1483⟩,⟨(R u49 Z2545 49),(R Z7085 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,Z7636,Z3467,Z3467⟩⟩,⟨⟨(R Z911 u90 90),Z5206,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u103 Z1809 103),Z6318,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u38 Z2767 38),(R Z7208 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3756,(R Z7752 u118 118),Z3756,Z3756⟩⟩,⟨⟨Z1031,(R Z5338 u90 90),Z1031,Z1031⟩,⟨Z2142,(R Z6594 u118 118),Z2142,Z2142⟩,⟨Z3002,(R Z7330 u118 118),Z3002,Z3002⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1080,Z5402,Z1080,Z1080⟩,⟨(R u108 Z2177 108),Z6732,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3092 u44 44),Z7373,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88),Z4464,(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88)⟩,⟨Z1306,(R Z5583 u90 90),Z1306,Z1306⟩,⟨Z2393,Z6835,Z2393,Z2393⟩,⟨(R u127 Z3252 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z677,(R Z5111 u90 90),Z677,Z677⟩,⟨(R u32 Z1514 32),Z6126,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2619,Z7124,Z2619,Z2619⟩,⟨Z3553,(R Z7665 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z964,(R Z5237 u100 100),Z964,Z964⟩,⟨(R Z1922 u102 102),Z6402,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2875,Z7237,Z2875,Z2875⟩,⟨Z3816,Z7816,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4300,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1141,Z5431,Z1141,Z1141⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6754,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3116 108),Z7434,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z478,Z4658,Z478,Z478⟩,⟨Z1375,Z5702,Z1375,Z1375⟩,⟨(R u108 Z2492 108),(R Z6861 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3272 63),(R (R Z7555 u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5156 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6198,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2667,Z7160,Z2667,Z2667⟩,⟨Z3613,Z7696,Z3613,Z3613⟩⟩,⟨⟨Z981,Z5295,Z981,Z981⟩,⟨(R (R u103 Z2024 103) u111 111),Z6478,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u49 Z2921 49),Z7257,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3859⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4330 u100 100),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R Z1205 u8 8),(R Z5509 u90 90),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R Z2343 u111 111),Z6784,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3182,Z7483,Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5057,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1430 76),Z5863,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2532 113),(R Z7051 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3355,Z7594,Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5191,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6266,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u100 100),(R Z7188 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3652,Z7729,Z3652,Z3652⟩⟩,⟨⟨Z1010,Z5323,Z1010,Z1010⟩,⟨Z2110,Z6542,Z2110,Z2110⟩,⟨Z2969,(R Z7292 u118 118),Z2969,Z2969⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4376 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1290,(R (R Z5547 u90 90) u100 100),Z1290,Z1290⟩,⟨Z2360,Z6808,Z2360,Z2360⟩,⟨(R Z3224 u118 118),(R Z7509 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z618,Z5085,Z618,Z618⟩,⟨Z1494,Z5990,Z1494,Z1494⟩,⟨(R u49 Z2549 49),(R Z7092 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,Z7643,Z3493,Z3493⟩⟩,⟨⟨(R Z915 u90 90),Z5210,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1821,Z6338,Z1821,Z1821⟩,⟨(R u38 Z2773 38),(R Z7214 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3761,Z7763,Z3761,Z3761⟩⟩,⟨⟨Z1045,Z5350,Z1045,Z1045⟩,⟨Z2146,(R Z6622 u118 118),Z2146,Z2146⟩,⟨(R Z3013 u90 90),(R Z7341 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4206,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1053,Z5361,Z1053,Z1053⟩,⟨(R u108 Z2163 108),Z6658,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3024 63),Z7350,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4404 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R Z5568 u90 90),Z1295,Z1295⟩,⟨(R u38 Z2365 38),Z6820,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3229 u118 118),(R Z7515 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z5095,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,Z6006,Z1500,Z1500⟩,⟨(R u113 Z2571 113),Z7098,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3501,Z7649,Z3501,Z3501⟩⟩,⟨⟨Z934,Z5219,Z934,Z934⟩,⟨Z1830,(R Z6358 u88 88),Z1830,Z1830⟩,⟨(R u127 Z2837 127),Z7219,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3767,Z7770,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4260 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1089,Z5415,Z1089,Z1089⟩,⟨Z2182,Z6739,Z2182,Z2182⟩,⟨(R Z3097 u44 44),(R Z7399 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4500,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5613 u100 100),Z1341,Z1341⟩,⟨(R Z2400 u102 102),Z6841,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3259 127),(R Z7536 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z5123,Z694,Z694⟩,⟨Z1525,Z6154,Z1525,Z1525⟩,⟨(R u113 Z2632 113),Z7131,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3564,Z7675,Z3564,Z3564⟩⟩,⟨⟨Z970,Z5245,Z970,Z970⟩,⟨(R u38 Z1932 38),Z6422,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2884,Z7242,Z2884,Z2884⟩,⟨Z3828,Z7839,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1177 u88 88),Z5447,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6763,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3128 63),(R Z7442 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4684,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1393,(R Z5773 u100 100),Z1393,Z1393⟩,⟨(R u49 Z2511 49),Z6882,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5177,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6222,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2678,(R Z7170 u118 118),Z2678,Z2678⟩,⟨Z3618,Z7709,Z3618,Z3618⟩⟩,⟨⟨Z986,Z5308,Z986,Z986⟩,⟨Z2030,Z6498,Z2030,Z2030⟩,⟨(R u113 Z2943 113),Z7269,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4350,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1256,(R Z5518 u90 90),Z1256,Z1256⟩,⟨Z2349,(R Z6794 u88 88),Z2349,Z2349⟩,⟨Z3197,(R Z7491 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z5066,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,Z5883,Z1465,Z1465⟩,⟨(R u113 Z2537 113),(R Z7066 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7616 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z885,Z5196,Z885,Z885⟩,⟨(R (R Z1760 u100 100) u102 102),Z6290,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),Z7199,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3697,Z7734,Z3697,Z3697⟩⟩,⟨⟨(R Z1018 u88 88),(R Z5328 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2130,(R Z6563 u118 118),Z2130,Z2130⟩,⟨Z2984,(R Z7309 u88 88),Z2984,Z2984⟩,(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4232,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1071,(R Z5378 u100 100),Z1071,Z1071⟩,⟨Z2168,Z6690,Z2168,Z2168⟩,⟨(R u127 Z3056 127),Z7356,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u72 (R u70 Z276 70) 72),(R Z4416 u90 90),(R u72 (R u70 Z276 70) 72),(R u72 (R u70 Z276 70) 72)⟩,⟨Z1299,(R Z5573 u90 90),Z1299,Z1299⟩,⟨Z2377,Z6826,Z2377,Z2377⟩,⟨(R u63 Z3237 63),(R Z7521 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5101,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1504 32),Z6026,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2593 u118 118),Z7107,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3519,Z7653,Z3519,Z3519⟩⟩,⟨⟨Z940,(R Z5228 u90 90),Z940,Z940⟩,⟨(R Z1839 u44 44),(R Z6370 u88 88),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u127 Z2847 127),Z7227,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3787,Z7775,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4275 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,(R Z5419 u90 90),Z1107,Z1107⟩,⟨(R Z2214 u44 44),Z6747,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),(R Z7404 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4568 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5639,Z1355,Z1355⟩,⟨Z2454,Z6849,Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R Z7543 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u70 Z705 70),Z5134,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1546,Z6170,Z1546,Z1546⟩,⟨(R u113 Z2636 113),Z7136,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,Z7686,Z3578,Z3578⟩⟩,⟨⟨Z974,Z5255,Z974,Z974⟩,⟨(R u38 (R Z1946 u6 6) 38),(R Z6442 u118 118),(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z7247,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4314 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R Z5470 u100 100),Z1186,Z1186⟩,⟨Z2328,Z6769,Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R Z7451 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4708,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u32 Z1399 32),(R Z5785 u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2525 113),Z7040,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,Z7569,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z762 15),Z5183,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6238 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2688,Z7177,Z2688,Z2688⟩,⟨Z3633,Z7714,Z3633,Z3633⟩⟩,⟨⟨Z990,(R Z5313 u90 90),Z990,Z990⟩,⟨Z2047,Z6518,Z2047,Z2047⟩,⟨(R u113 Z2953 113),(R Z7276 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4360,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1280,(R Z5525 u90 90),Z1280,Z1280⟩,⟨(R u38 Z2353 38),(R Z6799 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3209,(R Z7500 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5071,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1479,Z5962,Z1479,Z1479⟩,⟨(R u49 Z2542 49),(R Z7082 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,Z7631,Z3454,Z3454⟩⟩,⟨⟨Z889,Z5203,Z889,Z889⟩,⟨(R Z1788 u39 39),Z6306,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2750 u118 118),(R Z7204 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3722,Z7745,Z3722,Z3722⟩⟩,⟨⟨(R Z1022 u88 88),(R Z5335 u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2135,Z6578,Z2135,Z2135⟩,⟨Z2990,(R (R Z7318 u88 88) u118 118),Z2990,Z2990⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4244,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5399,Z1076,Z1076⟩,⟨(R u108 Z2174 108),Z6706,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3071,Z7362,Z3071,Z3071⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4448,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1303,(R Z5579 u90 90),Z1303,Z1303⟩,⟨Z2384,Z6830,Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z7525 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5108 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1511 32),(R Z6114 u88 88),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2607 49),Z7112,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3536,Z7659,Z3536,Z3536⟩⟩,⟨⟨Z951,(R Z5233 u90 90),Z951,Z951⟩,⟨Z1871,(R Z6390 u88 88),Z1871,Z1871⟩,⟨Z2859,Z7231,Z2859,Z2859⟩,⟨Z3800,(R Z7796 u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4290,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5428 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2241 u111 111),Z6751,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u108 Z3113 108),Z7412,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4584 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1367 u31 31),Z5650,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2478,Z6857,Z2478,Z2478⟩,⟨(R u63 Z3269 63),(R (R Z7550 u88 88) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z716,(R Z5150 u100 100),Z716,Z716⟩,⟨(R Z1550 u96 96),Z6186,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2664,(R Z7150 u118 118),Z2664,Z2664⟩,⟨Z3593,Z7693,Z3593,Z3593⟩⟩,⟨⟨Z978,(R Z5274 u100 100),Z978,Z978⟩,⟨(R u103 Z2006 103),Z6458,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2912,Z7254,Z2912,Z2912⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4320,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1193 32),Z5504,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2340,(R Z6779 u88 88),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R Z7459 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4724,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 Z1407 32),Z5843,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2529 113),Z7044,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z7586 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5187,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u100 100),Z7185,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3644,(R Z7721 u118 118),Z3644,Z3644⟩⟩,⟨⟨Z1004,Z5320,Z1004,Z1004⟩,⟨Z2083,Z6534,Z2083,Z2083⟩,⟨Z2961,Z7289,Z2961,Z2961⟩,Z3885⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4368,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1286 u90 90),(R Z5530 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2357 38),(R (R Z6804 u88 88) u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3216,(R Z7505 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5078 u100 100),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1490,Z5978,Z1490,Z1490⟩,⟨(R u49 Z2546 49),(R Z7086 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,Z7640,Z3488,Z3488⟩⟩,⟨⟨(R Z912 u90 90),Z5207,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u103 Z1810 103),Z6322,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2768,(R Z7211 u88 88),Z2768,Z2768⟩,⟨Z3758,Z7755,Z3758,Z3758⟩⟩,⟨⟨Z1032,(R Z5339 u90 90),Z1032,Z1032⟩,⟨Z2143,(R Z6595 u118 118),Z2143,Z2143⟩,⟨Z3003,Z7332,Z3003,Z3003⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1081,Z5405,Z1081,Z1081⟩,⟨(R u108 Z2178 108),Z6733,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3093,Z7380,Z3093,Z3093⟩⟩,⟨⟨Z406,Z4466,Z406,Z406⟩,⟨Z1307,(R Z5584 u90 90),Z1307,Z1307⟩,⟨(R Z2396 u102 102),Z6836,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7530 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z683,(R Z5112 u90 90),Z683,Z683⟩,⟨(R u32 Z1515 32),Z6130,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2621 113),Z7125,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3555,Z7667,Z3555,Z3555⟩⟩,⟨⟨Z965,Z5240,Z965,Z965⟩,⟨(R u38 Z1925 38),Z6406,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2878,Z7238,Z2878,Z2878⟩,⟨Z3817,(R Z7817 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4301,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1142,Z5436,Z1142,Z1142⟩,⟨(R u108 Z2280 108),Z6755,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3117 108),Z7436,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z480 u12 12),Z4660,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1387,Z5704,Z1387,Z1387⟩,⟨(R u108 Z2497 108),Z6862,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7556 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z731 15),Z5172,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6202,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2669,Z7162,Z2669,Z2669⟩,⟨Z3614,Z7698,Z3614,Z3614⟩⟩,⟨⟨Z982,Z5296,Z982,Z982⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u111 111),Z6482,(R (R u103 (R Z2025 u71 71) 103) u111 111),(R (R u103 (R Z2025 u71 71) 103) u111 111)⟩,⟨(R u49 Z2927 49),Z7262,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3860⟩⟩,⟨⟨⟨Z141,(R Z4332 u100 100),Z141,Z141⟩,⟨Z1235,(R (R Z5511 u90 90) u100 100),Z1235,Z1235⟩,⟨(R Z2344 u111 111),Z6785,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3188,(R Z7484 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),Z5058,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1440 76),Z5865,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2533 113),Z7052,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R Z7595 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5192,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1723 38),Z6270,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2700,Z7191,Z2700,Z2700⟩,⟨Z3654,(R Z7730 u118 118),Z3654,Z3654⟩⟩,⟨⟨Z1011,Z5324,Z1011,Z1011⟩,⟨Z2115,Z6546,Z2115,Z2115⟩,⟨Z2972,(R Z7293 u88 88),Z2972,Z2972⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4384 u90 90) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,(R (R Z5548 u90 90) u100 100),Z1291,Z1291⟩,⟨Z2361,(R Z6816 u118 118),Z2361,Z2361⟩,⟨(R Z3225 u118 118),(R (R Z7510 u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),Z5086,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1495,Z5991,Z1495,Z1495⟩,⟨(R u49 Z2550 49),(R (R Z7093 u88 88) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,Z7644,Z3495,Z3495⟩⟩,⟨⟨Z917,(R Z5212 u100 100),Z917,Z917⟩,⟨Z1822,(R Z6342 u118 118),Z1822,Z1822⟩,⟨Z2775,Z7215,Z2775,Z2775⟩,⟨Z3762,Z7765,Z3762,Z3762⟩⟩,⟨⟨Z1046,Z5351,Z1046,Z1046⟩,⟨Z2153,Z6626,Z2153,Z2153⟩,⟨(R Z3014 u90 90),Z7343,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4214 u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1058,Z5362,Z1058,Z1058⟩,⟨(R u108 Z2164 108),Z6662,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3025 63),(R Z7351 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4408 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,(R Z5569 u90 90),Z1296,Z1296⟩,⟨(R u38 Z2366 38),Z6821,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3232 63),(R Z7518 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5098,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1501 32),Z6014,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2575 113),Z7103,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,(R Z7650 u118 118),Z3505,Z3505⟩⟩,⟨⟨Z935,Z5220,Z935,Z935⟩,⟨Z1831,(R Z6359 u88 88),Z1831,Z1831⟩,⟨(R u127 (R u103 Z2840 103) 127),Z7224,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,⟨Z3769,Z7772,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z35,Z4262,Z35,Z35⟩,⟨Z1091,Z5416,Z1091,Z1091⟩,⟨Z2187,Z6740,Z2187,Z2187⟩,⟨Z3099,(R Z7400 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z437 65),Z4504,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5615 u100 100),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6845,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z695 u6 6),Z5125,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1534,Z6158,Z1534,Z1534⟩,⟨(R u113 Z2633 113),Z7133,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,Z7677,Z3566,Z3566⟩⟩,⟨⟨Z971,(R Z5248 u100 100),Z971,Z971⟩,⟨(R u38 Z1935 38),Z6426,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2885,Z7244,Z2885,Z2885⟩,⟨Z3829,Z7841,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z88,Z4308,Z88,Z88⟩,⟨(R (R Z1179 u71 71) u88 88),Z5450,(R (R Z1179 u71 71) u88 88),(R (R Z1179 u71 71) u88 88)⟩,⟨Z2295,(R Z6765 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7443,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4692,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1394,(R Z5779 u100 100),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z6883 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R Z7565 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5178,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6226 u118 118),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2680,Z7171,Z2680,Z2680⟩,⟨Z3619,(R Z7710 u118 118),Z3619,Z3619⟩⟩,⟨⟨Z987,Z5309,Z987,Z987⟩,⟨(R u38 Z2041 38),Z6502,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2946 113),(R Z7270 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4354,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1259,(R Z5519 u90 90),Z1259,Z1259⟩,⟨(R u38 Z2350 38),(R Z6795 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3200,(R Z7497 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z594 76),Z5068,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1470 u31 31),Z5915,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2538 113),Z7067,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z7627,Z3420,Z3420⟩⟩,⟨⟨Z886,(R Z5198 u100 100),Z886,Z886⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6294 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),(R Z7200 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3704,Z7738,Z3704,Z3704⟩⟩,⟨⟨(R Z1019 u88 88),(R (R Z5330 u90 90) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2131,Z6566,Z2131,Z2131⟩,⟨Z2986,(R Z7310 u88 88),Z2986,Z2986⟩,(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4238,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z5379 u100 100),Z1072,Z1072⟩,⟨Z2169,(R Z6694 u118 118),Z2169,Z2169⟩,⟨(R u127 Z3061 127),Z7359,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),(R Z4418 u90 90),(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1300,(R Z5574 u90 90),Z1300,Z1300⟩,⟨Z2378,(R Z6827 u118 118),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z7522 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5102 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z6102,Z1506,Z1506⟩,⟨Z2594,Z7108,Z2594,Z2594⟩,⟨Z3521,Z7654,Z3521,Z3521⟩⟩,⟨⟨Z948,(R Z5229 u90 90),Z948,Z948⟩,⟨(R Z1840 u44 44),(R Z6374 u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u127 (R u103 Z2849 103) 127),Z7228,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩,⟨Z3793,Z7779,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4276 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1108 70),(R (R Z5421 u90 90) u100 100),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u108 Z2217 108),Z6748,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3108,(R Z7407 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),(R Z4572 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5640,Z1356,Z1356⟩,⟨(R Z2475 u44 44),Z6853,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u70 Z706 70),Z5135,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6174,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2645,Z7142,Z2645,Z2645⟩,⟨Z3579,Z7688,Z3579,Z3579⟩⟩,⟨⟨Z975,Z5256,Z975,Z975⟩,⟨(R u38 (R Z1948 u6 6) 38),Z6446,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7248,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4315 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1187 32),(R Z5471 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2330,Z6771,Z2330,Z2330⟩,⟨(R u127 Z3154 127),Z7452,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4712,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1401 32),(R Z5786 u100 100),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2526 113),Z7041,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7575,Z3320,Z3320⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5184,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2691,Z7178,Z2691,Z2691⟩,⟨Z3639,Z7715,Z3639,Z3639⟩⟩,⟨⟨Z998,Z5314,Z998,Z998⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6522,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u113 Z2955 113),Z7277,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4362,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1282 u90 90),(R Z5526 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2354,(R Z6800 u88 88),Z2354,Z2354⟩,⟨Z3210,(R Z7501 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5073,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1481,Z5966,Z1481,Z1481⟩,⟨(R u49 Z2543 49),(R Z7083 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z7633,Z3456,Z3456⟩⟩,⟨⟨Z903,Z5204,Z903,Z903⟩,⟨Z1789,Z6310,Z1789,Z1789⟩,⟨(R u38 Z2756 38),(R Z7205 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3733,(R Z7746 u118 118),Z3733,Z3733⟩⟩,⟨⟨Z1023,(R Z5336 u90 90),Z1023,Z1023⟩,⟨Z2136,Z6586,Z2136,Z2136⟩,⟨Z2992,(R Z7319 u88 88),Z2992,Z2992⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z5400,Z1077,Z1077⟩,⟨(R u108 Z2175 108),(R Z6710 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3075,Z7367,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z314 15),Z4456,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1304,(R Z5581 u90 90),Z1304,Z1304⟩,⟨Z2386,Z6831,Z2386,Z2386⟩,⟨(R u127 Z3249 127),(R Z7527 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,(R Z5109 u90 90),Z669,Z669⟩,⟨(R u32 Z1512 32),Z6118,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2609 49),Z7115,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3546,Z7660,Z3546,Z3546⟩⟩,⟨⟨Z960,(R Z5234 u90 90),Z960,Z960⟩,⟨(R Z1897 u39 39),(R (R Z6394 u88 88) u118 118),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2872,Z7235,Z2872,Z2872⟩,⟨Z3810,Z7805,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z5429 u90 90),Z1129,Z1129⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6752,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u108 Z3114 108),(R Z7421 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z455,(R Z4588 u100 100),Z455,Z455⟩,⟨Z1369,Z5652,Z1369,Z1369⟩,⟨(R Z2479 u44 44),Z6859,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3270 63),(R Z7553 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u70 Z717 70),(R Z5153 u100 100),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6190,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2665,(R Z7156 u118 118),Z2665,Z2665⟩,⟨Z3595,Z7694,Z3595,Z3595⟩⟩,⟨⟨Z979,(R Z5275 u100 100),Z979,Z979⟩,⟨(R u103 Z2009 103),Z6462,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2917 49),(R Z7255 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4322,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1197 32),Z5506,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2341,Z6782,Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z7465,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4728,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u32 Z1412 32),Z5849,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2530 113),Z7045,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z7587,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5189,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6258,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2697 u100 100),(R Z7186 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3649,Z7727,Z3649,Z3649⟩⟩,⟨⟨Z1005,Z5321,Z1005,Z1005⟩,⟨Z2084,Z6535,Z2084,Z2084⟩,⟨Z2965,(R Z7290 u118 118),Z2965,Z2965⟩,Z3886⟩⟩,⟨⟨⟨Z194,(R Z4372 u90 90),Z194,Z194⟩,⟨Z1287,(R Z5531 u90 90),Z1287,Z1287⟩,⟨Z2358,(R Z6805 u88 88),Z2358,Z2358⟩,⟨Z3219,(R Z7506 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5081,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1492,Z5982,Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z7089 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R Z7641 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z913,(R Z5208 u90 90),Z913,Z913⟩,⟨(R Z1815 u100 100),Z6326,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u38 Z2769 38),(R Z7212 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3759,Z7756,Z3759,Z3759⟩⟩,⟨⟨Z1037,Z5345,Z1037,Z1037⟩,⟨Z2144,Z6598,Z2144,Z2144⟩,⟨Z3008,Z7336,Z3008,Z3008⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4254,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1083,Z5409,Z1083,Z1083⟩,⟨Z2179,(R Z6734 u88 88),Z2179,Z2179⟩,⟨(R Z3094 u44 44),Z7387,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4468,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1308,(R Z5585 u90 90),Z1308,Z1308⟩,⟨Z2397,(R Z6837 u118 118),Z2397,Z2397⟩,⟨(R u127 Z3254 127),(R Z7532 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z5113 u90 90),Z690,Z690⟩,⟨(R u32 Z1516 32),Z6134,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2622 113),(R Z7126 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3560,Z7670,Z3560,Z3560⟩⟩,⟨⟨Z966,Z5241,Z966,Z966⟩,⟨(R u38 Z1927 38),Z6410,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2880,Z7239,Z2880,Z2880⟩,⟨Z3823,(R Z7830 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4302,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1154 u31 31),Z5439,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6756,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3119,Z7437,Z3119,Z3119⟩⟩,⟨⟨(R Z483 u12 12),Z4664,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1388,(R Z5770 u100 100),Z1388,Z1388⟩,⟨(R (R Z2504 u80 80) u111 111),Z6866,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7561 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z5173,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 Z1617 32),Z6206,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2670,Z7167,Z2670,Z2670⟩,⟨Z3615,Z7702,Z3615,Z3615⟩⟩,⟨⟨Z983,Z5300,Z983,Z983⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u111 111),(R Z6486 u118 118),(R (R u103 (R Z2027 u71 71) 103) u111 111),(R (R u103 (R Z2027 u71 71) 103) u111 111)⟩,⟨(R u49 Z2930 49),(R Z7263 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4342,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1236,(R Z5514 u90 90),Z1236,Z1236⟩,⟨(R Z2345 u111 111),Z6790,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3192,(R Z7486 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z551 79),(R Z5059 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5869,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z7054 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,Z7596,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5193,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1730 38),Z6278,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2707 49),Z7192,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3656,Z7731,Z3656,Z3656⟩⟩,⟨⟨Z1012,Z5325,Z1012,Z1012⟩,⟨Z2119,Z6554,Z2119,Z2119⟩,⟨Z2977,(R Z7305 u118 118),Z2977,Z2977⟩,Z4130⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4394 u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1292,(R (R Z5549 u90 90) u100 100),Z1292,Z1292⟩,⟨(R u38 Z2362 38),Z6817,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3226,(R Z7511 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z621 15),Z5087,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z5994,Z1496,Z1496⟩,⟨(R u49 Z2551 49),(R Z7094 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,Z7645,Z3496,Z3496⟩⟩,⟨⟨Z922,Z5215,Z922,Z922⟩,⟨Z1824,Z6346,Z1824,Z1824⟩,⟨Z2806,Z7216,Z2806,Z2806⟩,⟨Z3763,(R Z7766 u118 118),Z3763,Z3763⟩⟩,⟨⟨Z1048,(R Z5353 u100 100),Z1048,Z1048⟩,⟨Z2154,Z6630,Z2154,Z2154⟩,⟨(R Z3015 u90 90),Z7345,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4198 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27694 ok27694)
