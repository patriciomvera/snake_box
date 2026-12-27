import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s31166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333587488792) (lf 57349) (lf 57349)) (node (lf 32438747504683) (lf 1135007169977434140) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711852185) (lf 801722100888010760) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 909818389160558630) (lf 2072701) (lf 2072701))) (node (node (lf 1946263563) (lf 1080971125167358006) (lf 1946263563) (lf 1946263563)) (node (lf 837769598262853778) (lf 7822239238048180518958) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 134148204068912) (lf 3195139) (lf 3195139))) (node (node (lf 1946329093) (lf 837748699420786704) (lf 1946329093) (lf 1946329093)) (node (lf 516151) (lf 122609640030216) (lf 516151) (lf 516151)) (node (lf 7584194605) (lf 9002920912068589207564) (lf 7584194605) (lf 7584194605)) (node (lf 3522871) (lf 9003002010946742485066) (lf 3522871) (lf 3522871))) (node (node (lf 270359) (lf 6862972505321892069400) (lf 270359) (lf 270359)) (node (lf 16174932113) (lf 14966784048) (lf 16174932113) (lf 16174932113)) (node (lf 139104933028083) (lf 1098959680724058132) (lf 139104933028083) (lf 139104933028083)) (lf 3342701))) (node (node (node (lf 1089541) (lf 107215269134364) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 1117024657037197340) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003407790235) (lf 1062940778772611080) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050861) (lf 8117369126630537445418) (lf 17249050861) (lf 17249050861))) (node (node (lf 5301739535) (lf 1116998268757737507) (lf 5301739535) (lf 5301739535)) (node (lf 11437512784544503578646) (lf 9150539919346505515054) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315693637) (lf 7453232280287582666764) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 9003001997752602951730) (lf 3408153) (lf 3408153))) (node (node (lf 3691175943) (lf 7084369458605781860368) (lf 3691175943) (lf 3691175943)) (node (lf 565315) (lf 1004423672578670604) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 8117306064141126238228) (lf 7449731119) (lf 7449731119)) (lf 3227973)) (node (node (lf 1826967) (lf 7600923333064909127704) (lf 1826967) (lf 1826967)) (node (lf 133605361361107) (lf 14966784068) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 765702101170208804) (lf 8121147479) (lf 8121147479)) (lf 3441021))) (node (node (node (lf 1006706695) (lf 105557613084716) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 1080963973643681836) (lf 131403384971431) (lf 131403384971431)) (node (lf 1024093) (lf 97863514603528) (lf 1024093) (lf 1024093)) (node (lf 2105583) (lf 990889780730806320) (lf 2105583) (lf 2105583))) (node (node (lf 26940249612297) (lf 1135026965952036954) (lf 26940249612297) (lf 26940249612297)) (node (lf 106115288719513) (lf 8855392020763685584954) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577781927) (lf 909804095509233676) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1098993770148298834) (lf 3309861) (lf 3309861))) (node (node (lf 1261025489527685128) (lf 9298023783451228373008) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5302214667) (lf 1098983322371915796) (lf 5302214667) (lf 5302214667)) (node (lf 70926084153393) (lf 9002776801278559600660) (lf 70926084153393) (lf 70926084153393)) (lf 3539279)) (node (node (lf 12953329817) (lf 9150566928849641881624) (lf 12953329817) (lf 12953329817)) (node (lf 64327672045637) (lf 122609640030278) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515496) (lf 801730898189238308) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 819744752043212816))) (node (node (node (lf 2885804043) (lf 819750800632234030) (lf 2885804043) (lf 2885804043)) (node (lf 62125695672337) (lf 1117005965339246636) (lf 62125695672337) (lf 62125695672337)) (node (lf 1827023) (lf 1098993765584617480) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 129749620391984) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161191059) (lf 8855121781696298680336) (lf 14161191059) (lf 14161191059)) (node (lf 12550824091) (lf 9150666041026793046100) (lf 12550824091) (lf 12550824091)) (node (lf 15906726091) (lf 101164465848332) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 1098993765584617540) (lf 3506479) (lf 3506479))) (node (node (lf 6107389979) (lf 981868287690506264) (lf 6107389979) (lf 6107389979)) (node (lf 6241689613) (lf 122606687125542) (lf 6241689613) (lf 6241689613)) (node (lf 16443662547) (lf 101165002424340) (lf 16443662547) (lf 16443662547)) (lf 3473761)) (node (node (lf 10847144907794593103878) (lf 819750793317302300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1098999269653364884) (lf 134155384815720) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615723) (lf 1062939679261245476) (lf 8389615723) (lf 8389615723)) (lf 1135014318145765392)))) (node (node (node (node (lf 1204357) (lf 1080953530968047640) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 963875879145439260) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133398278171) (lf 990873288056143880) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227619436) (lf 990883183661203494) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1946263557) (lf 954870335869190202) (lf 1946263557) (lf 1946263557)) (node (lf 8929061901273685835922) (lf 7822257252446690033710) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990891) (lf 6567779557548658819084) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 97861233049650) (lf 3326211) (lf 3326211))) (node (node (lf 83572884127876) (lf 963849490866208784) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564855) (lf 134155384815624) (lf 1564855) (lf 1564855)) (node (lf 139104396091621) (lf 8707854071681992327180) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473723) (lf 9003002015344788996178) (lf 3473723) (lf 3473723))) (node (node (lf 188431) (lf 8043564126041450856472) (lf 188431) (lf 188431)) (node (lf 50033618231379) (lf 122609640030256) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 9002920916466635718676) (lf 139104933028053) (lf 139104933028053)) (lf 3539313))) (node (node (node (lf 4630585349) (lf 119859854393372) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 837765192095219756) (lf 59926672416781) (lf 59926672416781)) (node (lf 9224371956933029609626) (lf 909820588183601160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549853) (lf 1062950678538584106) (lf 16980549853) (lf 16980549853))) (node (node (lf 9731956875) (lf 1135014321366990912) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669491) (lf 9298140893534214635566) (lf 135802102669491) (lf 135802102669491)) (node (lf 6778560549) (lf 6567806579146423091212) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 12348604484) (lf 3391773) (lf 3391773))) (node (node (lf 12282175639) (lf 8855256889685120040976) (lf 12282175639) (lf 12282175639)) (node (lf 1663171) (lf 1004392886789505044) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 747678905225494548) (lf 16175194287) (lf 16175194287)) (lf 3162439)) (node (node (lf 1318945) (lf 9150449835259330035736) (lf 1318945) (lf 1318945)) (node (lf 8929206034056162730178) (lf 122610311954524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 8707628904894762926116) (lf 16712130791) (lf 16712130791)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 116561319460908) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 963872580610506796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820701) (lf 129754720993288) (lf 6241820701) (lf 6241820701)) (node (lf 2056431) (lf 12348588080) (lf 2056431) (lf 2056431))) (node (node (lf 10035244966473436872712) (lf 1135039060579942512) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12953526425) (lf 7896161332227578953792) (lf 12953526425) (lf 12953526425)) (node (lf 13282196226605860044900) (lf 1062926485121531916) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 134152767570024) (lf 3309863) (lf 3309863))) (node (node (lf 12416393367) (lf 9298113855443775946768) (lf 12416393367) (lf 12416393367)) (node (lf 1053962173398212802) (lf 122607895871524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323209264) (lf 81368558469140) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3424597)) (node (node (lf 319523) (lf 9298275989428408090648) (lf 319523) (lf 319523)) (node (lf 12544308438262509879316) (lf 1004423676739420234) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756623464) (lf 8707664933691781955620) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 864780748316999696))) (node (node (node (lf 9597722763) (lf 864786796906020910) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795126800) (lf 1117009263874179116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 193522637176864) (lf 134148204068872) (lf 193522637176864) (lf 193522637176864)) (node (lf 1056881) (lf 134148203790384) (lf 1056881) (lf 1056881))) (node (node (lf 14161240211) (lf 783705503086903312) (lf 14161240211) (lf 14161240211)) (node (lf 16845856923) (lf 122606552866852) (lf 16845856923) (lf 16845856923)) (node (lf 16846250187) (lf 945832893065232396) (lf 16846250187) (lf 16846250187)) (node (lf 3309873) (lf 129749620686916) (lf 3309873) (lf 3309873))) (node (node (lf 14698111115) (lf 783709901133545496) (lf 14698111115) (lf 14698111115)) (node (lf 1495254456089526284) (lf 1004423674323501094) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16846315731) (lf 990893083024130068) (lf 16846315731) (lf 16846315731)) (lf 3162467)) (node (node (lf 15503581351) (lf 954858784151683100) (lf 15503581351) (lf 15503581351)) (node (lf 1540295949585793046) (lf 765688905285599240) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8255266875) (lf 8707773020082839044132) (lf 8255266875) (lf 8255266875)) (lf 83565836787736)))) (node (node (node (node (lf 1204359) (lf 2953076764) (lf 1204359) (lf 1204359)) (node (lf 1053944579064422562) (lf 981901273039798300) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12765696388745191374874) (lf 765702099425329160) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245805) (lf 101166478655530) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 79174300680324) (lf 1116999922454822970) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852040213) (lf 7822284274044454305838) (lf 7852040213) (lf 7852040213)) (node (lf 1990819) (lf 7453223273088327909388) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 1062947375842623538) (lf 3293449) (lf 3293449))) (node (node (lf 116558232961156) (lf 1134986279256424464) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441222253865320480) (lf 1004396184787566604) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 138554573168874) (lf 9003074034455920082956) (lf 138554573168874) (lf 138554573168874)) (node (lf 3375425) (lf 1099008059235991656) (lf 3375425) (lf 3375425))) (node (node (lf 1319055) (lf 6863008534118911098904) (lf 1319055) (lf 1319055)) (node (lf 50033483997203) (lf 134155384815664) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135043461982863588) (lf 990873288862040084) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 95668450738220) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 1080959575597105196) (lf 26941189349415) (lf 26941189349415)) (node (lf 8389369947) (lf 97859890708488) (lf 8389369947) (lf 8389369947)) (node (lf 1056887) (lf 1098971775351947306) (lf 1056887) (lf 1056887))) (node (node (lf 11745222795) (lf 981901280086278228) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 7822284278442500816950) (lf 135801968418983) (lf 135801968418983)) (node (lf 134156258156708) (lf 8117333081340843999244) (lf 134156258156708) (lf 134156258156708)) (node (lf 3522845) (lf 12348883012) (lf 3522845) (lf 3522845))) (node (node (lf 14429905047) (lf 9150422809263519252496) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565910645915652) (lf 122607895740436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911023) (lf 9002758786880050085908) (lf 16040911023) (lf 16040911023)) (lf 3375437)) (node (node (lf 270365) (lf 9150512885654113337368) (lf 270365) (lf 270365)) (node (lf 8929206034056095482002) (lf 14965850180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 90164517273636) (lf 16577880247) (lf 16577880247)) (lf 3506559))) (node (node (node (lf 9739988966106397196292) (lf 131952334995500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416622125) (lf 927847081589604396) (lf 35737416622125) (lf 35737416622125)) (node (lf 138553297944788) (lf 120952453627912) (lf 138553297944788) (lf 138553297944788)) (node (lf 2023615) (lf 12348882992) (lf 2023615) (lf 2023615))) (node (node (lf 87970662170764) (lf 6420151563962208682000) (lf 87970662170764) (lf 87970662170764)) (node (lf 1116998273120780440) (lf 9298113881832055013440) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1621361844068098148) (lf 8117369110137863028748) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3309867) (lf 129749620408388) (lf 3309867) (lf 3309867))) (node (node (lf 12416458905) (lf 9298239956233342550032) (lf 12416458905) (lf 12416458905)) (node (lf 8634058124478159274122) (lf 1004418176631062564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 81370840170516) (lf 140753663541484) (lf 140753663541484)) (lf 3539287)) (node (node (lf 1368227) (lf 105557411594268) (lf 1368227) (lf 1368227)) (node (lf 14295916693) (lf 1099000918181838922) (lf 14295916693) (lf 14295916693)) (node (lf 16712130745) (lf 90164651655204) (lf 16712130745) (lf 16712130745)) (lf 963877532305375248))) (node (node (node (lf 11476787339) (lf 1080971124630487086) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 1135024762163740716) (lf 3959873587) (lf 3959873587)) (node (lf 942183) (lf 666609713886167052) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 1098989367538040880) (lf 17249050865) (lf 17249050865))) (node (node (lf 1677893651) (lf 927820693310242832) (lf 1677893651) (lf 1677893651)) (node (lf 16980123835) (lf 122606552645640) (lf 16980123835) (lf 16980123835)) (node (lf 7584194667) (lf 1098955282677530636) (lf 7584194667) (lf 7584194667)) (node (lf 3391797) (lf 111057654333510) (lf 3391797) (lf 3391797))) (node (node (lf 51129237020685) (lf 927825091356885016) (lf 51129237020685) (lf 51129237020685)) (node (lf 1504262753983479822) (lf 122606955397162) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 2007157) (lf 81368558632980) (lf 2007157) (lf 2007157)) (lf 3342691)) (node (node (lf 8486322024707295297670) (lf 1135002771930857500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1108007568553951382) (lf 76970377445384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 9003001990056021557284) (lf 16980599003) (lf 16980599003)) (lf 783709901133471768)))) (node (node (node (node (lf 1597579) (lf 95668450738204) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 1080981565829988380) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510733439131) (lf 909817289648668680) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599005) (lf 93465468076074) (lf 16980599005) (lf 16980599005))) (node (node (lf 1171471) (lf 963877535526600768) (lf 1171471) (lf 1171471)) (node (lf 169332575600660) (lf 9150512897748741242926) (lf 169332575600660) (lf 169332575600660)) (node (lf 7852597349) (lf 9002749775282748817420) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 8707773027779420438578) (lf 3490065) (lf 3490065))) (node (node (lf 3691192343) (lf 7822203192758487072784) (lf 3691192343) (lf 3691192343)) (node (lf 17248559289) (lf 122604942295052) (lf 17248559289) (lf 17248559289)) (node (lf 7584211051) (lf 738671707312914452) (lf 7584211051) (lf 7584211051)) (lf 3522881)) (node (node (lf 1269903) (lf 9297978751853001097240) (lf 1269903) (lf 1269903)) (node (lf 102158438002440724053245970) (lf 1004423675128807474) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748884) (lf 1098959680724336660) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 102259078152236) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 927841584031383596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8389369947) (lf 129749620228104) (lf 8389369947) (lf 8389369947)) (node (lf 974959) (lf 101167015542832) (lf 974959) (lf 974959))) (node (node (lf 1187857) (lf 1080981571400237142) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 9298023804341949300790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 801717702841729036) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 990902981044699210) (lf 3522847) (lf 3522847))) (node (node (lf 18143619751945) (lf 7896071233846752313360) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736550504384708614) (lf 1004418175557320724) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946281) (lf 765693305077186580) (lf 62129856946281) (lf 62129856946281)) (lf 3408207)) (node (node (lf 4362346513) (lf 9150539907251877609496) (lf 4362346513) (lf 4362346513)) (node (lf 51132995624981) (lf 14966128708) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 90166933192740) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107212047613968))) (node (node (node (lf 1188963496839159812) (lf 136352529055788) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 62126769446959) (lf 1080969471201902636) (lf 62126769446959) (lf 62126769446959)) (node (lf 138553297944788) (lf 990902974870536200) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105473) (lf 111055641018416) (lf 2105473) (lf 2105473))) (node (node (lf 5570453523) (lf 7600743184681767469072) (lf 5570453523) (lf 5570453523)) (node (lf 11584834533905444192282) (lf 9150666030031676768320) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315742763) (lf 101164465569804) (lf 7315742763) (lf 7315742763)) (node (lf 3457325) (lf 1062960569982206020) (lf 3457325) (lf 3457325))) (node (node (lf 1946378251) (lf 819738698689249304) (lf 1946378251) (lf 1946378251)) (node (lf 7315628107) (lf 1099000915631702052) (lf 7315628107) (lf 7315628107)) (node (lf 8255332435) (lf 801722102096216084) (lf 8255332435) (lf 8255332435)) (lf 3318163)) (node (node (lf 10773348923200854310916) (lf 119852807585820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16443482325) (lf 122610311299164) (lf 16443482325) (lf 16443482325)) (node (lf 17249018041) (lf 90166933356580) (lf 17249018041) (lf 17249018041)) (lf 1116971880478433296))) (node (node (node (lf 13624500363) (lf 1135014320159031342) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 1117024657037197356) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1892581) (lf 7453151215494289850380) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 120953259130928) (lf 17248952513) (lf 17248952513))) (node (node (lf 46731190542357) (lf 1116971880478375952) (lf 46731190542357) (lf 46731190542357)) (node (lf 2064570) (lf 14966784008) (lf 2064570) (lf 2064570)) (node (lf 7315742765) (lf 1098955282677547020) (lf 7315742765) (lf 7315742765)) (node (lf 3408183) (lf 8117513259410799607882) (lf 3408183) (lf 3408183))) (node (node (lf 10478164982626875817996) (lf 1080947480969183256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16040714383) (lf 1004423674591936554) (lf 16040714383) (lf 16040714383)) (node (lf 8121131109) (lf 81370840334356) (lf 8121131109) (lf 8121131109)) (lf 3309929)) (node (node (lf 1360036) (lf 954863182198259740) (lf 1360036) (lf 1360036)) (node (lf 2040023) (lf 1062926485121237000) (lf 2040023) (lf 2040023)) (node (lf 16846250203) (lf 91264028901414) (lf 16846250203) (lf 16846250203)) (lf 878307490654584856))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963859940656201752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747488267) (lf 1080966172666970140) (lf 32438747488267) (lf 32438747488267)) (node (lf 2039961) (lf 101165002031112) (lf 2039961) (lf 2039961)) (node (lf 68727732019293) (lf 945847186716393510) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 24740957921293) (lf 1116999922186387510) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620322978) (lf 8855256906177794457646) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925351) (lf 9002677717688710758412) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1099008059235991600) (lf 3219847) (lf 3219847))) (node (node (lf 5704491029) (lf 864770297587662864) (lf 5704491029) (lf 5704491029)) (node (lf 516143) (lf 122610311200776) (lf 516143) (lf 516143)) (node (lf 8389500973) (lf 8117513225325939146764) (lf 8389500973) (lf 8389500973)) (node (lf 3359035) (lf 1062960569982451786) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 7084333434206809341976) (lf 270351) (lf 270351)) (node (lf 1974417) (lf 14965833776) (lf 1974417) (lf 1974417)) (node (lf 136905641320661) (lf 8117477200926966628372) (lf 136905641320661) (lf 136905641320661)) (lf 3457393))) (node (node (node (lf 872488965) (lf 113262784528412) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 1135039055815114780) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956933029675210) (lf 1098969576328445960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 8707664936990316838954) (lf 17249050845) (lf 17249050845))) (node (node (lf 5301723147) (lf 1116998271643877440) (lf 5301723147) (lf 5301723147)) (node (lf 11437512784544503480342) (lf 9298113871936450363438) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7315693605) (lf 8707610877302113878028) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 1062947375842918450) (lf 3424537) (lf 3424537))) (node (node (lf 5838921751) (lf 7600878292670588829712) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 122604942589964) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 738671709728833556) (lf 16175194347) (lf 16175194347)) (lf 3260741)) (node (node (lf 1564815) (lf 7822284261949826400280) (lf 1564815) (lf 1564815)) (node (lf 120410819158163) (lf 14966784070) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 765702101304426532) (lf 8121147447) (lf 8121147447)) (lf 3506557))) (node (node (node (lf 1543577607) (lf 107215269134380) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 1116992771199516716) (lf 131403384971407) (lf 131403384971407)) (node (lf 761885) (lf 1098976173398310920) (lf 761885) (lf 761885)) (node (lf 2105567) (lf 97863514603568) (lf 2105567) (lf 2105567))) (node (node (lf 10035172900632860393480) (lf 1117024659922944112) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136902151184567) (lf 9150666026733141884986) (lf 136902151184567) (lf 136902151184567)) (node (lf 135255904018598) (lf 945832893065068556) (lf 135255904018598) (lf 135255904018598)) (node (lf 3326245) (lf 1062970470687408220) (lf 3326245) (lf 3326245))) (node (node (lf 1261025489527668744) (lf 8043735258429244735504) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 58829979639883) (lf 1099000914557960212) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242088) (lf 801722100888240148) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162451)) (node (node (lf 12953329809) (lf 9298140881439586730008) (lf 12953329809) (lf 12953329809)) (node (lf 51132995510293) (lf 122610311200838) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515496) (lf 801730898323456036) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 878301992559493136))) (node (node (node (lf 2885902347) (lf 837765199141748782) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446929) (lf 1135020364117164076) (lf 62126769446929) (lf 62126769446929)) (node (lf 23623368796) (lf 1062970465587003400) (lf 23623368796) (lf 23623368796)) (node (lf 8658034801) (lf 134148203774000) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013723795) (lf 9150269686876188377104) (lf 12013723795) (lf 12013723795)) (node (lf 16845856947) (lf 9298239993616737894484) (lf 16845856947) (lf 16845856947)) (node (lf 15906726059) (lf 1062950676525318156) (lf 15906726059) (lf 15906726059)) (node (lf 3178801) (lf 120953259130948) (lf 3178801) (lf 3178801))) (node (node (lf 12550627475) (lf 1080947480969052184) (lf 12550627475) (lf 12550627475)) (node (lf 7315431437) (lf 122606687141926) (lf 7315431437) (lf 7315431437)) (node (lf 16443662515) (lf 101165002440724) (lf 16443662515) (lf 16443662515)) (lf 3490145)) (node (node (lf 10847144912192639614982) (lf 837765192095219740) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1761367) (lf 1099008066416705644) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1098968476817080356) (lf 8389615707) (lf 8389615707)) (lf 83565232750616)))) (node (node (node (node (lf 1335429) (lf 1080971123154092056) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 1080969471201902620) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033349713947) (lf 81370839941128) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619420) (lf 9002956955159259398182) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3020136461) (lf 963877535123947578) (lf 3020136461) (lf 3020136461)) (node (lf 3422855189) (lf 8855274920576303972398) (lf 3422855189) (lf 3422855189)) (node (lf 1925315) (lf 828752500785184780) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 909824986230325298) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 981863889644126224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564847) (lf 1004384090159480844) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 9003001976861882023948) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 1098993765584797778) (lf 3506491) (lf 3506491))) (node (node (lf 10551816850932691550222) (lf 8855220865286147522584) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 63227757764691) (lf 122610311200816) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641205973) (lf 8117513229723985657876) (lf 136905641205973) (lf 136905641205973)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 131954482479132) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 864786790262095916) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956382669815962) (lf 990885382684229640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980484317) (lf 909820588183814186) (lf 16980484317) (lf 16980484317))) (node (node (lf 9731956871) (lf 963883583041880142) (lf 9731956871) (lf 9731956871)) (node (lf 101717107859607) (lf 9150666020136072118318) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443613413) (lf 828755799320117260) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 111063023042628) (lf 3440925) (lf 3440925))) (node (node (lf 14429642899) (lf 9150404794865009737744) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 1004396185324437524) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 747678906567671828) (lf 16040943823) (lf 16040943823)) (lf 3211591)) (node (node (lf 2214830105) (lf 9298023787849274884120) (lf 2214830105) (lf 2214830105)) (node (lf 8043744303020015894674) (lf 14966784104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 9002776810074652622884) (lf 16712130775) (lf 16712130775)) (lf 3408255))) (node (node (node (lf 11208351879) (lf 117660831105068) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 1080966172666970156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718556701) (lf 134152767569928) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 12348604464) (lf 2056415) (lf 2056415))) (node (node (lf 10035244966473436856328) (lf 1135043458626453624) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16711688377) (lf 8043735284817523802176) (lf 16711688377) (lf 16711688377)) (node (lf 1621357445551800420) (lf 1098955282677366796) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326247) (lf 1099008063799459948) (lf 3326247) (lf 3326247))) (node (node (lf 101715631349909) (lf 8855401004873196158992) (lf 101715631349909) (lf 101715631349909)) (node (lf 981897982089117834) (lf 122606552907812) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132188991536) (lf 909808493555744788) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3359063)) (node (node (lf 352291) (lf 95660598984732) (lf 352291) (lf 352291)) (node (lf 12544308438262509764628) (lf 111063493050442) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693423836756607080) (lf 9002812838871671652388) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 864770297789153296))) (node (node (node (lf 10403029131) (lf 864786790463569966) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333678096) (lf 1135023662652096556) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 23623368736) (lf 1099008059235991560) (lf 23623368736) (lf 23623368736)) (node (lf 8657969217) (lf 990902974870536240) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161436819) (lf 819734300642738192) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 14965850175) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846250155) (lf 990868890010025996) (lf 16846250155) (lf 16846250155)) (node (lf 3326257) (lf 134148204068932) (lf 3326257) (lf 3326257))) (node (node (lf 14698373275) (lf 819738698689380376) (lf 14698373275) (lf 14698373275)) (node (lf 1495254456089477132) (lf 122606687420454) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16846315699) (lf 101165002719252) (lf 16846315699) (lf 16846315699)) (lf 3195235)) (node (node (lf 12282290311) (lf 981880382318559260) (lf 12282290311) (lf 12282290311)) (node (lf 16577650899) (lf 76969035268104) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 8117513238520078680100) (lf 8255135803) (lf 8255135803)) (lf 89620398571544)))) (node (node (node (node (lf 1597575) (lf 10939105308) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 1080980466318344220) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12765696388745191309338) (lf 90163174998024) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599029) (lf 93463052156970) (lf 16980599029) (lf 16980599029))) (node (node (lf 9664831626) (lf 1135014320964337722) (lf 9664831626) (lf 9664831626)) (node (lf 169328146415636) (lf 8855301942174068244526) (lf 169328146415636) (lf 169328146415636)) (node (lf 8929278100447367282850) (lf 8117306059743079727116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 1098976173398458418) (lf 3326217) (lf 3326217))) (node (node (lf 116558434312324) (lf 6715398548333900709904) (lf 116558434312324) (lf 116558434312324)) (node (lf 11806492703664705503264) (lf 122604942131212) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 138554371817700) (lf 6125057704176870785044) (lf 138554371817700) (lf 138554371817700)) (lf 3408193)) (node (node (lf 1564833) (lf 7084369463003828371480) (lf 1564833) (lf 1564833)) (node (lf 63228026216531) (lf 122607895986226) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863572) (lf 8707854076080038838292) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 107214061027372) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060971) (lf 1116988373152940076) (lf 61026184060971) (lf 61026184060971)) (node (lf 6241869853) (lf 12348424200) (lf 6241869853) (lf 6241869853)) (node (lf 1056879) (lf 9003001993354556440618) (lf 1056879) (lf 1056879))) (node (node (lf 11745222791) (lf 1117009268907638868) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 7896071254737473241142) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892455) (lf 765688909446594572) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 129754720993348) (lf 3359007) (lf 3359007))) (node (node (lf 7896026202252887867526) (lf 9297996761853464100880) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 56630687948871) (lf 122605479165972) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040714415) (lf 765693303735009300) (lf 16040714415) (lf 16040714415)) (lf 3391821)) (node (node (lf 2214797329) (lf 9298086838244058185752) (lf 2214797329) (lf 2214797329)) (node (lf 1744981) (lf 122609103093828) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 90164651491364) (lf 16577781975) (lf 16577781975)) (lf 734170311808974864))) (node (node (node (lf 1188959098322862084) (lf 131948912074796) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941189365777) (lf 954868679756480556) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832845012) (lf 6979878920) (lf 14832845012) (lf 14832845012)) (node (lf 1958111) (lf 129754720993328) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 6715299469142098378768) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 8855401031261475225664) (lf 1531963) (lf 1531963)) (node (lf 1925227) (lf 801717706465624076) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 134148203790404) (lf 3326251) (lf 3326251))) (node (node (lf 828750302635278484) (lf 9298275985030361579536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6241738821) (lf 1004423674189283364) (lf 6241738821) (lf 6241738821)) (node (lf 1990771) (lf 1062930883168043028) (lf 1990771) (lf 1990771)) (lf 3359067)) (node (node (lf 1400995) (lf 113254932512796) (lf 1400995) (lf 1400995)) (node (lf 134705007206611) (lf 1004423677276291154) (lf 134705007206611) (lf 134705007206611)) (node (lf 17249018101) (lf 909817289648930852) (lf 17249018101) (lf 17249018101)) (lf 981891930814890000))) (node (node (node (lf 13624270987) (lf 1116988376039227438) (lf 13624270987) (lf 13624270987)) (node (lf 7717969971) (lf 1080983764853276716) (lf 7717969971) (lf 7717969971)) (node (lf 843843) (lf 6567707499954620760076) (lf 843843) (lf 843843)) (node (lf 17249050817) (lf 990907372917112880) (lf 17249050817) (lf 17249050817))) (node (node (lf 46730922074131) (lf 954842291477118992) (lf 46730922074131) (lf 46730922074131)) (node (lf 1573050) (lf 122606686879752) (lf 1573050) (lf 1573050)) (node (lf 62129722712109) (lf 945832893065248780) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424565) (lf 1062964968028782662) (lf 3424565) (lf 3424565))) (node (node (lf 10477894764999764770828) (lf 954846689523761176) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1504262753983447054) (lf 122606955561002) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8121131123) (lf 909808493555908628) (lf 8121131123) (lf 8121131123)) (lf 3178857)) (node (node (lf 12416508069) (lf 837769590141796380) (lf 12416508069) (lf 12416508069)) (node (lf 1761493) (lf 909804095508938760) (lf 1761493) (lf 1761493)) (node (lf 16980598971) (lf 1062939679261524004) (lf 16980598971) (lf 16980598971)) (lf 783715955561054232)))) (node (node (node (node (lf 1335443) (lf 107214061027356) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1080983764853276700) (lf 26941055131661) (lf 26941055131661)) (node (lf 138003542139083) (lf 990882084149297160) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719085) (lf 1062942977795948586) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1140973579) (lf 981891934036115520) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 7896161322331974303790) (lf 1499191) (lf 1499191)) (node (lf 7047258181) (lf 747674507178983436) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 9002920932959310135346) (lf 3522833) (lf 3522833))) (node (node (lf 5838675991) (lf 8855220860888101011472) (lf 5838675991) (lf 5838675991)) (node (lf 17248559265) (lf 122604942311436) (lf 17248559265) (lf 17248559265)) (node (lf 7584211047) (lf 738671707447132180) (lf 7584211047) (lf 7584211047)) (lf 3547567)) (node (node (lf 1564827) (lf 7822257240352062128152) (lf 1564827) (lf 1564827)) (node (lf 102158438020455122562727954) (lf 122607492726834) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 9003074038853966594068) (lf 2023543) (lf 2023543)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 107214866432044) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 954863182198259756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 761941) (lf 134148203610120) (lf 761941) (lf 761941)) (node (lf 14093889000144529899582) (lf 97861098684464) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 26939175854093) (lf 1135024766928781398) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651826838) (lf 8855392018564662329398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 101164465389580) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 111063023288394) (lf 3178789) (lf 3178789))) (node (node (lf 10330320810210796666888) (lf 8043645186436697161744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1663051) (lf 1004423673115541524) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 7453250299084138692628) (lf 70926084186217) (lf 70926084186217)) (lf 3440975)) (node (node (lf 270353) (lf 9298113859841822457880) (lf 270353) (lf 270353)) (node (lf 64327135158341) (lf 129757338239044) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 1062939679261065252) (lf 2039929) (lf 2039929)) (lf 89619861700624))) (node (node (node (lf 1138699) (lf 138546786959395) (lf 1138699) (lf 1138699)) (node (lf 62125695688721) (lf 1116998268757737516) (lf 62125695688721) (lf 62125695688721)) (node (lf 16913244372) (lf 111057654333448) (lf 16913244372) (lf 16913244372)) (node (lf 8658067577) (lf 115454224400432) (lf 8658067577) (lf 8658067577))) (node (node (lf 10134659219) (lf 7822104113566684741648) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 9298239982621621616704) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181262891) (lf 909828289194442764) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 1098989367538040900) (lf 3359023) (lf 3359023))) (node (node (lf 3959660571) (lf 837753097467166744) (lf 3959660571) (lf 3959660571)) (node (lf 6241738765) (lf 1004396186532397094) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 801722102230433812) (lf 7718199347) (lf 7718199347)) (lf 3375457)) (node (node (lf 15369281669) (lf 131948911886364) (lf 15369281669) (lf 15369281669)) (node (lf 14832803989) (lf 1062972122370768988) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410315284664) (lf 1062939679261229092) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1116982327450206224))) (node (node (node (lf 1155085) (lf 878304194132918326) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 1135039055815114796) (lf 102816619585683) (lf 102816619585683)) (node (lf 1925349) (lf 7748299120674179547148) (lf 1925349) (lf 1925349)) (node (lf 1157563659344281792) (lf 1062970465587003440) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1677893637) (lf 1134986279256293392) (lf 1677893637) (lf 1677893637)) (node (lf 2064576) (lf 14965833736) (lf 2064576) (lf 2064576)) (node (lf 7584194661) (lf 8117477196528920117260) (lf 7584194661) (lf 7584194661)) (node (lf 3424567) (lf 945866979402203210) (lf 3424567) (lf 3424567))) (node (node (lf 10478164980977407000588) (lf 1116976278525018136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1071978770998050958) (lf 1062972119015325738) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121131093) (lf 1062930883168206868) (lf 8121131093) (lf 8121131093)) (lf 3342697)) (node (node (lf 1507494) (lf 981884780365135900) (lf 1507494) (lf 1507494)) (node (lf 1761433) (lf 1098955282677071880) (lf 1761433) (lf 1761433)) (node (lf 16846250171) (lf 990883183661023270) (lf 16846250171) (lf 16846250171)) (lf 954846689523687448))))) (node (node (node (node (node (lf 1106053) (lf 963877532842246168) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622626) (lf 1116994970222805020) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 136353804877976) (lf 81368424022024) (lf 136353804877976) (lf 136353804877976)) (node (lf 68727329366109) (lf 990883183661187110) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946296333) (lf 1135014320695902262) (lf 1946296333) (lf 1946296333)) (node (lf 1089971177395601554) (lf 9150404811357684154414) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990887) (lf 6272631652368769122316) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1062950679075455026) (lf 3285391) (lf 3285391))) (node (node (lf 83418980732527781374738436) (lf 927820693310373904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581247) (lf 14966128648) (lf 1581247) (lf 1581247)) (node (lf 110016824881924623630630956) (lf 9002956940865608237068) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 1098989367538286666) (lf 3391803) (lf 3391803))) (node (node (lf 221207) (lf 7600842268271616311320) (lf 221207) (lf 221207)) (node (lf 16107815056) (lf 14965850160) (lf 16107815056) (lf 16107815056)) (node (lf 139104664576213) (lf 909808495569223700) (lf 139104664576213) (lf 139104664576213)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 116561319460892) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1135043453861691420) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191345281055680184474) (lf 93461709930504) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 9002812842170206535722) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301723143) (lf 1116998268757762112) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957927) (lf 9150548926545760272430) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564549) (lf 9002758782482003574796) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 1098976173398753330) (lf 3490073) (lf 3490073))) (node (node (lf 10268893331) (lf 7822239221555506102288) (lf 10268893331) (lf 10268893331)) (node (lf 614467) (lf 1062972117002059788) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 8707601874500905631764) (lf 16175194343) (lf 16175194343)) (lf 3293509)) (node (node (lf 1826959) (lf 7896071238244798824472) (lf 1826959) (lf 1826959)) (node (lf 133605361377491) (lf 122609103994954) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 8117333094534983532580) (lf 7986667575) (lf 7986667575)) (lf 3539325))) (node (node (node (lf 2617319431) (lf 113262784528428) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 1135007169977434156) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389369885) (lf 12348588040) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 1062947375842476080) (lf 2105535) (lf 2105535))) (node (node (lf 10035244958226898321416) (lf 1117024662070427760) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12416639129) (lf 7822347334334842257472) (lf 12416639129) (lf 12416639129)) (node (lf 66528037642343) (lf 990868890009862156) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 1098999267706437724) (lf 3162407) (lf 3162407))) (node (node (lf 101715094462613) (lf 8855391997673941401616) (lf 101715094462613) (lf 101715094462613)) (node (lf 58829174300683) (lf 1004393987374891044) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577312605488510992432) (lf 101165002260500) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3277139)) (node (node (lf 105563922038928) (lf 9150666008041444212760) (lf 105563922038928) (lf 105563922038928)) (node (lf 64327672045589) (lf 129757338239046) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623476) (lf 8117369123332002562084) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 878304191582781456))) (node (node (node (lf 5033385995) (lf 878304193596047406) (lf 5033385995) (lf 5033385995)) (node (lf 11215908654132681342992) (lf 981901273039798316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 23623073824) (lf 1098999263142838280) (lf 23623073824) (lf 23623073824)) (node (lf 1056889) (lf 115454224416816) (lf 1056889) (lf 1056889))) (node (node (lf 14161207443) (lf 9297843639466133225488) (lf 14161207443) (lf 14161207443)) (node (lf 12550758555) (lf 9298239996915272777818) (lf 12550758555) (lf 12550758555)) (node (lf 16040943819) (lf 1098979473544347660) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 1062970465587003460) (lf 3211569) (lf 3211569))) (node (node (lf 14698111123) (lf 1116976278524887064) (lf 14698111123) (lf 14698111123)) (node (lf 7315628045) (lf 1004413778718703654) (lf 7315628045) (lf 7315628045)) (node (lf 16577880275) (lf 909828289731313684) (lf 16577880275) (lf 16577880275)) (lf 3514795)) (node (node (lf 12282355879) (lf 864786790262095900) (lf 12282355879) (lf 12282355879)) (node (lf 65426781003847) (lf 666609712007053320) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 8117477209723059650596) (lf 8389615675) (lf 8389615675)) (lf 83567380234264)))) (node (node (node (node (lf 1597573) (lf 1116999920173121560) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 1116998268757737500) (lf 129205167055019) (lf 129205167055019)) (node (lf 67626072694811) (lf 1062930883167813640) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227553884) (lf 1062940778773151782) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 79174300680324) (lf 981891933633462330) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852154917) (lf 9150422825756193669166) (lf 7852154917) (lf 7852154917)) (node (lf 1925283) (lf 738667309266403340) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 945853783786160178) (lf 3178761) (lf 3178761))) (node (node (lf 116558434312338) (lf 1080943082922672144) (lf 116558434312338) (lf 116558434312338)) (node (lf 1581121) (lf 1004392886252634124) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 1062926485121990668) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522875) (lf 1098999263142936668) (lf 3522875) (lf 3522875))) (node (node (lf 1319067) (lf 9150368770466037219352) (lf 1319067) (lf 1319067)) (node (lf 47834460741651) (lf 14966128688) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104664461525) (lf 945837292588253204) (lf 139104664461525) (lf 139104664461525)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 136352529055772) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 954858784151683116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1810525) (lf 93465468026888) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 990885382684442666) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745239183) (lf 1080977173353726030) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669479) (lf 9298239972726016966702) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906676901) (lf 765688907030675468) (lf 15906676901) (lf 15906676901)) (node (lf 3473693) (lf 115461069619268) (lf 3473693) (lf 3473693))) (node (node (lf 12282159239) (lf 7084387473004291375120) (lf 12282159239) (lf 12282159239)) (node (lf 6778691653) (lf 122605479002132) (lf 6778691653) (lf 6778691653)) (node (lf 16040943791) (lf 7748380189865518874644) (lf 16040943791) (lf 16040943791)) (lf 3293511)) (node (node (lf 2214830097) (lf 7822347312344609701912) (lf 2214830097) (lf 2214830097)) (node (lf 8929188018558074372242) (lf 129757338861676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 801730896981262372) (lf 16712130743) (lf 16712130743)) (lf 3441023))) (node (node (node (lf 11208417415) (lf 119859854393388) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1116994970222805036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389369885) (lf 111055641018376) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 111063023042608) (lf 2023663) (lf 2023663))) (node (node (lf 9731956877) (lf 684626310076760080) (lf 9731956877) (lf 9731956877)) (node (lf 136902151184537) (lf 8855392024062220468288) (lf 136902151184537) (lf 136902151184537)) (node (lf 1621361843598311524) (lf 828760197366693900) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162411) (lf 115454224416836) (lf 3162411) (lf 3162411))) (node (node (lf 10805780629) (lf 8855419019271705673744) (lf 10805780629) (lf 10805780629)) (node (lf 1053955576127045770) (lf 122606552924196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194349) (lf 945837291111579668) (lf 16175194349) (lf 16175194349)) (lf 3424599)) (node (node (lf 417827) (lf 100059182366748) (lf 417827) (lf 417827)) (node (lf 14832804051) (lf 122609103339594) (lf 14832804051) (lf 14832804051)) (node (lf 16712130805) (lf 101166076461092) (lf 16712130805) (lf 16712130805)) (lf 878307490117713936))) (node (node (node (lf 11476770955) (lf 878307492130979886) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161333661712) (lf 1080981565829988396) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 843877) (lf 6051198665889813790732) (lf 843877) (lf 843877)) (node (lf 1056833) (lf 111057654333488) (lf 1056833) (lf 1056833))) (node (node (lf 7748434236364146507923) (lf 837748699420655632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 122604941836296) (lf 138001260044443) (lf 138001260044443)) (node (lf 15772246187) (lf 76972793823244) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 1099008059235991620) (lf 3277107) (lf 3277107))) (node (node (lf 981886983751221386) (lf 837753097467297816) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1695823) (lf 1062972118746890278) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 1062950677062189076) (lf 16309182643) (lf 16309182643)) (lf 3260771)) (node (node (lf 15503646887) (lf 1080959575597105180) (lf 15503646887) (lf 15503646887)) (node (lf 14430134423) (lf 801717702841434120) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 990882084955062308) (lf 16980599027) (lf 16980599027)) (lf 83567380365336)))) (node (node (node (node (lf 1204363) (lf 4496654364) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 1117009263874179100) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733439179) (lf 801730896981164040) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 93463186374698) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9463480452) (lf 927848738507571264) (lf 9463480452) (lf 9463480452)) (node (lf 169332575715364) (lf 9150449847353957941294) (lf 169332575715364) (lf 169332575715364)) (node (lf 1876069) (lf 738667311682322444) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 990889780730970162) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 6862972500923845558288) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705503264) (lf 1004400582834143244) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 138554573168868) (lf 6272631656766815633428) (lf 138554573168868) (lf 138554573168868)) (lf 3440961)) (node (node (lf 1826977) (lf 7822239225953552613400) (lf 1826977) (lf 1826977)) (node (lf 63227757748243) (lf 122607492431922) (lf 63227757748243) (lf 63227757748243)) (node (lf 1117027414004498644) (lf 9003001981259928535060) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3506553))) (node (node (node (lf 4630814725) (lf 107214597963820) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 1135002771930857516) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241869909) (lf 4563795976) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 1062942977796407338) (lf 1007735) (lf 1007735))) (node (node (lf 13892968591) (lf 1135023667417153620) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 8855301946572114755638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449944167) (lf 8707628891700623392780) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 134152767569988) (lf 3440927) (lf 3440927))) (node (node (lf 1253401) (lf 7600923328666862616592) (lf 1253401) (lf 1253401)) (node (lf 47834057990151) (lf 122605479182356) (lf 47834057990151) (lf 47834057990151)) (node (lf 8855513644349823500462) (lf 6567806583544469602324) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457357)) (node (node (lf 4362346521) (lf 7896161310237346398232) (lf 4362346521) (lf 4362346521)) (node (lf 51132995625029) (lf 122609640030276) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 909817289648767012) (lf 16577781943) (lf 16577781943)) (lf 878285499884830736))) (node (node (node (lf 1188963496369373188) (lf 131954482479148) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62125695688749) (lf 963875879145439276) (lf 62125695688749) (lf 62125695688749)) (node (lf 138553297944788) (lf 129749620391944) (lf 138553297944788) (lf 138553297944788)) (node (lf 1958079) (lf 134152767569968) (lf 1958079) (lf 1958079))) (node (node (lf 3422724115) (lf 6862873421732043227152) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 9150548936441364922432) (lf 67623924949035) (lf 67623924949035)) (node (lf 8255283307) (lf 9002812825677532119052) (lf 8255283307) (lf 8255283307)) (node (lf 3391789) (lf 990902974870536260) (lf 3391789) (lf 3391789))) (node (node (lf 1269787) (lf 83565836730392) (lf 1269787) (lf 1269787)) (node (lf 7315480645) (lf 122606553202724) (lf 7315480645) (lf 7315480645)) (node (lf 7852679251) (lf 1098959680723877908) (lf 7852679251) (lf 7852679251)) (lf 3391835)) (node (node (lf 1466531) (lf 116553870049308) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 1062972121699680338) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956283577) (lf 945846087204765732) (lf 141303956283577) (lf 141303956283577)) (lf 1080953530431176720))) (node (node (node (lf 11476885643) (lf 1116999921649516590) (lf 11476885643) (lf 11476885643)) (node (lf 7717937171) (lf 1117012562409111596) (lf 7717937171) (lf 7717937171)) (node (lf 843811) (lf 828743704692031500) (lf 843811) (lf 843811)) (node (lf 17249018097) (lf 1062964968028782640) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946329107) (lf 981863889643995152) (lf 1946329107) (lf 1946329107)) (node (lf 16913006778) (lf 14965669896) (lf 16913006778) (lf 16913006778)) (node (lf 8389501035) (lf 990868890010042380) (lf 8389501035) (lf 8389501035)) (node (lf 3506485) (lf 1098999263142838342) (lf 3506485) (lf 3506485))) (node (node (lf 85837127537679366701088780) (lf 963853888912719896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16040714443) (lf 122606955577386) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867093) (lf 945837291111743508) (lf 68727597867093) (lf 68727597867093)) (lf 3211625)) (node (node (lf 12349391012) (lf 864791188308672540) (lf 12349391012) (lf 12349391012)) (node (lf 16711868629) (lf 990868890009567240) (lf 16711868629) (lf 16711868629)) (node (lf 16846315739) (lf 1098968476817358884) (lf 16846315739) (lf 16846315739)) (lf 783709902542848024)))) (node (node (node (node (lf 1597587) (lf 107214597963804) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 1117012562409111580) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510733373595) (lf 1062939679260966920) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050869) (lf 1098971775351783466) (lf 17249050869) (lf 17249050869))) (node (node (lf 1140973575) (lf 1080969474624847936) (lf 1140973575) (lf 1140973575)) (node (lf 11437260579116744491030) (lf 8043735274921919152174) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7047258149) (lf 6567788564747913576460) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 990889781536456754) (lf 3326229) (lf 3326229))) (node (node (lf 3691175955) (lf 9150368766067990708240) (lf 3691175955) (lf 3691175955)) (node (lf 1153027620231119008) (lf 1004413776973873164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211023) (lf 7453223277486374420500) (lf 7584211023) (lf 7584211023)) (lf 3178821)) (node (node (lf 1826971) (lf 8855274908481676066840) (lf 1826971) (lf 1826971)) (node (lf 120410953392339) (lf 1062972119552196658) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 765702099828031524) (lf 8121147507) (lf 8121147507)) (lf 3391869))) (node (node (node (lf 90169886736517) (lf 105557411594275) (lf 90169886736517) (lf 90169886736517)) (node (lf 91277957943849737030778894) (lf 963870381587218476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8389369941) (lf 97861098684424) (lf 8389369941) (lf 8389369941)) (node (lf 2105595) (lf 97861232902192) (lf 2105595) (lf 2105595))) (node (node (lf 26939175854089) (lf 1080983770423492698) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653868811560468630) (lf 9150666024534118629430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 76970377740300) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1062960575082758218) (lf 3195173) (lf 3195173))) (node (node (lf 10330320810210796666888) (lf 8855301925681393827856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 6107553867) (lf 122605479460884) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695729) (lf 8117333085738890510356) (lf 62129722695729) (lf 62129722695729)) (lf 3457359)) (node (node (lf 532513) (lf 8855401009271242670104) (lf 532513) (lf 532513)) (node (lf 46734814781461) (lf 134155384815684) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 1098968476816900132) (lf 66528440393833) (lf 66528440393833)) (lf 107212047745040))) (node (node (node (lf 2885787659) (lf 138546787147820) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605713) (lf 1135012667535654956) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827035) (lf 1062960569982205960) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 120952453627952) (lf 8658067569) (lf 8658067569))) (node (node (lf 10403094675) (lf 7895891089861657165840) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 9298276011418640646208) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040960235) (lf 945857086213472268) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 990907372917112900) (lf 3408175) (lf 3408175))) (node (node (lf 6107144219) (lf 864774695634042904) (lf 6107144219) (lf 6107144219)) (node (lf 7315480589) (lf 1004400584578973734) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 801722104512135188) (lf 16577896691) (lf 16577896691)) (lf 3408225)) (node (node (lf 125355399856260) (lf 136347495268380) (lf 125355399856260) (lf 125355399856260)) (node (lf 16443416725) (lf 1099000919389798492) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 1098968476817063972) (lf 2056315) (lf 2056315)) (lf 1116971880478695440))) (node (node (node (lf 24740152582155) (lf 878307492667850806) (lf 24740152582155) (lf 24740152582155)) (node (lf 133603213631667) (lf 1135043453861691436) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990885) (lf 8117234002149041668108) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1098999263142838320) (lf 3162371) (lf 3162371))) (node (node (lf 46730922074117) (lf 783705503087034384) (lf 46730922074117) (lf 46730922074117)) (node (lf 532543) (lf 14965850120) (lf 532543) (lf 532543)) (node (lf 8389533805) (lf 909804097522712588) (lf 8389533805) (lf 8389533805)) (node (lf 3473719) (lf 990902975675990090) (lf 3473719) (lf 3473719))) (node (node (lf 10478164982626875768844) (lf 1134990677302935576) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1974479) (lf 1099000916034355242) (lf 1974479) (lf 1974479)) (node (lf 8389566565) (lf 1098959680724041748) (lf 8389566565) (lf 8389566565)) (lf 3178861)) (node (node (lf 1507492) (lf 1080963973643681820) (lf 1507492) (lf 1507492)) (node (lf 2040021) (lf 738671705165299720) (lf 2040021) (lf 2040021)) (node (lf 16846119099) (lf 1062940778772693030) (lf 16846119099) (lf 16846119099)) (lf 954852741401444376))))) (node (node (node (node (node (lf 1138821) (lf 981891931351760920) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 954868679756480540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133398278219) (lf 945837291111350280) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 1098969576328691750) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3020038157) (lf 878307492936286266) (lf 3020038157) (lf 3020038157)) (node (lf 1089973376418857106) (lf 9297978763947629002798) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892547) (lf 738667307924226060) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1098979476094484530) (lf 3293443) (lf 3293443))) (node (node (lf 117108257235077) (lf 954842291477250064) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564859) (lf 129757338238984) (lf 1564859) (lf 1564859)) (node (lf 139104396091627) (lf 990868890815528972) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440955) (lf 9003074068540780544074) (lf 3440955) (lf 3440955))) (node (node (lf 221199) (lf 7822203197156533583896) (lf 221199) (lf 221199)) (node (lf 1728595) (lf 122609103093808) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 8707773011286746021908) (lf 139104933028069) (lf 139104933028069)) (lf 3506545))) (node (node (node (lf 2483101701) (lf 117660831105052) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 819750793317302316) (lf 59926672416805) (lf 59926672416805)) (node (lf 9224371956933029675162) (lf 93463186325512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549869) (lf 101166478819370) (lf 16980549869) (lf 16980549869))) (node (node (lf 5301985295) (lf 1116999922857476160) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 9150566940944269787182) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852564517) (lf 765688905688498188) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 9003074055346641010738) (lf 3375389) (lf 3375389))) (node (node (lf 10268893319) (lf 7896026197850478526480) (lf 10268893319) (lf 10268893319)) (node (lf 680003) (lf 1099000914021089292) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 9002749779680795328532) (lf 16175194319) (lf 16175194319)) (lf 3342661)) (node (node (lf 8191210140627507527822) (lf 8855301930079440338968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092909203) (lf 122609640865874) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 765702103586127908) (lf 16712130803) (lf 16712130803)) (lf 3359103))) (node (node (node (lf 4764803079) (lf 116559171977260) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 954865381221548076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8389369941) (lf 12348882952) (lf 8389369941) (lf 8389369941)) (node (lf 2056439) (lf 1098976173398310960) (lf 2056439) (lf 2056439))) (node (node (lf 10035244966473436872716) (lf 1135039055815114787) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16711622839) (lf 9150512907644345892928) (lf 16711622839) (lf 16711622839)) (node (lf 66528037642341) (lf 76972793659404) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 129754720993384) (lf 3227943) (lf 3227943))) (node (node (lf 10268893333) (lf 9150539902853831098384) (lf 10268893333) (lf 10268893333)) (node (lf 58829979607051) (lf 1004400584444756004) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323242032) (lf 81368424251412) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3391829)) (node (node (lf 303139) (lf 9298239960631389061144) (lf 303139) (lf 303139)) (node (lf 64327135043605) (lf 134155384815686) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583272) (lf 801730900605157412) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 864770297587589136))) (node (node (node (lf 5033517067) (lf 864786790262095907) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835161333678124) (lf 1080980466318344236) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 193522637176864) (lf 129749620686856) (lf 193522637176864) (lf 193522637176864)) (node (lf 8658034753) (lf 129749620408368) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013756563) (lf 79167790219280) (lf 12013756563) (lf 12013756563)) (node (lf 16845856939) (lf 9298276037806919712880) (lf 16845856939) (lf 16845856939)) (node (lf 16040943787) (lf 909804095509397516) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 1098999263142838340) (lf 3244337) (lf 3244337))) (node (node (lf 12550627467) (lf 1134990677302804504) (lf 12550627467) (lf 12550627467)) (node (lf 1495245658788495372) (lf 1004418176765280294) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16577880243) (lf 945857086750343188) (lf 16577880243) (lf 16577880243)) (lf 3539297)) (node (node (lf 11745419399) (lf 927837185984806940) (lf 11745419399) (lf 11745419399)) (node (lf 1540295949585891350) (lf 738667307118723080) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8255332411) (lf 909817291662245924) (lf 8255332411) (lf 8255332411)) (lf 107212584484888)))) (node (node (node (node (lf 1138823) (lf 1135014318682636312) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 963886874261880860) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 67626072629275) (lf 1098959680723648520) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025498824900700) (lf 9003074048749571244070) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 79174300680324) (lf 1080971125435793466) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852154901) (lf 7600923345159537033262) (lf 7852154901) (lf 7852154901)) (node (lf 1990851) (lf 738667309400621068) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 97863514751026) (lf 3211529) (lf 3211529))) (node (node (lf 954846693886673028) (lf 1116971880478507024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1441187619047604256) (lf 1004393985764278284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131957302051044) (lf 1098955282677825548) (lf 131957302051044) (lf 131957302051044)) (node (lf 3350935) (lf 9003074078436385194076) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 9297942723055982067736) (lf 1319063) (lf 1319063)) (node (lf 63228026200147) (lf 129757338239024) (lf 63228026200147) (lf 63228026200147)) (node (lf 9298276040563618513108) (lf 9002956945263654748180) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 138551552344092) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 963865983540641836) (lf 1433647) (lf 1433647)) (node (lf 761947) (lf 1062942977795899400) (lf 761947) (lf 761947)) (node (lf 1056891) (lf 93465468239914) (lf 1056891) (lf 1056891))) (node (node (lf 13892722831) (lf 1117005970372755534) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 9298276001523035996206) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443547813) (lf 7453250294686092181516) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 120958627840068) (lf 3490077) (lf 3490077))) (node (node (lf 14429642887) (lf 8855274904083629555728) (lf 14429642887) (lf 14429642887)) (node (lf 5704818693) (lf 1004400583371014164) (lf 5704818693) (lf 5704818693)) (node (lf 16040911055) (lf 8707610881700160389140) (lf 16040911055) (lf 16040911055)) (lf 3342663)) (node (node (lf 4362346525) (lf 8855364980474223640600) (lf 4362346525) (lf 4362346525)) (node (lf 8929206032956583854226) (lf 134155385372788) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 101166076002340) (lf 16577880279) (lf 16577880279)) (lf 3473791))) (node (node (node (lf 13745036271623) (lf 131948911886371) (lf 13745036271623) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 1135009369000722476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 139103053766869) (lf 115454224400392) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 120958627840048) (lf 2023647) (lf 2023647))) (node (node (lf 10805715085) (lf 684626311150501904) (lf 10805715085) (lf 10805715085)) (node (lf 16711622809) (lf 9150539929242110165056) (lf 16711622809) (lf 16711622809)) (node (lf 1621361844068098150) (lf 801717704049704972) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3195179) (lf 120952453644356) (lf 3195179) (lf 3195179))) (node (node (lf 12416393365) (lf 9150666003643397701648) (lf 12416393365) (lf 12416393365)) (node (lf 1053962173196812426) (lf 1004413778584485924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952557) (lf 990873288056373268) (lf 17248952557) (lf 17248952557)) (lf 3490135)) (node (node (lf 1351843) (lf 102258474057756) (lf 1351843) (lf 1351843)) (node (lf 16443416787) (lf 1062972121162809418) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554745) (lf 1062950678135930916) (lf 136905775554745) (lf 136905775554745)) (lf 954870333050617872))) (node (node (node (lf 13624254603) (lf 963877534318641198) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1117010363385823276) (lf 1466419) (lf 1466419)) (node (lf 876647) (lf 6124985642184786214924) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 1062960569982206000) (lf 17249050873) (lf 17249050873))) (node (node (lf 1220629) (lf 864770297587531792) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 122605478772744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941613) (lf 1062926485121695756) (lf 1941613) (lf 1941613)) (node (lf 3375413) (lf 990902974870536262) (lf 3375413) (lf 3375413))) (node (node (lf 51129237069837) (lf 864774695634173976) (lf 51129237069837) (lf 51129237069837)) (node (lf 1504262753983479878) (lf 1099000915765919782) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 9224480056519836713138) (lf 1098979474081218580) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309923)) (node (node (lf 15503515783) (lf 1116988373152940060) (lf 15503515783) (lf 15503515783)) (node (lf 16577650839) (lf 101164465094664) (lf 16577650839) (lf 16577650839)) (node (lf 16980599019) (lf 8707854084876131860516) (lf 16980599019) (lf 16980599019)) (lf 107212584615960)))) (node (node (node (node (lf 1335435) (lf 13086588956) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 1135023662652096540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003542139091) (lf 90164517175304) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599021) (lf 990885382684278826) (lf 16980599021) (lf 16980599021))) (node (node (lf 9664831620) (lf 954870336271843392) (lf 9664831620) (lf 9664831620)) (node (lf 169332575715348) (lf 9298023799943902789678) (lf 169332575715348) (lf 169332575715348)) (node (lf 7315726437) (lf 8707601870102859120652) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 1098976173398474802) (lf 3457297) (lf 3457297))) (node (node (lf 1677910035) (lf 7084333429808762830864) (lf 1677910035) (lf 1677910035)) (node (lf 12953526433) (lf 122607895674892) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 738671705970737172) (lf 1957999) (lf 1957999)) (lf 3506497)) (node (node (lf 1269911) (lf 8855256894083166552088) (lf 1269911) (lf 1269911)) (node (lf 63228026183699) (lf 122607492448306) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135041812513980628) (lf 1062930883168501780) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 102258474057763) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 864791188308672556) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398294557) (lf 120952453464072) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 9003074050948594499626) (lf 1007727) (lf 1007727))) (node (node (lf 7600842263877932630150) (lf 981902379597906006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986815079) (lf 9002776796880513089548) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 129754720993350) (lf 3490079) (lf 3490079))) (node (node (lf 13745439023113) (lf 7822284257551779889168) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736546106338197510) (lf 1004413777510744084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 828755799856988180) (lf 1974385) (lf 1974385)) (lf 3359055)) (node (node (lf 270361) (lf 8855392002071987912728) (lf 270361) (lf 270361)) (node (lf 64327672045651) (lf 122610311200836) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 990882084149395492) (lf 16577650871) (lf 16577650871)) (lf 89619861569552))) (node (node (node (lf 1188963496839159814) (lf 136350381572140) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 35737416622097) (lf 981890277923356716) (lf 35737416622097) (lf 35737416622097)) (node (lf 16913244378) (lf 134148203773960) (lf 16913244378) (lf 16913244378)) (node (lf 9445859000902036996286) (lf 4698177584) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570207763) (lf 7084234350616960499728) (lf 5570207763) (lf 5570207763)) (node (lf 67623924883483) (lf 8855419045659984740416) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315742795) (lf 101164465553420) (lf 7315742795) (lf 7315742795)) (node (lf 3440941) (lf 111057654333508) (lf 3440941) (lf 3440941))) (node (node (lf 1946378259) (lf 783709901133414424) (lf 1946378259) (lf 1946378259)) (node (lf 5033730061) (lf 1062972118612672548) (lf 5033730061) (lf 5033730061)) (node (lf 7852679219) (lf 828760197903564820) (lf 7852679219) (lf 7852679219)) (lf 3490139)) (node (node (lf 1351717) (lf 117653515894812) (lf 1351717) (lf 1351717)) (node (lf 134704470319253) (lf 1099000918718709842) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114361) (lf 990882084149559332) (lf 16712114361) (lf 16712114361)) (lf 1080971122617221136))) (node (node (node (lf 13624369291) (lf 1135002774548742190) (lf 13624369291) (lf 13624369291)) (node (lf 63225878437907) (lf 1135026961187029036) (lf 63225878437907) (lf 63225878437907)) (node (lf 106994141370981130044981282) (lf 666609715228344332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 1098993765584617520) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946361877) (lf 1080943082922541072) (lf 1946361877) (lf 1946361877)) (node (lf 16913006778) (lf 122607492284424) (lf 16913006778) (lf 16913006778)) (node (lf 68726792478765) (lf 1062926485121712140) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 1099008059235991622) (lf 3359031) (lf 3359031))) (node (node (lf 10478164982626875818004) (lf 981868287690637336) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13893197967) (lf 1004413778987139114) (lf 13893197967) (lf 13893197967)) (node (lf 8389599349) (lf 990873288056537108) (lf 8389599349) (lf 8389599349)) (lf 3228009)) (node (node (lf 12349391012) (lf 927841584031383580) (lf 12349391012) (lf 12349391012)) (node (lf 14430150809) (lf 76972793364488) (lf 14430150809) (lf 14430150809)) (node (lf 16846315707) (lf 9003074047650059616292) (lf 16846315707) (lf 16846315707)) (lf 878301993096364056)))) (node (node (node (node (lf 7158066364012550996100) (lf 107214866432028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1135026961187029020) (lf 24741897609229) (lf 24741897609229)) (node (lf 138003407855819) (lf 1098968476816801800) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 828760199379959850) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3154255887) (lf 1080971125838446656) (lf 3154255887) (lf 3154255887)) (node (lf 11437512784544503578662) (lf 8855392014166615818286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7852630117) (lf 747674508521160716) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 8707854092572713254962) (lf 3375385) (lf 3375385))) (node (node (lf 5838659603) (lf 9297942718657935556624) (lf 5838659603) (lf 5838659603)) (node (lf 1597507) (lf 1004418175020449804) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 7748371182666264117268) (lf 7584210991) (lf 7584210991)) (lf 3195205)) (node (node (lf 1237135) (lf 9150422813661565763608) (lf 1237135) (lf 1237135)) (node (lf 133605092925651) (lf 1099000916571226162) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 828755800930730020) (lf 8121147495) (lf 8121147495)) (lf 3416479))) (node (node (node (lf 1105927) (lf 105564055535660) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 981884780365135916) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820701) (lf 990889780730806280) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 909824986230177840) (lf 2105591) (lf 2105591))) (node (node (lf 26939175837705) (lf 1117012567442522202) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953526455) (lf 9298239977124063477814) (lf 12953526455) (lf 12953526455)) (node (lf 16040911015) (lf 76970511958028) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 1062964973129269330) (lf 3227941) (lf 3227941))) (node (node (lf 1261025489527685140) (lf 9150449830861283524624) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7181295691) (lf 1062972117538930708) (lf 7181295691) (lf 7181295691)) (node (lf 70926084186161) (lf 8707628896098669903892) (lf 70926084186161) (lf 70926084186161)) (lf 3490127)) (node (node (lf 10805780625) (lf 8855419023669752184856) (lf 10805780625) (lf 10805780625)) (node (lf 64327135158293) (lf 122609103093830) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 828760198977306660) (lf 70926621122665) (lf 70926621122665)) (lf 878297594512916496))) (node (node (node (lf 5033271307) (lf 138551552344108) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446957) (lf 1080977167783411756) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827031) (lf 990907372917112840) (lf 1827031) (lf 1827031)) (node (lf 1056893) (lf 6979878960) (lf 1056893) (lf 1056893))) (node (node (lf 12013707411) (lf 8043465042451602014224) (lf 12013707411) (lf 12013707411)) (node (lf 12550824107) (lf 8855419056655101018196) (lf 12550824107) (lf 12550824107)) (node (lf 16846266603) (lf 990893082487259148) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 115455700910148) (lf 3457327) (lf 3457327))) (node (node (lf 3959644179) (lf 954846689523630104) (lf 3959644179) (lf 3959644179)) (node (lf 7315628101) (lf 122607895887910) (lf 7315628101) (lf 7315628101)) (node (lf 16846332147) (lf 8707664924895688933396) (lf 16846332147) (lf 16846332147)) (lf 3440993)) (node (node (lf 1368103) (lf 138546786959388) (lf 1368103) (lf 1368103)) (node (lf 134705007206549) (lf 129757338239080) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615731) (lf 990882084149575716) (lf 8389615731) (lf 8389615731)) (lf 1116999919636250640))) (node (node (node (lf 1140957195) (lf 1080963977066709046) (lf 1140957195) (lf 1140957195)) (node (lf 133603213598867) (lf 7084369475098456277038) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876163) (lf 666609717644263436) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 129749620686896) (lf 3187075) (lf 3187075))) (node (node (lf 5704458261) (lf 819734300642869264) (lf 5704458261) (lf 5704458261)) (node (lf 516155) (lf 122609103093768) (lf 516155) (lf 516155)) (node (lf 68727060930605) (lf 8707773006888699510796) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506487) (lf 8707854105766852788298) (lf 3506487) (lf 3506487))) (node (node (lf 270363) (lf 6715398552731947221016) (lf 270363) (lf 270363)) (node (lf 1695889) (lf 122607492284464) (lf 1695889) (lf 1695889)) (node (lf 8389566549) (lf 1062930883168223252) (lf 8389566549) (lf 8389566549)) (lf 3244397)) (node (node (lf 1400875) (lf 1116992771199516700) (lf 1400875) (lf 1400875)) (node (lf 1745049) (lf 81367081844744) (lf 1745049) (lf 1745049)) (node (lf 9298289549712696230074) (lf 8707664934791293583398) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 954846689523949592))))))
set_option maxRecDepth 524288 in
private def p31166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f23a1c7990e8518ee3d7863a8f4f1eac31d47718f6218ea3b7c7ad0c751db63d3863a88ef1db423b476b8ed611da3b4c76908ed1ae63b884768d6f1dbc23b418b8d6e062a35ac6b903151ace35a818a8d131acc0c540038d12000a343c68700051a0634080028cfb19f400142d985fe0b6216dc2ff05b50b7617f82dc87370c9c1cd4fef88ba3fba696c1bd1a59044e22e81129f97074c7e54fc786563f1a803c1bb08d1401633683149f47136c7d14f7f86523dfa7c1c56d1f053dbe1948f6e9e9307547a44f6785fe3d9a7bbc3291eed3d661918f589edb11747b64f3f86163cfa124c30b0491093e185824e86f711841bd420f83a6083a109c1d3042508460e9821088471174211435186520d421a5c32906950d2619483488b3307542cc42b786120ada15dc30905750af618482bc87530cac1d442ef860e0bba0f8c1d103e108560e9821485030754140428583aa0a121d8c32b07610eae19583aa87e3117c1f842b586120ad215cc30905710a260ea828885070754141428783aa0a1a10bc1d3042d0d36194834c869f0ca41a743af86560eba215c45d0855109e22e8426884b1174212442988ba10a27e1c32b1f853ede0e98fb69ec307547b04f4b86123d2a801c13f20031d7c351c7930d453ffe01983309ffb0f742c94ffb87fe164a7fcc4850b213fde37f874f8eca1d3a37dc7930df53fd602581a69c1714a42a84d2b9a56382a7f9c3db02193fc6283850909253fbe0b481129fdb195c12281a69c0702cc058801e86630c841984d2d8cda119a1d6c32b075934ae6958d2d078e380a695c3bf077634aa7f5c43f1f9d3fa618580ad1e7d3f9e0ad81769fcb0efc76e4edf878e0efc76f4fe38cca10fc7ed81b10ece05dc358c71b0d613f3e0de8fce9ee73dcc0ba4deb9bd6375468c83b91bad3f86292852309253f7e184812905693f763af87918f261e427edc1b1087e119a7eccacd15a60e2456b4d0186aa0d8c6804f099b2a3b9c1de8f089faf18fc323862c875b15b41d64e0b9a62382c1de8e069fab2d0c5eb83bd17793f4e7318d55077a39da1d6c0eb07593f463388f651f82124a7e7c66d08ce3f367b583129f970ca427684929f9306340cb81528da71c3c36941a1832a06840a94fc781c20eba7e2c45f08093f0e22e845f07513f0626084bf0cad37ae6f58d1f076a34826f5c3c3077a37aa7b2c6711ec93efe19583ac9f7b12e402384cd00aa3eee3bc86918eb21a427dcc09f04753ede276807904293ed632d85770c150936185824c83bb073c25781dc9f67126c2664fb18a6214b42494fab839601741044ce799ce3eac67583551a113eae6738fab06a633ba7d7c49b06613eb60e781f3057207c27d5c35919cf33fc67d835f19cd3ea601d81089f4f0c1c2af856305dd3e961ad83571dc93e8e0e5806704113e7e0e78f9e8e4b1d643924fa1895e16427cfc03903b93e761ee8f9b829e04327ccc4ab0c4e16427cbc6291f2b0f642c9469d8e1e1a727c9c35f06c22fe262fcc5f078a0ee46304c5f98be0efc63245ff88f611f42ff4f91820605da7c7c51f0606096c04f82389f1b198418844698cd211a27c5c6cd0d753e262f6866f0cad3e1e03382069f0b3e1425384a31dd93e166ed849f1bb93e0e07583b085430c041504f818d1e1c7a18ac2fd06293dfe037834a9efb1c4436dc7a90db53dee23481751ef31d74354c79f0d5117b62f785ed0925025e27285348127024c00380969eef01bc1a6431d860a19dc161831c9eeb0c1418e4f73830e031a7b8c15d08253dbe037834e9edb17d41d084269ed71c5c3b1c7650ec50c560de83149ed300dc3a2801e9ecf17ac0b082da9ecb148c32b4f6388ba0c1c2fe86569ec315b407582849ebf02b47aec1c301a13d6e2ae84930b5216527acc4bd00920ce27abc1d91eab014c35e868f8f361a3a7a9c5f30cad3d46338862c9e9f18ac0934f4d84320762390c7210eff1e2c3bf4f4b8b6e04c415c4f498ad617f41434f478362062c23386b30f521d6a7a2c6a50eca1e527a1c3dd02193d060c8818f049a193415d4f3f8a520932089c5f1084d0436089800902193cf679e8227044a2fe279ecbe70452307279dc06d01193cce1948f329e733cdc0a581089e6f1d140d3814502113cce276807906991d1606e80db034d1b1679986c48e5302e4394874484970c2c1254eb988c214cc1bd46cb83aa3ae2345c68b0d951cb63ac872c8e53008404b467f8cfe1ca279ac7291e671e643b947358f0a1cd2366c7990d993cc61ac8e5c8e8b02f479846858d0a1d123bac4b9066d1a0e34187748ddb1a14376472b8d061caa798c029004632f2797c4ad1dd1091e18582469e5b053c0844f2b8f321b12794c1cf03b91a5e06585158ec214463c28696825f04ac097801e824f145423d8510824b049c092801e86270bf4189459981be0a122c9c59908fa164a70dcf27194e08ac70d4f27844e089410c8cb49b3b321c6dd82231b393c966fb8dbd04523262791c22b044e332a75cc0df0ac60a12755ceab1d5e0d5c75c4eab86b60d847554ebd9e463af41b18eaa9e470d741ab8eb29e430744009848703e13c7e15282d083b3071c0ec4f1d83a2121413e81f09e3719143218f19809601340d34f17806e044278acf151e2e008c0138c6c9e2f3c545fe802d17c93c56012802b00622f9a789c1bd0621) (ReplayFast.packedGroup 6 0x419e0db9066a1cf00140078094a1cb06d43c2508b9e3a422a85cc1232171438e03690e189c6084a86fc15d086e3e42849c1ad0cba021484950db810a06b486bcf7b212b14540634f8d8cd206ec84a40bd82363e3423540bb82b60bfc0d680bd02e602ec05f86b30d4604ea05ec6ab0d4e1a8c34480bd02753c4e7898165050143562558590a17b01140f150b18a6642f2817c247033e0af2789cf6121aa0a0a3eec4eb04291f661c28157016a14cc7db837a8bc3061416e4089811224fc56c85e1127e283456c808509fa180481745e184c2296a044d0d71e2623e422684fd0fb21f7432e860103624024805875f0eba1d8431a86370bbe178435186fb0d521e2c3c185430c1e15f486d82bf1256022416488e2811303d407b811902fa04ec1518089010242c286ec177030a04ea86dc8f90126049c487808b19c5436607b81ab02ed40260d88f7a9e27435c22090091e25432612d8546a0131104864860109fa0214804902f8126049c6645009835a19741309007201240bc3af875d0c6a061437d86a90f1605f43078a43051e0a82864d0c91e273c4c4ee50c98c0213f404290b50126049c8648cc88f4b1e940be4c3b851a30ea391c72302f9435e4a78a21089a02140d686011ef61d74354817d01ee2714049812714f2140c1648ce2a1ab15ac21350d38c8e3d2415c50d186e2433e39e8760a19b09c47b350cb887a06dc86350c984b6098451950c788ce43167f6860a9533028404f8a98a017197c80550c383ce0932860ce03049942fe1958329084942f605a824ca177158c7cc50b98b4a0a8285bc0110211407680e81728e831ad43a050b5857e3dd431f8641215542ce35186b29e2713fc130865f200e40243b086371e2542c602284bb0d0d42be17f87030d120b6c08a826f057142b6341876aa153079412482470c9a42a2855c1e5049a42a60cf82baa023057c16d4157816a404207ac0f502ad429e341871ea14b3fb42334143836203e40a18fdaa14711ec2448594a14311ec109509f895a3ca284ec74d0ebd1a5634a8370a13703e40ba50998eaa1d7284bc0a1018d417682e8330a12b147434dc0a10d35424e27e9074a1231d2c3ad846aa11f1d8c233508d83be07ea845c2af050942262358143a002050a83ec51f013e1d6c3b086db0a221e0c7c7907d018d421e6628cbd06a63302842c3571cc1420e2d78656a1030cf483fc52106e1159e2b38656a0fb088c2a3507b80763ca283cc6830d7941de83b836106b6396283bce5d06ae39aa83ac09f0a3e1a6a34ac695018d41ce344875b08c941c632f8466a0df138c108506d837a19b4235506b8f161c4a3d1c7a320d31d8c231506788d640040a050098cd240248035065848e09342968214a0c7056c830c17920bf1aa43ae8464a0bb1b0c393505b837e412482cc19f02a5415e2f5833d082541560538372a0a7111482650518bfa10aa827c1c105923dd20abc15702ed41360d882610106401c8178761030e1444063504b885610a41ce845aa09306fc068504782520ae2822c0090509410e01b808e84ff17dc0b1827f05dd1e263c485468e1f13f432e844d02ba178c19e860d0e1e104a3d2c6ab0d4604fa358c6b10f49410610982eea07f197c2208503201540f628e83708e1f1c3c3d1502f836240ba80dd01b0a8d152e0b585fd085115162a586330a8940ee0d88466a07306bc1895037861e40d638b90338ec611aa189c66b06251a6634c8716a06302b4125502fa00e3de40bc502d8ec61b82815c0ad202540a67b58466a04f056c0bc471b8cda1c6a812c06f0129408e0bc90219ef2119a80fc5f108511e2638c8788a03b1aa4350501ba02a11aa80cc6a50e2d405e2898e0aa02b1d8c3c346958e6e1a52809c52904954046299824aa01f148411d47238a221ab2342c6850e45403608d83e6a017119c804c60d1fdb1e2c3ae4fd1a00e14540644fb98e4a1ada369c6d30d713ebe7298e4906c632ea7d2c76d0eb53e36344875a8d2f06ec043869708cd1a1e34386b69f0f07047ba469b818e151c34d87889ef7197c22284669ecb0eec6a34f4d998e39fc1118e189e8302c41234f138f06151a3d8c52904911ebe16e870d8e1a1d9a3d6c0eb0ada0a1a3d5c1d11fa11ea61858fec8f3f06c47bd479d8cca119a3cdc35d1f491e660148fae8bdf17bc7b2479386063ee23c2c2fd1f191dd626d8f868ecb064c7a0475986461dd23abc49d1e9908e61818238840b072c102420983960822103c1cb040d0ce6191833885470c0415141e38392078a0f0c1c903c108ee181823a853f0c0414f429d86020a7211ec303047909e60e682788e370bf4789431185fa0c42187c2fd061d0e661938398866f0c8c19b46b58e361ad238cc71b0e311c3638d870c8e031c6c380469b8e361a6a0c5c76503151abe3b286ae8e7f1d9439f470f8eca1d5a34cc7650d311a963b286a480071c3c00146eb8e1e1baa361c70f0d851a4e38786928d0f1d6434347838f0a1e0a39ec7850e791b7e3c286de8db31e1436c47498f261d22379c7930de51d363c9874c8f171e7c3ce47558f3e1d523a3c79f0e8d1cce3cf87328e0b1e7c38246f18f3e1bc236ac79f0da91db63d4876c8d131ea434447538f521d4a3a5c7a90e951cde3d487368e071ea438146f78f521bda373c78b0dcd1b963cd86e48ed31e643b4467d8f32)) (q (ReplayFast.packedGroup 6 0x270c0b8813508be10142eb8baa938711745dc91f5179a0d4c5ec8453177247d45e683571646270c5ef8be1241e47e459e520f977247d45e6835307b62f62906cfdd0b91482e1ed8450a4131d343595207823606dc32f89b3a006119a0b8c9b3179a05c41aa8bb8a4070f448ed517788f245da8fcc29123f105c60b88bdf240647745ec5205a4062f628f4c45d23d1480e4d98bcd06a62ee20b8c3ff02e147ee3158456a1f3117c22e846106960d2400a8489076126ce22e846113663dfc5914fad801e3eb25cdc45d08c201e4276835088ab18a422a4b8d8ac60a1a4d9c9b323c22f7a4d9c363177105c622e81711366180422b49b393662f7c5dc89c3a3ea0d545e646338c66119a051c0a3014a19f24d9c45d08c247845e68b8d13860cf44d94b8d8c5605c25aac4af1f3d05c65ec845d02e243e2582c2df05e905c65ec864b034a190c0ca8b9b167a47ec5aa92030c5a451c5918b8d01a22c140b880bf1199480e8fd8b5517b2189c2578bdf1f3e0d9459151fb97b2480c31391fb17bd480e5cd8b3d05222f828ffc45f08ba3eca8fdc35f17712e6e7a191ff16aa2f848fd8b23006e042406f828d173547ee8ff8b5517b2480c219845d23f625da901d1fb12a9480616f82f2a3ff192c32191e523fb450c31651fb844a2e3287cd0f9086611144e151f9a28e2d528fbc45d08a547d622e84611efe4784591836317bd47ce7ee8462a3e319a48038549a02a152288cc5eb223243328f7c7630dee0a8c0c0846aa3db01b4271812705e20852305d06b0c151a6e39386930d36459a8f5c0e107612c5658a8b22a3d3189422851db88be11748ed51e781be3ea28f1c5611f85476e07083aa9f670cac7c14b15a3ce126c8f191e10e3a1c9c38f91db1e561d0c349868316423ecc8f485bb162e2c2c58a8b2723d60a4458651eb83e62c4c5768b0f097601148d2c4cb234a014a58ac45d08c2189c7cc8f970b2612242b0856316420ecc58f8b15234e101c1a48b1c8d371c7c34187270d261c7433f84b92376011c26580530a3a09840d9869aa3d30f6c8ee51e7806a00cc5868b0b23cb12b483d51e3a3c2476c59091dd07660f6c19880331615478622e846123bf13841a451dd88ba18ac2284fb39f662c6a8edc35306c22c72843c65f0c1d41de83b9086a3ab11048ea42cd83820b347ba51d983a2073c0fb51d7887a15d48eac79d23a73f742e250f9a1f225827a9c6711ea5474616282baa2ff03948bf51cf80920782600cc01051a0a3c5fe4c0198020a4460a51cd85be3eda8e5c2df054a0a028c8c4e1232147262f88422a38f138c28951c589c6143a8e1c4e106994706276834ea37f05440a481a6a37b12ec02281e0a37712e40238336a37312ec85e51b7897213328dac2a5050943f62db90fca36700b40138bf0a363078413486c78dce1b1a8d7c037235b04448d5c01501293f1e20a8fc6a33f467c2e251a98bae3e5a8d3c0d90ab60e6a8d2c25b03c1463e348918ea347175c2ca51a18bae164a8cfc7190f2d46761ed8f9aa33718a42c9519988f612242c751978d161c9a8cac0092327005404746858d0a0e628c8c62b0a25463e0228054a31b08ac0ec518b80a63eec26551898cfe461e3b984caa30b094c12e8a92a30712e42654f819f020cc282ec03520ba07628c0c02906623e04029517f879e3efa35bc72d0d6d45f626d86d31f4545ee23c8f9ea2f307c40028f28a2ef120c2895175860e0c2418591558422455410751738906142a8b8c4890a153d167a2813ea2df14dc265516d89c23dda8b5c415075145a61ee86270b25459e0238054a2cb142c8b1c4890b2145861418281090a457e00881f08d2b00a41b183550972011c35d86c10d7a19fc34886830eb2015402984cb0366028429e85390d29457629e84caa0f341e4265515b89b21da28acd0330dfd455e053818aa2ab120c8a9c00f03e145462708f6ea29f10547b7514d8dfe1a9409f428981d615b4144514b89c2142a89fc307061644fa837c307061641ba8a4c5630505451e2568f9ea28b0c1c18282f2a28700ec0ee51418bae0b4289fc06d041d44f625c804706713ece25c8fb2a277038408750c98a3e432289cc6f70e210e9e1d383f0a26f19e482751358cea15422b3c56b0acd44ce2d18271053d18362f2860ca26316142c68fb0a0ff029c83f512f8c7e19342a8512d8b42046c1f44f7b8862178c32f81b1218a3dea868c1bb01424344235512b82361994894c1b721f743ec09f512782d617f421350c78cbe431a892c0a90156007a0acc08102b205e2891c65f0862119a84bc1bb212d44862d281230545447e0e191158596445288ec44502f1446e08d85a107cd446638287a6a22f3fb430751158cee3dd2889c46b22161c0638087669ed301b40e98f68a22301b404a510f8362057421990228f5f056c0d88f7b0bca1eba886ca41221704642d182a2a213442411582291b71442666382271929441e8838cbb044e322a883c22b045236ba882cce3044a373a881cdf31cfe08946865101886211144ec50ff89fe183a87ec13107e143ee800846aa1f310c44b350f78bc6402a87ac5a10b8943ce08c811b147943c608c90e89dff339c3cd8ed506c63bfa072c0e901ca069a877c50109fa29f250fc441088610bc50f50ed845237ba875c4410886259a50bc441088610ec50b50e98cca) (ReplayFast.packedGroup 6 0xef45e991a9174d14ee1d991e3006212745da8afb07723ef45db85bb1f2d11c6204847105222ef2238c40901de117c22e83c71faa0cac7c18470881314ec2048b4b078e2d62204c4090c9e0f1c0f98b6e8c9f07cc5b04409876603bc204453b8a760ecc8f18b5116ce07cc5d3453b877a0ee41df8bbd176e46a45d04475895e468a239cb5908e30a2c5cf44098c86117c32781a10bb61012078c0f1169a2d8c0f98ba281e303c45e38b8515fa01841cc8bc5051a0a445cb904117450e66013849d22ba089c3bd86c3242503c60788b0b162a2e8a078c0f117820e641de8bb087330e641458b9687332bf45d185d701e22f04193849d00c2158c5d887990e3e1a0c7cc8b8522ba2f12082cf8b1f4503c60788bcd178d03c622f845d06563e0c1468b9680c312e457e84b923b601845e380f116460e4c5858b1b2406053c01b828d242e2e5a078c4b900c22f1c8f5802915d612dc2368471078e0a3c198871d0e4e1d0c34e8693172e47fc5e080f101ae4772078c4b900c22f1c1478b9723fe2f048f5802908da0f1c198871d0e8611c4078839b027212e48f58061178e0f1c078810515d604dc25b8471005211b4198871d0e860a3c5cb91ff17820e641f487510d6a1d3438f8683096a102c2068bbf0ede47842df8b7b0a761342082c02908da0cc438e847308ea010433e809b230101868ed84b923d600a457584b708da11c42398475162a47d48f483b307b20f3c1988bd917821c7406b874307320e6c2038409177e2e6c0828139026e0fa43a886b5008219f40308b74820b12e48f483cf17820f645ec84710766476c58a91f501ae47ac014846d06621c743a1839b0e4e1a742198104a3d312e48ed8b1523ea175c8f5802915d612dc236847108be478c2028bc1026a0ef406b83310e3a1c9c3a1869d0d2647761cc839b020a057402c8055035a010c020920907d1476e25c8ba2a34f093487150419616053c8205169808a01540f0915b9e561a32820cb0b01be41048a8c037021141065918aa89f87122423e85129e5b037c7964b3f80da084a1ebc3d7174e2c562eb8b14966f2c2c59b84031e852cde8b48b0a96571a4c3974b15829e0f747e243d787ae476a585c393164605c45858b2920822cfc5958b14965b0a941414b2b893a2ccc01a8b370e3e1a0c39386c30956469c595875716592cde22e9151166e0cc41a983b323d22cea58acb43162a11745918b0b20822cfc8a88b37064a05c41c98b29093a071c8fa8b33006a477423d847d1f860cc438e915b0ed13f0e1d983bb1f862ce28eecb29006a2d0c58a845d22a22cdc24e91f706620d4c1d991dd167547de22e9151166e0c9424e81c723ea1c7438f87690d06136c59591a7893a47d4271916f0a1d456e26d8b2b00da085414682df165d41065918b0b08ba11848208355166541067bf8b369fb342b426543938c0a0e4c7ec9147167d3f663028b330c0a11841c9845d1efe0d5459b4b1588be11742aa855716723ecc5974b1188ba47ea302c60508ba114c1ed8604872718145918b0b07b63e6c1c9494b81be04421c9cb1b15522c940b886530c8606547ba8551162614f425c8497240a2c7c19381a508be065422e8aed01a2011c8ae87730cfe0ce41c9864b07b62c447ec894b1736097458e84d7109e1da21c9d205163e11742aa8b2707260e2c1ef8ade95532c5458c464b8396125c8ad46058c96190c8fb921b23fa486c8fb8b231552469c30286530c960694321819d1f3e07cc12682fb05f211ec23e904f057e3ea42cc8015208118165908b250c0a450c59351a78c8606547ba82faa0330a141774aa9a43647dc5544ae5827e40641884aa98ca6190c2a8817115522e04572853d17592b965d4845d085e2b92554c03b03ba194c0d281f320f6093424a847b08fa469c5548bdb17162f745b48bb716062f4c29e8045077629ec556825323012aa60d28653049a11742308349243a10bc53b8ae504aa2aa290ecb8706b22e3a90dd1f7164611742308b0b167e2cec7bf8359166d47de59191e5228e2c2a5e6c3cf23c52c8e5e691e1164647dc1b18b3287a70f4c8f151f7964647dc90e50f987b6114a5eac57b15c52c8e5e68b3f16462d5c22e8461069211ec83d4b23979a05c490f922124362cfc5bd8b2321f22f525bdc4b917892c8e9128b9b16f612740e3845d08c22c8c2698348a44b2e6c5bd802d0d76484a911c01502112c8e19386cd0ed23eac2ad855505a62e745918be2a437486c1b18b82a4432f345cd921b16e12dee115821f16f5487e8f08bcca4372f348f08171242a1af4341849d243647d48ae8b3ea43747dc90d921d86c60d945db521b97b60d845dd51f787b647da90cc0b90709485e06f8108a42b00b424e822503b1252e22f845d129547e68538330979b47e48fb8bcc8993132438f51f9979a0f6c8fc494b928a25341c4894aa42712740ec521188ba0f7c22a520f89c60852902c3d523b5480e25c8b4c872f19f41cb8768a3f32cdc1ab8b32a3eb12e459a4bcd979a0d848fa4bbf89722efa3a0c74106e147d61ad8bb2a3d712e45d851a788be11748f55015a4062f4a5f0c4612302132c5efc0b90a6e0e125e6cbcd17912f6625c8bc2979b0d5c5db4bb989c614325d5d0150a8d2cf620391a689931a0c2644b238ac6037c14349c38956189c8e34171938605c41ec920482e3))) (q (q (ReplayFast.packedGroup 6 0x43fa8edca5d23af098c48851d18c020bea8d9c0e5076146961fe91a504c615fc48351a58afe294a8d1c5330709463607b80baa2ff3bb47078d1118d602fc83a5035a06a0c428bed20d08d545c609881e5057545be0f28b9ea2bb03fc4ea515788f611e432a908901a22d140568534a247168c2e4511da23a375c1ac8dd2a23b0d541af8de4a22f0f1c8c0510394b213f452e50ff815a091a2a1c7610f06150a87bcadb0aee2b62865c2571461430e1208534a17742ec6e9835d191942ee1b18355192142564e5825913a142462bf857b14f9422e1bf8534a11306340cc80d0a0730dfc81c50819dda3c1c1ab8d109e8314d47a0834ca0fb038c1425075805201148de915b00a5415e1ba8f76a08308bc12087751b5140e61178534a067011438e87270e3e3cac349868323493fde00782129f8b09041084bcd979a45fa7dec32522f93e8e0db9088817b06dc05e40b38166430a7c5c25b20e93e0e130907c96c306e45b04f7d8cb6475a7a9c49722b91a562508694886310c487b4f2d809a422a6c8d1092205357632e90fe9ab706c488e4be18cbe432a402c1b110092c3e0dd8b0e88e310cc2384bd9805a46325e2c49b1ffd2f061838f52977f0c0c8ab4ba7814e42020b0c16120ad2e5e1118b9683d719e47ba412d825a07aa5d1c02724252e7e09491d096d700d48d943a78b5e0e9a3ccc3210f311dd60e587748c0b03bc3024407880e2daa34cc0a103721e1434c80c29737002c0068fe0972f017426c8206970b10541a74b81807604425bec74502212dee2d182a096eb01b4034824a96db119c5b3d0cf06e52d9688b900896c7005400480cf011d07ae0f582ba96c3095c1878f7d0f252d7e1e083c71b212d765a38dd896b712ec0f04b5796ae0a341458d8096af356c1488e96968f2d1c75282911ab92d1e146828b1b312d1623080af034d2c7e0da813e96370f9c7fb90b8900b10cc2334803900620142494b1592ca03fc50a4437886e040c07b89a2886f257407f8a0687130e2421b8d8a962709c414b452b8a56124a587c25b013e42548034b0d89fe19742a34afd84be40e257cc0a10a3a0dca579c077083a0d3a575c06d04292ba632086490c590b3633b82cc8ab310bc803447182ba0f92206c1b102ed10260dd912287cb06c40bc43d78cca43d21cccbd117362df20d0c665036e424488d413985220a3c5a34137826e06845dd8b37026e06845dd84ab02722d2c313828b17422e542eb85630b21068609b81391696018457d8399170504e609b840703e62e8209bc3d7093604dc01a8139162e2c8c20483310e4e1b0c90a8b80827304dc01a83d70936175c58a8b0b08120cc439386c3051604e4576918d15ee42ec5834139826e00d424d80f1162a2c2c20483310e4e1b0c030871f0d06132c0ec871d08e2035c0e383d70646011c8c0867d04c201f4589413787ae03c424d8137161a0e4c204803315da0cc438e87270e3e19fc349868315d504de0788b23081204dc57c806109362c8c01583310e3e1a0c26684cb0cc616ec38e867f01de15c402391bb03420ce48c0851d1f8a43d405083d90f2a2ea439f835b06e104de078806109362c8c015840906621c7c34184cd0996198c39386930e3a1d0c33f847101ae15c45798ae915e2011c8dd91670672460428e813702720f9487a80a10f1a1e5c35a876d081a15641cd4af383e6101a575c061099a132c3318571008e459c19c81390ea343d4327d0330f2911c61eb80f109362f342b88061163e2c8c015840906621c74393871f0cfe1a4c34184cd0996198c580804722ce0ce488d90f50e961e321ebc0f108e20f5c0198409179a2c0424d83310e3e1a0c030804717c10f5e1eb8b0a88e311c43278b0b166e2c545d6464f8c9e11c4019849b08120cc438f868300f6018426684cb0b7614dc34e80f100c2126c019840906621c7c34184cd0996198c39386c316ae076434d8b068d3b12ac7cc862722e1193e238840703e6451c5d6447188e22c54585803309361024198871f0d06175c0308f97099614f41af8b8a8a77199488744718936018423883930812193a238c0f10936018429d84711616193e01983310e3e1a0c265853d170111c6327835f08e1193e1ee849b00c200d419887270e3e1a4c361868303b2133411385bb1f8a04d48b38af48a7710241da8b0b24222ea2238d21116a5101e2038b2307262c2c5878b45006e11c45b7828d16ba3cb45af4471962a2d7a203c0f108122d8424d847106621c9c349840722ce2bca203c40716de1d4409a8fc50bae2d7a203c40916c211c424d83310e3a1d0c3278b670a7615541cd82910d3a2d145758b65080e2da4315835516d91a765b087510d392bae20480f116c211c424d83310e3a0c8c030845d08c22e6c5ad81cb0c961da45b684d3095a0d440038f288d3b117423084510d3a2da23a8c40916c211c424d83310e3e1a0c030875116d22bac5b6862b22de049a575c64f16ce10245b0847109360cc438e875116d20f645b7855515d60d545b24aeb81e20c8c0308b9b23c22d6c3258b6c8ea32d8422e84610d3b0d4c5b291e11efe2db41b28b0e8c9f117c22e832b1f062d7434e91e30c9d1a7622f845d06563e0c5ae83cf0c9f0a3c5b7453b88be117406b80d516ce3ecc5ae4471806600d41c98b44881303c4204847101fe14ec1d991e30786) (ReplayFast.packedGroup 6 0x6ac47351938a7e193c2e485cb0b42168c2bd8a3d07e628ea3d2c5bf04da076c0f9853f095e1e946299233232647ec12c8d3123ba484c91851fba45a480469851938a7e47ec16382cf2326484c8fe5193a32625ba919cc53012634c61b18bf68f4b16fc13681db03e614fc3268d310b76476c3d2922d04b246c4918c969058a289c2d1922f837a45f2916c96f058a28dc2d189d1036245f23d2d1db095e16fc0f981db1a62484c2dd87a4a4031924320807b05f6274431681ab01ee10b4810817c8f4b11ec23c864d240204d4168847b08f2195432691dd019e1e9429a82f3022a0af41708b44a457168c8be51af80da091a698c1db03e614fc69891fb059e46bc914c96f23fb3eec0d78954a3f7193452d8259146646c68ee91faa35f12bc1639213232728dc08c87a522ae06a48c6c9d1222f03dc87d47a58c92190403d82fb13a218b40d580f7085a1e92698d1a5058e0b3c698910d92de098c4674d319a623d0690989029c5703fc09f4d3184c6030451b811907fa294c625c46b01fe400a3c0c2f1050d135e6878c7f051e334a136c5bf095e1904326853d04da176c53c84d71a6225e429e8781189534c6257853d0c9a19042ed8a7909ae19944ed80f71f4530a62d185c49847077c0f2910c89af14f432084d712f2413c3bb47818af60ffc53344d58cce0bf429e884f10a6145c12b81b914620c4429981e50e2e1c4452f8a410e7e168c26a876c89af190426b8a591eea48740d4890d0cca276c05f80f708d61d7c3ae86a30d521dfe09f818502e5135e33391fc84db16fc29e84af08f61254324864103e61dfc186831705960b2415f8a7912f23d0405c915704da1bac3bd87811a62308c2bd857714ce29ec282862d05e2135c26c844f15d63dbc6144c239846381e25d84ca9a6314f4186826d0dd61e043bd86e90e4a11ec24a86490c8234c42bd857714ce1e6453d85050c5a0bc426b84d9089e2bac7b78e2a9a6314f423d84951c0e1e6426583b301fe12ec8d78d309e8314f44bc8a41023243c429e890d12f212bc05f80931e8215dc53d82f113b646345254f4188f611e46788d011e5f0dd47998f408eff16fc29e877794b2177e0de8fba89ab1354050853d06e612e47a987730eee1da43bf85df0a0938369098a589c0f381c25d8045236208bc1188b3f1c6116fe2df8ec703e638346338045222e464c05c8f2f245229e2909c1b51f753cbe2578f111e5e125490952298172319c0f98e0d008a12bc788922b1e5d464e633890d017e024c686511798ce076c0f984af1e223cbc8c99117062e0b248ab80b91c1a011424a9228a22f464c05c84af0c9219049169157037e0bec3168c6703e6383402284af1e223cbc24a8ff3222d48b68c980b918ce07cc7068045095e3c44797849523020ecc1e391af1b2d48ae24a82cf23020ecc1e3810d1b2d48a60669227222f445c6cb52278caa194c912c7450211464e63381f31c1a01142578f111e5e12540498d0d017e464c1659213121d464e788890323264694909c57b2301464e33582c7059e23fc4678119036a0c4438a86a3222e2c7a53bd193050916fe53b85bf095e193432085db14f2192476585770af629ec533862d07b60ffc4ed8d6d01ee25e22dfca77095e192432085bf2426455c0d481c314b20bec316866d24431c6c2169028a2af455c90fc19f01a1484e53b92130b7d45fe69690359ed61c6a7ddc66d20693d1e7dd80528b7f487c53c922114b2024c25782c912f20afc5208119060224343248641070a14cc8bf8a310aee16fc04f8a7b0c5a0bc421689db1496056c7a35221a43e29e448681b90cce40d290fd21b0596296290dc2c7059e29044bc811907fa299c07f8b1f0d461c5438d4a7794ee486c23d8479243e422c0fd90890c82487423e847b0c9214cc12081e519c60bcc17782851d7a00541a6521f8c82486c90e847d08f611e401c81fb21163e9632481e504820bcc7d28094a43b070c7ba521b81260e141ba8ebd19c547de62480bf19c5469652d912b84c6243a7d2c01500d6406253bc47b08f2469418b91f714ee3d7c06883790a6929de15f82c9059607cc2a084af08f611e428b8a77085a468c29a9217225623f447f88cf0606168c8bf857b0aee241c488844f05e2242c48081b708ce17ac7d2517f86ea4202895c25b22fe25a42bd8a2d07e628bc4e580f72255485e487921584b628ca044c30d121e25ec521808902320bc44ee918d149929de15f82c905960c5c18681f3095e11ec23c8ae9011229dc29a8375210215dc51a825b122129de18684af15d202243248517045e14cc8bf85771222298c522897d01420c0408c81b313be03dc09f869f0e6e1a241b8815502ba0cec2148a768113022453e521383b607cc8fac47b08f247d2904ca6b0aee29a2901d193021146960f9847b08f219348fb91a523b6480684591fba1fe02b482480d105a2063c90082bca3b7468c8f451a583e612bc23d8479058e0b3c8d2908b017215043248641045e02b406881a905f618b47f990350a82099451b896f13a21b8c08c80f720ce3cac8de8d2ea34b12bc32085410c9247a4117917f234a476c31691fb1206233c8fec1b5206947ee131896f1fe6274407b8c0d017e32028fbc1db03e611ec23c809323eb477484551eb83561e928f4d1e904b6096448151e99456098c47e51dda222)) (q (ReplayFast.packedGroup 6 0x7ec23d84790caa19340fe924722ae063c179924524823eb616f8fad0425491e6d49245848249069208ce3043638a2921cce504523b2a920c229043a32aa7d2c0c10c823e9490e8092a30b23a407b88d09f4b030404481fb08fa11ec23c81fd00723e9429a837f1b53461412f826104aa245a698cd311b5148ee2818430a45b378c68d828f1b8547d6556825312a146c6035808ca35f01bc048511d929e097456c4def9bde376a6f4c16705f1325e6ed8c9706ae37a26f7c2291919378664782291bc11506222917e81831504060847b08f20dfc29a81f903ca02b423d84b10bae37bc82b8f5f23e9410682091569f2f05ac1774def896246a4608d11d1bd2376c1a98dee8a8303042a08088979b348c29e8d248a8319042a084b10bae49040fc84b10bae15043208bcd209e0afc8fe81f90482304405f8093190a087464b4bcd84ba46140f282d107fe48ea2a0c64104be098412a84b10bae150448b891d209e0afc468853f122515060fc84b10bae3e5c130825f08fa125432a864103ca09041228c11236201ec5e6904f23f646bc6f98ddb1bc237bc692854100520f0c34d8bc4979b175c1688151029e0fec1ff8bcd1bd624da8d8cd910a7a36a66d4821b192d46be29e821d1b4d3eee05891ae8d8b12ec8de86c50995304660e821d182134c6114821d190929de6008c1e8e97199c0da8d3081831d2c060847b08f23eec1bf853523620c5c7af803914ed3eee23d847908060dfc29a81f303b6447c16390ff1f7648b291fc5df15991d2e04480c10c821d2c91f9241929e177c49e904f057e48ca91fc08901821d2c32083850a66461482782bf23f948f62bb91d308d548ee56c8acd037619942bd846b0ebe1bcc3c8920107ae269c1fd8ad28e970b2c16382cf07f20ff43a58bd58bbe24f23a5c25d156a269c5698acd0376046407f85a5027e1a7c35086a30e961bc43af83e705320edc23245bf8aee2f52123c1990b7e091a91cc16b05f148de47082531315480e17082869f7706a47dd89a7141603dc221920308c948d62328fbb086e480a919c8e1245724a429fc1b70a7d47f61298aab150647f44c55185a30a24f4128891aa3fb06ec29fc5a30232199491940c1811219040f981db23fa48ac18b904f057e14fc12a8261095e192432091a3123a23444898663018204640db891f0c5a23a421680f7136548ce235875f24631a8c37d879116f604fc14785c4a45f1a34029522b811247f412a826104be11ec23c922b2362422a915d1a3122d47f60ed81f304c2097c23d847905960b1c16783fd23fa422c12f826123fa12bc87f922b245b44448ab522b8c9219040d482fb086e18b4216866908d61d7490186a912ba022c0be51fd91ae24848fe8936a44309c45bd40c189fe15dc0608c6b1c1e41d477651b183b607cc32691b0a43735e45af8d98a4071d7c3ae86a30d5204fc0c2811902ee27d2900c0ff0af60a628fec1190cd2312e0db8c4a818313fc2bb8f108113030404481fc828304648fe81410356276a8fec5a30d3e1a9437b8795054209c452582f114f609ce32d85770b89022604480c104e6190482782bf059607e44bc8a4114f2077c8eed10b0dfe1d8c86fc665036e11aa820c1f1000a013482042738182022452c847b08f2195428b81f903be09cc53c8c53058a379c29a8a3103e22d84002804d009624340df90492083464c5a24de7858a29040fc81df14b219241208de7035e276a6f3c5a314b2199c18887150e2e1bec357829f226609bc52582ef02d60bec4ed8a7321be299c2c684b098a729641bcd21312f109ce52c82cf12f212c42b885870b1629ec53390e501fe1c5437982988113030462980c123ba0c5c186847b08f207e404480b922ae0dfc29a9057045e090413286e30d9a09cc29e8da70eea379a139d0411bd102260fc82cb057e0b2418b847d08f6125423c8089234614d40f8913906f20dd4002800f1882084c04882730a7a379c1ae8c9484e737cc6e48da91bd213140e6827304e23ef28fdc03724051b1e364872d1eb107860f086c704c9477606091dd05f637cc2588dd90c520d7c6f651dda3b607e423d84790a7a30741bf853523ba0bea8fad04905a147760f280ad017211ec2588ddb0052161c1688135209201647bb868d1bd21b34820519380d602528bec8cf04b625a289cca2704b623fa75dc96f04b225a26e7c15b07c93736023918098d331a452d4d31a21644e41884c6984b228ca629cdcf0a7a37323d2c025182d16fe172807520c909b617282148183190432684af04da03042df87a50bb63dd453c81c112f2276c07b8ec91ad615dc7f98ae914f51e961658a7905920afc52089790b4606dc332917c8b7f030413684af0c9219043268a590b7e176c53c86671d9215dc53d862d037a48822dfc0c104da296490d8a791c1a25e41628a410b46296453c8667245d030613685bf0c820304629921d0f49314e06085bf04da076c605847b08f23ac4629853506ea0d5475d4c5388fa3e940fd47a59d62024c3d24c0b9d621e961b18ce0818316fc13687a518160302620c6550ca60a1414182e101c6069a605c31703b629de0f9853fa3ea455a060c2bf0592076c25780c118d2314c23e8d31240629dc605828f1881030618b82cb05920afc044853f2326233c4b580c12455464e18b82cb05920afc04491930182) (q (ReplayFast.packedGroup 6 0x27b293cc1ab24f149fe10d8c8ca46b022c91a527d8cca49ee045925aa4f303dc09f5277851e0a446e352758c82193416585daa42f485c939c25504c2247289cd13924e309541308912a4df1b1c8e7526d8af63c22930c13501ee2c5291ac15b1d7948b632f843d08cd489e470825d134d0de60db8378a3e736a48f451ef830a1e7a834c11916f51a3e02986818d1e1a0271bc429084605947df46e78dce38da633c92904ba2ad2373c6e718ce022425681f903ca077c0fe9069059e0fe41fe91310bbe269c5668ad3023206dc07f914d224144c62ef8ab4a0d31b9c6338089095a07e412281e503fa192432986410c9a0b440df904900f605243d481550bbe2b64505866521153af608c80f720391b9e63385330dce0e12558c1b722251b9e373825f18ce022425681f903ca077c0fe8ebd059e0fe41fe906922ae06a421b8ab122621d7c8acc66908d544c635186fb2242269408c813ea0d3033c83450cb8cd2118a834c07b04be091412081df08fa19245588c4105e60bbc0aa9068a1672d1c6914ab193262ac40db843b24692d5e5ab922ca03b06ac80e813e9d7b1b9c12f8c67011212b40fc824503ca077c0fe86490ca619043268ebd037e412403d83ff07f605243d4815521662adc834c66920d142ce12f86631566198c12f9069a11628245039121087641a437f508b83624106221902295672ac4559857b087647cc87a50399a8208646934ebd8112319c25681f91d7a07f27aac4670ebe1d7437d86a9054606141f24ebd83ca0b4271bd1a318cd1b9e37387769bcf15ec2e246e798ce022425681f903ca077c0fe86e7059e0fe42ef8a3712de295433481b722b24482373c5df095a07e40ef81fd0cd232d409a86e6996b25bc0db896f146e296c334911298cf3084617cda923d22434616d0cb14b1309e07b817a828325bc4b4825912f104ee617825504be260a044c08902820864113813b03ae11f432081f9184e02b412081e51e4e319c0e1904f1859319e11381d703f208641208f2703ca02b417d80cf090211fc23e86550ca63104711828d051638dc69f9131006e2df2617c9a704a2262a616cc4109aa4982613c13b184311ec23c908a97d3011c3becf472305150e3a2813289ab00dc91344b788f611e429a81c3057e195482043798cd2150c2354141827602240eb847b08f207f425b814112f20b3c164837f14f2379c29a4141896e02240eb81fd03f2077c0db814105960b1c52c8a410cda0c4438a86fb22420fe45364141896e04d41bc84b714f202240eb81fd14b2135415f81408e83171487a85a314791cf6223860e8e77110453544b78bbe12da35fc46b0ebe1d6c37d873706e630bc53044b78112075c0fe84b70d7e0b3c165896e8d7f02240eb84b703fa1afc0fc81df0c8219a4373904f12f647bc4b546e78d7e25bc52d8a3707f60ffc52a8a53224215ec37b878d21e91afe15f82c512dd18ee24a8479004e076436086bf0d221b9c0298265007e08bc0f844b789aa04ec04480b908f6125423c86691f4600c425b44d5811204ec05c847b092a11e401384b783b21afc373903904c911be859813e8283050452042fd81ce069a16acebd19c6335c1aa8cda840f009c5d180471ea904ee04481d7012604ec793847b08f207e40fe82411b52084c15f9152827702240498c21121a075c32081fd027614cc518825714b2413c15f82cb040b25e4520853f14f104ee24a80890126308448681d703f2077c23d84790a6a297c12081e514820814117813b17b202fc35d86bd0d9a1a0c5cb8c2d2306309a09dc08901263084320849503ae07f40fc81df08f611e429a822f03ca04ec52c890d14be0904520820505fa2fa46598ba30d7a1a0c26a84d082770c3482782cb02750816050822f0a2e1df40ec86bb0d7e1af436686e70d06099c10280bf18ce1d04265805d08de081a102c301196a34343ba84cb09a20dc423784b70cce1cec39e82050df618ec16a829e9f8b04c415d4c2188f61904610904f24da3c9c112825504c249bc1208fc511a20bc4474891f03564962937c1d703f149b661083850a66075c0fe81f9057e0b2c0ef9139242e198c8f7c5a3096215c48edc5c50f2a47bc3c64c2fa21628e2610c1d723b63c9c6d4824103f11df6013802d17f11a965288263120904ee4bc890d148229e413381b32216046437286ff0d7a1a940ec8027006204ea3a0cc2f0482308234cc27112010bf626c8a310a66297c05081d703f207945208a5903720bf40fe84950a2e49b44bc81190e821b3435d877d03b2141401386988e831dd410380630e81145628a80c2a39f12f48e7526d859e379c53c526b946e098c47f52699e0634341ab8ee8a407039c90152678dca1af40ec52658cda498e0de8443206b40d423352619a7e497e1458e22a4bb19a492dc1b10886056c8114c0183ae3004607828b188505fe91c842882f705ec0bf817ca4b303dc926525780620762380c70108cd4956042924ca4a7040c7f15251835a1114804924d0ebe1d7405f90dd8d461aa486e524f830a05da7f6c26f052d357622290091fda3572926c44520123de40be524b84be098449b5245a23a3e9612f8261127d03067958b5a8113030404486411f4a49147ba818f03f607f47d6cfad248149265558253129d3eb623d84790caa19341208fad1f89491e29e8ce0a48b) (ReplayFast.packedGroup 6 0x19045158a330b0e18b4216917ea34706ec32f92550882119c3b3871921ca2742391c17d011214a4391825d04a6260c7ecd29d13c91c8e0be80890a521fc40dd86650fda1d9c38c8fd904ae274404287229fb306ec2948311145513d633285770f0a3eb42e285cb107a210427a859d0b3e3f627d6c66516db15dc8fe47f5946a095c52e47f192d2095c4b7417d96da4a9c3fa817d0fe2238c0db88f9011603dc221925902f6254c35386a905e21c0c3ae893108ce08040ad862f05b93d167a285c48fe32db43fa817d0112149c32487f111b22334620c6650362022c22184670eb61d7439b86a90f1641fc5d3817b07ca422c19d88df020605544728429089e236a3f8cb6d02fa0224294847b0c82193404987f1057e3dd40c782b918820b7c1084c41991612b492047f1836e14fc3f888ea96db022495387f502fa243c2938905119e1924320864d036e14fc3f688ff0eb60afc39b8f75174e41fc0c6818f12160cec15c88e708561eb462082f1122127c615f85c50b46234a3fac08902fa14a447e88d10a521fd4953891c8feb06dc29488e90fe3022c391c44323dd05f60be8253011214a439187f1254e26323f8c17d04a6022439180f482b3087465440f58a4e14a44c287f10fea145c3328957018706ec050808708862db4233875d0ec21aa4288815901ea030a358c65b0aee140c226817b0d62183a391c17d04a602244f891a30366094c293852901ee4a1c04192591f5a4a6454c84430e454a1e07b81b3017e4a1a8d1c529254e27ba7d6c529254e2aba4f8c17d012606cc3f6875d0f16094c04485290c8214fc94e89e121160afc4f88f7503fa07ec284818f1f59422e33285030aee110430747ed8cca11aa3f4ca69149a10fc845417da52e02248d18955254e25ec33281bb0a4e25c43f687e9013e145c042844308ce2db43ad875d0ec21cdc354851120fe030c1a080f5808e05f407a81010cfa1a348b351a38112149c8d189d3254e4a8c4ee52a7a4ea0b2c952c4af03f94a8e23e86490c82145c32686650a7e43444e6833b067a0afc4ec8f75031a063c214842b05720f34075878108b5468e07b8085088606cc8d152a1830a417c0ba529fa006119294ec66525114a6e07b9250a1bb02fc86e4143887e06cc33291ef017e050a94bc0890a5225a429481b3252e28d44e58085088647bc51992998b0e49d28f7c0f70cca47bc87d52978a52272c92ac1b301ee495294ac62d085a1192949c1310579437607b9009088a1d7c86e875ca50f110c8d1525d81ee022c8d1d05f02f9455e21583cd08b5422e0ad8cd1a0be1032620c44301ee180480492070eb61d7448487370d5241fc5d3840d0676242c0aa904a8e471c8c0614c2981ee022c92646e7a14a421a044c6410dce413c04444b78aee196c5b240fb8f2230a2044c6e7011212b432091a3243a03ec25b81f881f711f437391a30386190490e82bf015a310407d8cd1011212ac93a89c5017225e4256849503f2455c0ef824100f613540938b4718020bc4332908b12c5468e07d8cd112f2468c91b4cd1811212ac37392750c82413c07d84ad08fa11ec24a928719a248740e182bf03f2455c0ef84b70482091403d84d520ae049c62082f10c564a4c4b2925d133d4a4e331807b04c2192428b8b471802131484587e512b21f8c4ad83010b46446489989610df610a43b791930bd2179c01087690d1a0162845c5bd21154a4609183e6a11740e4080810300b21a4c39383311bba086471845bd836216f4235875f0df646dc1518185211546de92d899099a34a1c1308255011212ac37392750c82413c07d84ad11c623448db88d308fa4a4447282f10c56233404988d50506110c045827119a14a468ae88cca50f1904373904f01f64a4c0e1928705e24a42949c6410dce413c07d88cf04b6468c4b44b65888a2d92948c95512da19a40d8844302b6119c3ae86a907ca01ec8ab5287824e02228aec5771ab942ce07b80ff1425367e07b915c81f703ec373808909564a1c8599275252249dc6cf853f14814a4689c853f242d4a3e51080f70176494456182f115cd4a36332853f251227f21bcc1b70a2e0de2945c53f11fe2734944c1b708d61d7435480f721f63e8c0c280bf02e544661809118924719a428b837911f24a2449543798cd214fc475892308d60de407b875b0eba43ec7d187370d5206240c2811b06e605cc011922aa513046488b52878dce02242569285857e07f293bd24914f146de15f81e503ed36ae6d5821b193142ce299838501f703ec32086e70386487405c8135061a022425684ab08fa125415f81f922ae12dc12284d5045e310413586eb0ef62d1c8c18b5681f7190437381c3243a02e409a830d011212b425584ef08fa145c93a82bf03f2455c25b8241048a1354093822f188218ac07d8c0096bb14fc4fc463b8a7e28ea07dc49516ae011c31d8b5d01f642cc8db87790d22014c01380291a3103ee02380fb00a61a4c1bc877b236d2d760238b5d207215ec8c08d59051a34625aec047026a03ec07f918116ba48ac1f1840507c20e1c0d0463b84ca18ec374869100a600a407d8d18968f2d1c85992771be94a0e5ab922b808e44f4595cb2b00a530066008a76a44324a44978119244147f630486350b89367e09a91fd2455322e6cf8c8b043232aa6cfc2250436367a940c8f704a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1048b881b722b21d7c3c886bf008208bc65a853f24d545c62ef8a5a818343ec022875f004a1e4402985c901821a3265ac0b9242604d43348265146e32d437190f122463cac8de4e2b9f3e034235fc0410d7e38aa7bdc5df13a138ae2ef81b70cd2295408d918c8d7f0794296853101121934348c131057a43f4318c1d5065615b424941e1921e14fc47f40418c62010488a818d223e1904827852d0a6214cc04486490a2e19a40f08971258e233c4aa92750ae216042b0897d21a23dec19d8fa283c3312c8799115035243ec1fe8d9e808318c42998c4b0c82413c186822f0a2e19a40208a6f12f62984521811b036e0c042d2846b0ebe1d6c3a686fb0eda0f9c1f48387066a0ccc34881e122411a46324851701424344344833b081e05542158a74808319a4318853318961904827830d0a5a14c411780890a2e38ac05c82650dc61ba47958691008225c44b592c712ea42942b890290ebe4a948ac4041836e43cc83390fb004a014c0208047008a1afa715c6690c6214cc6258641209e38ac85ac6490a2e25c44b588cf12ea0c0409185a30376028423590d10ebe1d6c19d874d0eda1a241f3840f02aa0e1c7d1c42b12ed38ae62586692515312e15f90b503ca1d92318c3f90c6219348b88641209e25ec521866907e604646258a688c6316ec3184af9a11a2ac2318cfa30cc619348b88641209e0c34299822f0a2e0fcc715897112d625cc318875b0e6e2be413286e31e564b22715c64d01120fcc7d1866322e214cc28b91d3038602b40688f9f1c564b2e0ef81f89c5706dc235875f0d461afc55881891c5628ea8e9c663036e11ac3ad87371f4619348b885330a7e23fc57c8a389f470f8c117926f07e6198c326917107c61904827830d0a6608bc28b91d301720994371867f1e563e8c4b8896b12e64b262bd90a49f472ac40db87ed14761d7c2bd80ff0f22171c89e8fa2a3a719348b886410cc6413c964896b12e6168c318857b23a54b263318ab111fe28ec0a189cca58f1fac3f78492a58b215c42c8492a2e30afc8b852c3885a11045748a5ca053169409186490c9a1d3437d9028a00706dc07c90031fb54b0621d8d2ca57b046c0d090f5077e43ea952c1b112a9498e0e981d121fd47de0db87ed0ebe1d3435185a102360fa4874813f066a009402950359b3e25cc0818954a0530f9c85c838704de15ba318d1591fb606dc4aa45cb885629ca2e3c5cb0c62171a3ddc7bd0f76124a2c5c0f9087e4a7a0bec0890a1d030e4878257146502268fb80c302fa0224294858b0cda06f4128854d254a40a45579035085a10ec574858d154140a60de866d2051162e044838323ee030c95e817d0112149c29486410a2e19349608253127e24d416780a70bb615c425785870b1607dc4a0893703be197c21e9262a5834a9454a51f781120e0c8fb52a58c82193416792a50bb547de8fb80c302fa022429492c104ae100c48752c1880628ca8fbc0c3257a05f42018a5a9703197c96140c381120e0c06144f58252411c0a980df07b62e02061c0c323ee13d2931c4630eb61d7436d878b047a087484351f7a57a094c128817d07fe24dc85685a107f624e28e7c1b111dd42b6332857b25811e8e33284410f4513d62ef8089257a149c27a850902fa030c3328537092a145c5288903107a210486890ad146e0b1404989d123ee02141aa8cd6a15b168c0dd866521a211ac19f875f0eb61e4439b91230b8a41548c184b90ae642b227ac0890186199495e8537092a13d412b81bd122240a622090290f0913d6332890314ba11040dd84670ebe1d743b387910f161c6427a40c381120e0c06150a58cca168c2e287950f1a1d8c39f86f708d6060c0c08373239e0a8a835c75f0af603ea061c0890a524af40be92c50cca04d42938517018521ae433891f122e1c6c835908a90cf19940dd825d152e1104852908a8187030c48b926311d1030e12e886b151e219c06189e4a58b4af404485290bbe28aa961c44108c54b062e287950ec610ec23152bf88824aee332857725754af60be913701114aee23192b98ebe1d743c8878b0b8a18d47da52b583624ad295bd2390855443e045910ea56b11943ae808b0d5211c2959c38708554ac60388212a55f4a64956c0f713ba4aae29f89cca553065c1f85299836e4a7c232818502321d7494c89cc950f2abc29f8a86a54f06dc951c119253d4a66354840ca52f15dc2bf8aa0a483197c8459241159d4a56852860ca50f1e443c58b6ca483111c2bf860e8f471e8c8454c278116309a8eac3cd08553df62bb8f2682fb05f41c180889e4f196c22081b71a63431c31a91d48e7b196c2ba873c97c33c9c6984723836e3df42ba863517c105f6391817d011249042949287242606dc324864125324a5c4a092a30fda24fc2c39294a5471d7435488ef011603dc221817aa52f197c2819296a53306dc27785091282197c94bc44108ce1d743c5908b210e24fc2bf83fd126d4a1e468825111ad49064819213119d47f633681b5088240a4872498381f205ea391c17d011214a432486410c9a1c8c8fe825d04a6260c54a81b3250e2a5c28485870bb618b4163842d07fa29fc9208a90a50f49544f251fd8e4605f404485290c92190432687f10376468c3fa850923fa095c52d85870bb618b4163842d07fa28dc5299241823203fc94f51fd8c92) (ReplayFast.packedGroup 6 0x1994486928913b5100621684330b050e7e0a184010cca062c020808912f2233c4b487eb0fde255429381bb013e3f8415f8971216a0e7c347875b0886119a347c3030c9a1cdc7158689022a0fc2200c3c9057e4aaa1e4c665259d050e32081431eea06a41e4890f12f629a44ee843f01f211943f4875d05e21aa453e90dd02f50f2632081431eea063c0c68665031602243248517080225e4467897312aa149c081843f0af63f6c7f189710ebe0574868874912ee0cec95983c888030434332864d1b3e1c8c202840113b6205c40989d51fc215ec6b7856107e110069458e0d085a10cc5338849108e29947f083a50225050e15f8143121e25ec53489dd148606ec07b843f2545050e15f8665028625544ea89cd03c306dc20041438cca050c4b9896b20d63f6a0a1c63b028607820dcc65b0d1d062e0208a750372062c1ff8eba8373010453a818b1d76100c0208a7522fa31a4334857b23a61e54377804114ea062c75d8c69219a06e40df8089025249ae0a9907b03f9474e3b1843b2195433616286ef8b8a168c3774a75808206e40c58641223e14bc827896b12d225544bd8669036229d44be82f112da056c235909584e21d7c3ad86fb0e0644cc11882d894eb198c347c1b124d5062e866818a80cb0c0c39b80a720aa41fc344804700ca1a3a0c5c04114ea45f407f81b70cd211ac3af86a30316425409f50cd87fa062a7c8c15b1f21425608d83f923a526ce0db80ff087a26ca53ac18b223e06e237ac4fd1f59062e0209095031631a429f86ef944e096451b418ba592425429b804101124b6451989dd14860c0c0db811901ee4b741788a4d02b609c453a92a50ae22c4c37a86ef03161bdc11a829c94eb056c216844f081a29d4353870321994b7e3348ed0a5bb277407b866914fa111494552d9a12a4b6296dc4dd0a194b6695592d78cc64b3a964d2c914d227743348e0ca593198c84a81b72592275420089cca593198c706863a8e471c8c5358e0d13bd1c8e0db872324d6275284ac0412592425463452d583a2075415b52d389ce2cfa968cfdd0b8d42560208663212a4b3e07b92cd88864a2a964c1b92587190429752a592162ba2945c1ab08ce1d7c3ae86a30d52493e927813ea4d71114903c5771a6105de0db80f702ee061494f51d3945e096452a51a584b2272a8beca2d04b2294a485c4dd0a1d14be15f921c837306e41fe852e8b073db4485452f8082485c33186410a6e47cc827917d234a160c0db928901ee242408d90fa8a5714bc29551a587e606e2832c25b145106e602086410a6e47cc827917d037219a42c18e0d887e03e47ed875d0d5210340c290028ecb09f415c45839396096c473440f9e5207f20dcca2d04b6241a020c089008206e41fe852914f2214442a8fb10c8219342078979209e45bc1fb8a591482474c536440f8a5229e4332885110aa3ec40db8e0c837301040dc8089081e14a48328529223e296433683f9037a1d942c1846a881f14a4020808910a221547d886410c9a29e42078a6d234a25e4827916f14b229048e9c1bd23a546962948a7914ce29b408d85a1036e1994852440f8a5201042078c2387f625e2207c5290082299c044852d0a62193453c8665036e103c52084018232168c85241b98a520104044885110aa3ec4320864d184646944bc904f22de296452083f714da100453c890d0372474e336846b20521d7a8d2c3fd0a5224340d9885110aa3ec453c86651c1b1fb43af83f314da38348148a409c1b312c706518d8cb615d42e250018f2a1e3439f86f706e649bc1514c23811201046118529200241962018978a00302240208c230a5224340dd8a6710a221547d8900114da046c07f906514f6160493a8a590cda43ea832c0ff0a520104536843d240d4006044804107f2308a09ec43f01f21194800813c984714cc2948a5f121a028428b8a7903761994235875b0e6e0dcc3b387190ebe1bec42888551f6219043268c2312f2413c38d8a58984729e41178135184610141f1926f22162904098906521f9445e0068019012940a63c890290ae243d2852c0ff0af63d12832c56d057938ae3248517030e05540ae837112ee0cec1d2842a8ecb02b40f282c703ea1d947154ed1823206dc88b49758656212c87e88348d7f0e8421146a5815a07940fc8f9f1e520344003818f20ca09f415e46918a7a3b42207c1e50d21010602080890d7e103c8c690a5080614b429892c712ea32d44b581bd22b21d7c3b387190d4a40a2852c40312dd1a962c0878512f9103e35f8041231a177c32680890a6614c42968529081e1a9405c8669045e25bc5288a5b04ca29548b786e3146e3cac2878517214a15c481492c30ebe118a352d263254a124a207c52d0a6214cc044864d234a1a9488691d322de49ac2d18669081e098c0de890922b21d7c3c890290ae21712207c3010cd2192428b890314aa06ec05090d10246456419d875f0eb61d343b6868907ce055420783870856295a8c6c0410d7e0fec91446bf80821afc65a918d01124a2c0db866922b2160e3af9263254a3ec487981b721f6177c2c18a36a54b177c421528b996a43cc93580890a6214b48e981b722b21d7c33490fb0bbe160e248852d0a6229542c19028a3a71eec131883f907e210c249518d87f21afa2c1c843092603fc2c18a52996b079416381fa8d7f)) (q (ReplayFast.packedGroup 6 0x3021b9c52900821ed41b987cb0fe344744a78abd138a046494747cb86e61ed429487cb24651f6e49481190aee254417888f7244203dc8a647d58232168c91847cb86e61ed405e85290f8e265c2d186650e461d7c3c890290b8a26f42bd83f3136d1f1e294928c86e71ed4020826106e61f06471892b0cd23b4447c43738cd20104130825f0f6a02f4299822f0a2e1f0446b89210f8e24d43e581b7023243c43f6911321f601143af875b004a1bec814873700a62dec93783730d1a035405147c18cd2010413087b5017a0de446987c111ba40a43af846b0f9306c446647c191a6168c29988d9045e145c1f185c713e215ec1f988da8b8f1e543b1846b0306060480043798b8e06dc33482610a661fb429f875f124e1e442d085c90a7a0de22e3c3f3036e098429987ed0a7e1d7c49287910af6171c29e89228f6b14a40208c4b248a15e632680bd1896079429485330082145c06092270a522f54294804104ba4a7450540c18cca154c12f826111ae1f1c49a87cb036e1fb43af875b0e9a1bcc3c887370af224e42d0811b034247dc95e80c08af30fcc0988937057a15ec07f8fec81830fa487a90e921f6035c3468333066a15e4012874301461da433e839b068e0dc205ec0c1011202f49318fb10032003429480410f821eca060c0bd0f6a02249318fb1017214a411780410f9203042ef889e8183199412f87f910fa06dc3f685a3023243c40608ab08f93498c7d887c3803200343e0c0951ebd1ed604480bd24c63ec40f2800d01123ca40fc47b3914e097c46245cb8fda168490640bd8a52010404480bd0b963ec43da80410a521eca3dac8c504c21f7a3d9c7b3110214fc40547b384c21f0c29f87b48b97172c3d947bb8f761f5412e889c8f77097c13087c88f67230c13087da8b97172c43f853f1011172e13087c10a7e1eca05ec5290c9a312c05e8fb107130e2444f825d0fad0e2612f82610f9903ce21683e0817b074c0e881d5205d01960db865f087a119c3ae878b0ebe1bcc07f857f210e089c14c40418082100c05e404181e601941c18089008202f403283890c8219341cf87f5036e172c3dd85db0b021fc432f843d08ce1d9c38c90e52346240a3ddc0bd00820b1c3dd8119139e28da3ddc0ff036e10ec94f45cb80ca149429180890f7620fa1c4c5250a460ff41659115031e193493a91d907120ae42e59115031a49d4165858103f60be40f88ff71f4d172e8ec84931e4207ea1c4c5630b2e124c00e87808317197c21e86e680cb02f4201806481fb0bc4525406580ca03ce1fe80bc80cb062c4bc8a6707120dfc0c580410b9602f41fc8a6d0236296433681b51462145c52f80b910a6213c23590fb20ce1d6c07980fd00c9172e88f80bc8713062c5338979017a0104044890d185a4454165818d031e0e244ed843f01f24a621c4c6550c92194c320864d05760ae47e0897914ce276c07c885510a21924320864d07f2176c53683ad0ac6124c2cb810d09ca18a41c485ca81f704a4162926a817b02f41ff80fa92e306bc18840fb92e203ec8b849cf944e095c47f4723837611aa096cba714ad03ee05e872312e2273c02080890af6199409680fb139a27442d185c50f2a1d8c96040fb8af6199421f80fb1fb504b629285230c9a04a41628b9f05724b54096826f13b2205c2498f1d05e527662bd866502063f6c3af86f3052d03ee8bf875f01f628da4e7c04107061fd24b8c723226e02f2391c0bd0316190453c8a6712e21c8c52c49718cca07047ba82c11482168c2bd85c50f2a1d8c7ed89da90b305743444857890a122429a484781ee20ce0d5868f06211eee2928523008202243dd883304ae20c2419c5250a46010404487bb1fc2095c41947f594a628b412b89068fe31fd448846bf81f206d422587850d1f1c5438b86a30d5e493a0bbc1190b463d1205ec177245202f40c586bf0d1d1fae3368e0c8fd3113c7b64749865643f4425472394ce10ec8bf46bf8cca05dc90992cf13a105de0c58041011219240bb897912d21fac3f7897b0a4e3f8433289710e460bc44aa896d0362056c92989730886119c3ad8737174e41fc4bb833b089e1afa391c17712fa4afc4bd46ef8cbe26ca0bbc177017a062c347c38314f105de0bb853f255e110c4e645eb8ae22ba20bbc6410a5e02f20a1c44302ed02f602080bd073e050c7a04583a1ca15dc8cf4143808202f4061804102860e7e3f888ce8187030c52d417f8a8224420a1c041253a274412b89ca817b062c02080890c8219340a1817f146629e442b8859121e25ec04f85271fc206ec2c18f75031e27741cf8a6106060ae4137827d149a056c1f98a6f023602f45df862f0e160b6a2c1c2bf073f25ec5218119255a277405d8a4d05e2494453e417f82860e7c0bf44018cca2be20bfc401119e062c4bc852712e201044b4809f0a4a148c3208f7512aa063c0c681a90cca022432485170c9a4344235817f06761d6c4be82f112da056c84a896b057242bc31885eb1f4510063208f75031a19940c580890b06148c292868f11ce1eec07b840125151a3e0c586411eea06a40c685830a4a149c291818f0cca022432485170c9a05fc347928905e2274c4e790d10fda14fc19d875b139a1c0c15c826f0c623d9c21589d88d1f4a244ef417f8cca192428b86010372274c86892bb067610b40bf91008b07) (ReplayFast.packedGroup 6 0x464221929e80cb01941c1816e846b01040448d3723f641ec645406582de0194020837304a608d41e4853f11d50a8e07b88ea846b06dc293804104a6190428b864d05e20afc7ba818f0576077c1e488f111da029c100823d0dc21d8c3f6416f80ca01041b9825302860de433281b705e2145c96182a30eca168c3ea87070ebe119c216816f14060804138911920d20b6450d86ff02aa1d3c0898387073a446c50c416f836e19943ea875f08ce10b436b81190b460c0c07b8631027e15c434f8ae90dee13bc8859069046208d414686b302de08b23b2c665259e27f2151c665036e0a8c2d18119214a284c3508ac0854727f41518aba86f3199447b81ab0c82193407b928b085a10cc1bc894d057e3dd40c6818f05e2044c3d682b88c6303dc0d585c51e8a1e543c781850d5e1bc40b98225053101961e48373028618c429185270a4a0e0c03245798aee199469840658082022417c8665036e094c18185170f6e23ec3dc88f109260194053857911e623ac2d181190faa1d7c3b786b308ce178c0aa842d1eda23d2318c6410c6214bc7be853f157d18c6020825311ed15e6320864d057e09f47ba818f05710dce05e83c906e615e405e83c9028627b429389e70112149429186650c92190428b864d0a5e23a439190d1057e1d6c19d8f750e0606340c782f10572278c13786311ece10ac4f547019a2a08746924579817a050c2bc83831efa2ab22bcc143017a15e41b985790e011c3622290211ab51c060dc8a868af315e44f680890c82193440d88191fc20afc7ba818f0eca0be22bcc57900820224320864d057e3dd496a818f05f20ae416f827d17363f847948019011a322a2bcc1b915590a8e3328578828702f40a1804104aa097c15189e48bc3087465942a38082097c12a80bd02864b5c54a4143854602f40a1804104aa1904178870113de2a34297815b0bc22a12380c0bd02861904297804104aa4b5c1b9c53f13c10a8e05e804104aa0dcc15146b1889a03dc04591ea85472abc32e82a313dd1a96273821086e702f4020825504be0dcc95f8a9686e719040a1804104aa14bc1b98a868287485c020826104aa14dc8f986a511d206dc320864d0a7e456489c875f057e1bcc7ba818f05e20ae448a826f01ee050c10c82928d4b010412a8261123e0dce0db866306e64562350c15b0bc309c407b8119035604fc75e86a1044a1bc414944d581161ac2218c227044a32020b0c09117c1050e0d8815b22b21c3416c40c180723cea05ec529028602f406085df134d03062948143017a271406080410a523d7c03d89630cca06c422184670eba1aa43c58dcf2116267417889c6817b050c2948161017a484c56c43a5a20e441205ec1610286030405e80890a521ed41688401226105860608161036e050c2948f5f00f60e9457382f114422b0c07b844302b64a8480e43a5836e496451041618182010405e8143074a0bc433285290a5a02247af8aeb121643fc0ef8ab1189605821d2c1b70fda1d743c58529074a422c51143a5836e1fb43ae86a90cca0e920a1c0c1017a14b429980410c92097c3348143086226c44d48f5f00f6415c26a82f112ca496c4cf44d592ca27246ae870f05f215fc4e0816b13720e8421544318082097c21881430c9a022405e80c10d4a2adc96f8a0c886303040e18143036e19a405680bd0a5214b4020808925863d7c7cf84d5121610c41788aeb21fe077c2f080f7162a27fc5028585023209c4574829d085a1c022f0cbcd0b7b089c10c8d3e886314b406080bd02863d7c82b866900820a8c0db80410c92289403284ff0862285450e83a1256d0a8e0db84432042309a0a1c041017a097c3e081430546264c4ae804104be19a40d885a308d61d7c3c890290b8a26942bd83f313450a8e0a187c10cd20304294852d01123d7c03d8f9f12160a8c1788aeb21fe077c2f085a30b7a256c89985eb8dfe1bdc3b1878d08c6171421685ea8deb06c47aa45bd8362168c334846b0ebe1e4489185bd0b8917868db895885473d7c03d85e1054643ac95d89668547168c33481b121d6119c3af875d0df61aa40bc818525960a8a2f0d2bf1331050e020825f0f8217840a14579a00606142bc4143836e1fb43ae86a905a210040a189f486e71d743c5875f0f220dca2f0c7c10cd2030405e85290a5a01040448f5f12161bd41788aeb21fe077c558816185e206dc3f6875d0d521d6c3a98533074a27cc4fb85e113f21614574842d089e05844fd46f581821f040db87ed0eba1e2c354875f0f2219a429f83a50dea28023e0c0c1017a02243dac64d0d4917860db87ed0eb61c0c3af87910de615ec07f92010b8a43ec10c86350bc115e607c8fe2874b06dc07b90fb030a05cc03d8f5e86e713fc5b640c18a5201040608373223a312c3f8437381820dcc05e85290a66010432486410a2e19942bc87b511c2265c4d7825d0b46269c7ba818d12c6020c39190d10a761d7c19d89bf0e9a10ac1c383a5252226f23dac57901820dcc29480410f6a100463347b5836e15e433280c10a521f1c47b8379925203dc3ed81768183010413080c11f4a312c3e040c18082098412f8373017a1924320851701820de446b88d31eea063446685a30cd2457447282f111aa056c88c925311be236c1d0844f084d0de606083790081030602080bd0a66145c3268c4b03ca))) (q (q (ReplayFast.packedGroup 6 0xefc75648ed91da301460383bb181d23b647683c7077a3182476cc57077e313a472c8e51fa523ae6a58d4f06a6351a472c3bf078e396a471c0092355237e61c8c130442309246ec1b120c103d612080f48f1f15b43c748d980623012469c4a11f09230e0d8886a914b422421548a39b7238641108e7e91432f84020489d9b66088470a4881a19e41fa435c66910d521fe33481b72035005e0058017012921ae280901a90cf362c1dd8d76881b0574219840c90b3110c66248559eca3532429c669203521465d58464909f06ac84d483f837a19b481b480b88520ec2404c5770af62b4412b8aa28ff3168c3fac66524791d4633287508fe313941ba834885b72dec0c282da8fb7113c31647c183761f023e5c575087a431a3cdcce71dfe1e6c1b283611db11f1e5d390cf08c91f0604290408f7f0fb409947bb8f5a43f23dbc04903c502ee07b811901750aae0fe82ab03f11ed66009283168d1e363c682728f6706ec3f647ab837a11aa3d1c78b0c0d0e3632a8653071a3fd40f84795a19e119a28ac51508cd172e33285ca8f1f03ac1d7477f8aee15ec4a4476f835603dc3bf42bb9eea063c15d4765884605b23a7c44525291cf6255850a85fb195432980e305f91c366058ec68dbb199c188429d82320a7236ac4fd1e1d1ac602391811d651a961ab8d7a8d4337dc2f5cd25051e37222e3c563050915061468d5e87cf12e47a943c9804e3d5a1c6c04d01f50e260de81b1036e257219ac66925150cce0c7921e865f03ec0fc432d8af615dc4dd427d81be4494247828481f7195432486530c8203ea11ac4e5069901ae2b18fa080d301ac03481a6816f001400380b682df039c170828081eb139c10940bd80ea069a032c5df0112010405e864100ca413c07a87bb1b520e247d8864d22de14cc117816f04c23e9449a89210cca098411a90290ebe473c8ac42358b46199413085171272171c1fb85c50af6492a0b7c089008202f43208065209e03d43dd8da907123ec4326916f15b2319c49e85a30cca1c8c3af8791205217142bd823481f73f040f840f58bbe01940df808901f6019405e8641209e010407a816f15b22b7427f8b810eba1e2c1ff924082df019407a8641209e01040b787a3157108d656683f715a505be03285a30c82413c95f83ff215a2b4207ac0f500ca02f4320904f008205bc56c87b3156e2a54056904900f60fec56a85a5024601042808533158e02244518fb10aa62294450806507fe2b3c21d90cb0ebe1d743a6873307ce0fa41b4836b071a0cd4199833f06820cbc196868682df01940b783fb0c82413c332823507fe2aca11ac065015a412404480bd0a5a143c7cf85a30c82413c1ff827d046a4b2c890427d8cca17aa11ad0ad159105be07a864100ca413c53f85a300ca1904827816e81eb01940df808901f603d20a1c4bf03f503d63208065209e02f40208255156a1904032904f017a010412a8ad90b46190482790ad07fe2b3205ec5290c82019482780410112195432486530c9a03d41c1837302862e7c1629047046a02f43d5827d0c82413c17942358c9a411c13781df0a4e195432486530a2e094c12889350f9a029c3d5827d125a080411e86dd0e0a0b640ad88ee8287050c2ef85290c82413c53f85a302df42b41ff8a9082871904827804104a6094449085a3215a0ffc49b40f58a521904032904f00820e0c1b985290c82413c020886b04a6094495f8940817b21b412e87be80cb190407a804100ca02f411a813b0a5e05bc044851702860bc435283c91316255c4c0897f0cc6056c2d182712232494c4c48987089e3c4c485850108863a7a1e4c51704aa265c4b1899d0b4609c4332820102b6446492989bf136e113c78984431c4105be4e282551319050e11a864101ea010403280bd027614bc0a1898b131e45744ab414384aa265c4e389630882140c32f81b12012022c5b2924d207e1d7414886350daa08b411886f480cb08d4020854104a2050c0328ad90792282a032c065046a050c07a80410c8214bc0b782f114422af43508ac280cb08d4020854104a2050c0328adb15b243dc79340658c8203d42978235028601040328ae714422af408c86b08daf038408446b3a1ce07c2318c015021515060a180bd046a27b40a180bd046a2aac03292651525112e07c844b0cbe4a2a11ac38301eb03d411a804104a6233411a804101ea094c471825511c2149c46c8649188103d605e8235131a2344020826101ea262a1bcc8590d3d08d611a80bd06f20194020854104a6254c47c81b71851150605e823506f2019448e80bd155e49544f7437980820dcc1bc80890082094c1288da90a46149c32481b7128224d428987ed0eb61d7439b878b174e41fc49d833b11de140c220865b01161c34049873d02aa34248ea893686f30de448b891f0a8223a21bcc04110ce0dca11ac0bd008208d41b983790c6209747ec463186f202f411a9213122d0de602080bd046a0dcc020825104a60f24477437386e6247412e8a9486e7094c128893e846b050c05e80410c9a019493b8527036e08d44f7891d010603dc54c837303d6063c1788a8d05fe056c0b986a70d12046c08c8aa5150a3d2c3d683f086e724744f780f7057e2a1408c80bb05e22a3211ac0650082094c05e88f901ee0dcc17886a51262080411a437391f203dc0db82bf1256) (ReplayFast.packedGroup 6 0x60c065432d8602046435a429f88ce0f2c3a3875c852b10bc19e84672132104a116c3551e6100064b98295136e08b44dc8677059644540c880010ffa2004049829f130e382c4c6901303d226fc8e382a1895a07f214fc95f0886000446d8083052a26dc11689b9013e094c86d8cc5137618a4315927522690a564b9800111b6257c0418295130e110c58742958002236c130895f010606b4280844308d23e34428875d135a145c39980b506d20cec1bd422d8002236c11689b712e6257c11cc443209908b61be895f0886000446d8973010606b43f6875d0e661d842888181130e19e43af8791189626542d186650b92382c277836b0b8a126429b89ad0142145425a8189a14e1e620c0c253013e031a000c00112e504861478dbc8003060400081ff015a092c09082f11336447c4dc902b136e198c032851721fe077c625899522661bf43c185010a8d04860e18181000207fc056824b0c823dd488f806521fe055c4dc89bb0b260cb417c8aaf1cfa07cc0908dbc830300044c382011562266a090c10d1aaa087c1458ccb1c8e238c15f8f6108b20a142fc84891eed00060e18001063a26e409089bb12e6070c4af81811eea19e48ae89b683030afc000412180020406339852e8003257c18287fd1002265455589bb0ce600044db82f11336056c13882d90e0e1c2437d86df217226d422f810105420a7c0c481df1fd2261c88f81210302195c2d985af1fe215420c0c51700ca08e2090c617131d04064ca85a3223e26e2000d11f12e6265418080b912be1ffc3fd89b90b46198c558899b02b609c416c87070e0a1bcc37d913316f6077c0908181098a131c1bf81f9135a075c28e829505261e9c2b981010bd21da435c868d0e3a1a2c000833116b6095461a418193722654558899b04e2257c0ad897305b21c1c37d8b7b03021c2436c870b0d5e1e4433185a30b86022c280822d052205ca558caab05e226ea557c44d12bd2ab624d91809557447c4af81b913712a9623c84850b2d2a66334908e817b083c03880bc8a93096c28f86690a9226f248bc6691f0626f2477c8ef122d2a5e3c790fc8a87150c0d34481891a1204289455f83ae280c2af4a958942126c2528f10923b126c48e4a93a1de29e42818ae6951b122c23f850a849f074c12749c39fc215423c6ca8d176e270c5a98393006605c424d83310e3a1e345b481f317511e365db8653034a117423081df0f1a016c1a58bc906ae0d540338b2117b6469c5bc4a8d93862d4c1c98bb707662a341de8a9317b91e365db89c316a60e4c019878d0642072433e804917852a4e8f18bd2950f02fc3be49c3976e2a1c29b8b030952270c0b8806120f22e8a543cb03150e12a401a89c308c20e1405c8f56951b0f1c1dd901516752a1e0238bc293872a1c54989c3151a2a4e5bc821917152a365ee829116762e2c1128b2100da00dc04a4a8797b6089c5c5478d81ae03545cc91ff17a51e1633087850e2a4a1c38946e78cbe1b9a16dc2710b46179416d878c950b19e42a842db8dee1c0c16d4313937a3dac1894a7f831e3dd21bcc379027d29d607f81b7027d29be18585310cad29960d8902282d305a40b2801e94c317c421545f982d641422fac5f50bf2124a318c0070c61297e01c808c94af120c2874a2587aa3f1a391c67f2279057e3618ba280c71b34031820902be19f225ac0a109a2460c2658665096a2d9c39143e9a2b242741f4473f814e1cfa369c1cb0da5288e25591648a5716042c3852a94430c242d68656943b01e48e04a1b8b56176a50ccdab044a086465b4a059e3207c2501ca0305220a346ac47dd85ce1f72501cd19051e3702500c567050527fe23e85b893fb27f445a857b119527f62bf8577116527ee6c98d7b06a6361a4fbce7b1cd60d7466245658ad2159432b49f587820f1c69049f39e6a460a4f8d1c31e6627ae058824a93cf137c289455f9afa0a2c7494267a4ce099a2aec55f0aba195a4ecc1ad010605e24e7c4af0b2d27262f982ee938f197c21e857f0bca431423149c1814e403a2d4c5a90b4e124a4dfc6751fe2169c2c085da8627098c18949bd8cd21c8a02cc66f0c59015e636828f1911000602c800100ad26c64728edf2435093e0e8824e8e7f148483f873f047526be0948152926f24dc4d7826304ba299a49bc9b1126d253e4a7825d14f126c64a2825f120d26be529924b159923964728eea934b296c7d28ad8927324e472e8e7d078e353a4cfc47922e5182e330860b21c926662748348932f137c286498f8c9218f42a84789885a1e7239fc73f0dc119ae09b8170862b19ac3c483148efb011c29e84970ef926360f581911e7d259e334865f15b5256e0718f2c92a3096c849492d97c224b2498c4e7126123ee25488fa91a713bc469494d8a4241524a0c4a317b124fe2db8fc4874f139482b412b82560e9a1cbc327072d24b66ce892d1c36087c664493d89ca0d2249dc3bf19d1239678583bd1b31215647288551fa524e649c8d550782351a49cc3c50786398a3bac0ad01a11b4e26d86d30ee921463348850906719ac4194935a1fa1012498c4bf218524b66ce82211c35162e0d8858a925706dc94f49259fde470a491c23120e924762528df4922f35846b783bb1acd23ee250849b1be523d624e84a309523ba2478ce83078e354a477c8ef078e0ef476048ef9d6a)) (q (ReplayFast.packedGroup 6 0x4641c047a38b460e023c3c32b0b42168c45347558f461d7239cca990f0d1cc67248e4d06aa394a391c5f908ad1c3e0428b0e80bf017c10f84db041106760ce86568c6716b415b462f84621b4a306cf490845041608281d8897b1c8c38e444d885a110421788cb10fa22fa1f2c4bd0f6d0e0644290fd1175060e12a886a822b0e041bf811511520ca419583e5113617e443e844f110e20842168897036211943ae86a903050f9644a809110da10bc19e8ba70e721cdc3aa875b10423dc4317880487032b241c0889f0f9a024443683e5085a1cc45874381889a0e022d5c32906562982226c7cd03761134216809110da16ac3e3889a8b5706ec2168329065617e44438821010a418a226cac907cb02441948b0320ed0e061be8894822b20843008115151a0df4226411587ca113408a8381113d11360d8865f089a0244436832906562254233875b0eba1cdc354878b174e41fc44d85f9110e409c1ae860c87cb06c432f844d0c020064006832906561f34047879b08ce115c3ae85f90d5216ac4434115812221b44a8837f0f99024604881150f86208445483e5113e18cc44385e509fa26fa319c11501221f0c45483e5113e2c8444a882106520cac2fc870f11350f9604881150f8620840d8902b03fe22a4194832b0f5e221c2fc889b2476210a196c82f05b6207208ac0910f860454048847f09160e0c287411590422c8444a8091015a006400683290656210c04a808b0706227c2808cff067a226c44c88a4812302443198115065a0f94415842d08fe0064245800d0cd21ef441782f10c5608547948817011a24b23dec7bd222a4aec41647bd83821f9c08c853f136620b41fe882487cb11fc29491370fce14fc4169115226a064431591c720250cb608a80911896207208ac0910c661ef408a417983820b0409489a50571048e160812921a504561f281ad16420cac0bc884510be02846258835060240243ad87670fa60cb434487ef022a048c827884b0c7e0fc23e9c329065605740ad884d0bf220ea0bcc1790cf211fc245901682f30f940418019001a0234216847f091614340bc826108131404664417981060ca419588c902f222f42fc82f882f306b40ae81790d521d7420447bd812218cc5ad86730c56382a1f2cb6d0fae19e41f28e0b0c560be21f2c3e50eba1ee419583290bf21f4c17887e10cbe20121f2c7b90f7a0cac19485f90fa6057421686a907c92db63dc81b1085a19a4233875d0d521ef45b687c506560ca42fc87d302ba10b41f24b6d885a2db25bcc15b21b12db60458dce87cb022c1f24b698cca118a5b3cdf105163a825b2c6650cd22312557ce6f1cf60d4c730463381220064006808f0c65229e40e90fd104d226600c848b0c9217cc10a824a90fb0ca419591c88e6b1474429463386521e6c3198c4b0616123c00e847f0032122c243800d0a1e144c2948679226e3ca4142810905e208548098191034a44547cc86170cae16e41f18c01168e2d5c2af913d0972126c8c446338a6e2aba17fcd0b18ca02fc73e4091812214a45ad40918f9a0ca419581bb012210b4319889b0bf2221c17f88a90cbe119c3ae86a9104216ae042902685ff0cac1948633113617e444382ff08ba024421687cd03762c8444a8b5b01420c2c33885f11042195c0ad85ab114e199493d88428b5728842d5887d1132048c839473196ca1f32319c091085a1f340dd8b21112a028419e8b6709de18cc5b283688c671cc439a87370ec218cc1b84b679642225419e8091085a1f340dd8b5b01422d9c233875b0e6e1d4c1b886371ee220825b3c6591c1502463e68b5b003200340488b21112a0ca45b3889b085e0cf45b28cfa96cf0ca419585f9217e108c4438821033217c480988a903fe1eba5b2c08510412d6e590838496a706ec0648b3b8a221d844de4b218a660ca405a837a962b111c21a88c096071f34421825310d92be6194879a955f11fc2458329155d2b4e05a8eb8959300640068090958f2e343d680e702250c7616185ad0572063c18e49c388f212144e145698ad20ea2428c4fd10a12b0e85d8c96957f195c20f8ab28c2b187c30a8656957b070c18e4abb8cca1f02559c565075d2ac630b899e955f143c3cd4aab8c2e45da508c2c11fbd280e2178443087628424dfc4450362402a4ddc617024d085e27582e7042d26e620f83e08abf280c2af49b589ba137c32b49ad895241720c5c57f0315269631f8f7493473ec424984e30495266e859810312c5265626e84e32061263623d916291f71f7418c865691eb23d447d8ddb092e37624a7c5810b0e124a400c19104951ffe4d2894f1f4a44aa3fed0b11e6501c627180708ff7067c12647ed815e02a41a647a796ea025239ec001134501c6907821100e20932312c6250e791d1e056824c8e17138c57547098ce2382a383c0410aa11c162db92928dfb391c1458d548abf157c6ee46df9d06332c1118e1c8db307044d746cf87623a3235cc3631c763a3c1b18e890d5e30f2134c6cf0dca09a2357c023150d1a2e274841b069d19ae50e81570695183e03983770695107620e84528bd319fc8dd45c986da46ea2e1c1e5049916be2bb860e8a2b08c48de44b58cd61572209c45f21050f2e1d9810d1271060e2248f90826304c42db81e5057905960b283a30849032e02384bd00a6456c85e40c5818a) (q (ReplayFast.packedGroup 6 0x1d6c39b844d10e22e9c456837f011e1f5c1eb808519d60ef43cf444da2fe024221cceab19bd0f5e194832b1df23b741ab8d02843f0cb4091821f08b20f5c237887d111a10d421c862708990f5e22c821f065a048c0d9808d091e11fc2c78a8d07ae224a237c42d08b2087c196832b0c52215423780ef0366198c09185ab103e05540c681990f3e01ec04280d10f89116610f845906560ca42fc846f811a114a22cc32d011a123c23f8595087611361958e7d1ce60eec72e44398652103673d822d1cd50f5e2ba84fd1d05087e196812303660234247847f06520cac21c85a10b4611342fc840d162a163c546821f08a20f5a206c1b30872048c2d085a3081a20d4091840d0e911136195888b21fa21ea1c0c5f90b560554091881f07020cb221cc1b3215a0cb2206c25f04aa024408a82f110c90f5e2ba86d486f33b8c676835b1dad0cb60d9832d0cce02341958329024622242fc88b11092443c412432d811a0cb445a812311120bc408a432d811a048c444860106560ca42fc8451091e11fc04686010b1e0cac1948123111217e4458843913fa0cb2091c08d06f2048c412432d88fe122c194845884a342046808edb06ba33c2091c1b304a20de4196844d065643f41eb81b3011a094400e80f3080a048c2068114889b0f5c22381b30aea123c23f808d04a2163c2458329089a11667808ee706aa144c787444d811a094422c440d8bca06f43e543d786f20944417437984a2023400c800d0652116c1bc83d7012a1e6a1ebc47f09160e0c285437980320034047837909de09440d9815b0cca06c43e0874f0fc10de6046825108b62be2128d11706f2094484485aa86f30de41eb440b8d0201521ebc1b30f0e0234856882486f30de412885ab02aa0e0692981b286f309442d581550366023455d87ce863f0fbc2dc425183660944426866524f620a2128c1b3011a123c00e847f001a0cac332842f04a2114c16ec595022249b20c0c1bb0f66021c3b0851103010946424927b104906ce0d98383105a0b7445f815d04a20234459843b063d0b76194832b0bf20b7218fcb6514c90b764488251105a06c404688b30876418a128c82d091e11fc245848701164b120d9c7df091611fc2478487258a0234459843b037611943b08511010e060443a8b21012222bc12e90968307019454240f386520cac22d8422814f09842a3408d811a029c3ef8251115e177c048887507fe20340d980f3030622fc22687c684a309441be8b6484a302341ff880d014e1f7c0d9846b011a029c3ef8251115e113416e808510590b7604680a70fbe177c0488875161e1eda128c75b0e6e02342ef809110ea03cc0c18ba7117d029e04680a710ea177c04840a7811a123c23f848b090e4b1404683ff101a06dc05381150cda1eac1288fcc814f02341ff880d036e0c0c1bf88af014e03cc339808d07fe20340c188bf0a5e220c08c882d01ee0de214bc0f7081902361ff808c840319cc827408d87e60234079848f08fe122c2438803040222e40c188b721be1d6c3b387370e3210bc413829716420dfc437870f0fa10a5e45c88ab174e21bc0488afd10950a5624d8bc509723ee2100c48b090e023423f848f100606dc0798183116e1994100842d08ce209c3ad815d0e6e0e0c1be87d11156028419e82950c6e0dc2100c183116e0ecc194837d115610bc19e8eef1daa31641398efc811b0ffc04641b5837a1d420c1c44f10f9045e339921c811b02340798117003a003419581090fce0f842b8887d100e1994402875f0f220f5a08bc08d01e6123c23f848b090e113c3f388070cca443c963408d823616840468115036a199c195831115ca1c5438b80ef0f221d8c2e2857107c210b4696408d8236168400e800d021202341958665036e3d1409f85710d460f843af8788811b03cc0db830d012203dc40d88170032122c109847f001a3ca408b808d0f720bc440f8201010e32141488750822f0c34048881b102e045c1c1882a822f0dfc4118521030503ce08b80f310bd087e19585a10f4503ce08b88cb07fe203c247847f0b22087c08a866701e620ba10fc47f001a3ca408b83ff101e123c2c8801d00260064245848706560c340488213052e0afc14281f108160f8421682dd043e0c7c11bcd151a6a0a346a0421f861a024443c838106520cac10088930bf2230441780f723d6087c11b440b801a0074084431f81ee20ba11bc30306520cac68e8d131a3e102c11b846e85bb06ac41742978032122c1868091042611fc0068f29022e0a5c33c921d011a0a6664587cc852f0064245830d0122084c43c847f1192143412a8e111b5e088472942798376245a139c4bd0f31045e1ff87d3022a1ef4330847f001a3ca42478591022e203441680f3803a00341958847021203ca08bc11704f209cc3cb87190e3509e6247847f0916121c19585a10b46200c87e87f6822f15dc330831f065643940da85830e2a1c443c286350b3a167c2d186a30de61c0c27b88d30c1610b41f080ef163e0a6414b8185022e071c110847705ba1bb413c47bd8cc2123c23f848b090e1fbc96287bd0b051f4e247847f0916121c3e992c50372205a3e9c47f001a3ca400c848b061a0244109847f001a144c04a892c8f9b38446d7821f19751f0e05685c28f7b16842d189748f6f0df446247afa37644b21c0c32b0236) (ReplayFast.packedGroup 6 0x2cfa1c9c45d08c20e4c1cc8b491f3e2c5c28a8bad23be2e941ab8ba08a2b0d8c5d04399873211545d7845d026e1e34148920b16610e6622a8baf02722e4c09b878d07322d241488b311646037c58b83db1e2d0e665d081370f1a18ac5d683931f3e0e621c9c393026e1e343158bad08f62e8422e846106920d545d2439986c62c5a1c9c45d026e115c3c641398a2a04e41478455175d04e628a80ef04de04dc3c681390a2a04dc3c691a902e20a3c1378b0903e62dbc5c883931f3e2c9c5de80bf12460d5c1cc4393892a12b41c98bbd0a7a1b1411883550731145628a8b0a827346a409c4785800a42da28ac1370f1a484430287850a2a2eba3c2c137233a1e323acc13716221e3222ac1370f1a11741ec84548eaf1d5c019802915dd1d5e599802515f50d16191806108ba118433f867d0ed21d6402d84d3068a0d445d9474f977614f45c146cf89c6189c286434188ba117c09c8fb306822ce22f5cb5d1429154e3b085110db114561468b48891b046c8944473836e1d421c9cb9d051e2f8a1a0cbd705222d4209cc13916862ca41468b2e827304e4239433f891211f428742758c4e049a09bc34104ea118409b835b06a61e14554838501722bec5c18bb1008e0cfc5b984e30e16143c25584ad177a2d2c16f828d17290cfe0b8832508be11740e58067067e2d2c1c984ad004a143c02984890d1a19f406980d707622ed21a0d1e10bd504de0b8827508c21d3c5d98bcf06c2126c58e838501722bfc5c3813716ee138c871822f0a1e41d425580f117a2011c1e09180826f05c424d8923067e03c409b8b4f008e2f441c983c5230109d632986430aa209d4230845d091a0d245d9827508c21174246834906c20d0458e4395808a011c078434182e2126c230845d06922e1c0308537228e2d3c01a84cb0ef21dec39286c306621d5c1e183c1166e0e6219fc02704321d5c10386bb0a2a03c213ac33f070609d219fc35306b22eea13ac35b1552451c0b8806106a60c9429b845f08ba2e0c57d8b4b1762011c01381c7093a132c3b9877b0d0619fc36191bb227a1d5c1a0833f16e619f43b5870b232a09d42a9839505be1b3a246c483091a12243c284bf0f111e5e1c180928f13117450f45159e5614523c3cbb523fe2e523c2c5eb0e9e2f3c1a98bba8e9f0d7c1ac8bb28bd711742308f7f0bd62eec1b28b188bd70d7c1b08b248837106c4dc45418bd60a442a04749860a19e42b247119ec217e2387c08321ad1c161b28e608df31c1416846f1990e32e41468cca8ddb021442c46d98376031a36acc13187630c2363c4430e1d1ade3b189bc8d0335546a1828d1a2d18ce13880f71a85182e08c811b099d181e35489d88beb021484b45ed88823f3a0dac577036913b6334903a80f301e427682128b57439c06845a983763f42134c21b04d22e5a19bc6b7066d0e6e06b839a85db151c176816c8253190c3209145034e3c6c094812516ea07c22cfcf770bf1167632686410bb513462208850899f1b1c1f2446d89a211b4267400d801a268a2c7c00d129d160e00689c28aeb00348604547801a17d20b4c00d02d114ce00685a88a5700342954521801a4492285c00d1ed113de0068fb0897f00347f844bd801a3f8225ac00d1f11124e0068f5a892300342f64125801a0492097c00d025d007e006801e891f0034249448ba4e6492223bc4771e49121e799866b127a27aa02bc0571931120612088a088ff08941138cee88ef08941138d10824304846d6419d83360672237d145096911662f887da862706f418941b382c606ca226c5290b8510d6254891c881f0b0436c43d78cda259a1c6c06d0fb90e06006822f0016380a196c65b257104f60d5813c865710bc95a4329836e47ba13ec1d504f90ade0e58fbc843f12fc1c640198cd20062005c00b03a2074c87f821e856b073c0e881f8843f002c10f838503a2074c3d8424f93920bca10fc0b50a66093a00bcd531b760a2c722400b802e002c4348fcf0886206200bc0171062073c0e98be1090218ac40c808b088632c410c8c92803713bc49640139fae0af2005c2b510c2006c3f9801310e6002c10f886304e241a437c86f1103203dc5894013839e074400942b5857e07540e882b7056a18fc53f401b83aa074400d8a1110c10b7632e84ff0c11006e166800b043e218c24881d5039e074c16482711d0e387c6df8f991d0a0884418400b90320b743f9857103aa006c0e781d3001603dc0848237065220c468b821b002e31b2194c1d303aa15c40e78237051a20c410c8d4285bb0b74100887685bb006c00582dd06521fcc084821f10c60b2c0ea81d10c66218413880f71aad0ca616682dd8aee21ca10fc2f11062073c0e98017090224b20fbc7fd21fd06ce13d82ee82bb17342e98656824715342a7855c822b12a424d8db881e710ac21285f108b502466608e5906c639ba00cc1bb1f15004e16581f6801b177c00c800d0026121c048811503e20b2c0fd408d88763f3a006c019058e11fc006840e803b168c8c64019865a10ec00e801906560ca41c040198366048c1958329003a17e433284630eba1e2c00c832d011a03cc44985dd0c7a19242ba860709de154200ec08d08a60cb40d9808d091e007423f800d06560b7200cc21f06560ca4091888f0bf222f4415815d065a10d40d9808d003200343328fdb08a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e40f281fd015a0c2c40e82f290db2b84509853b15bd21a67768f0706a63c3a433c3c7078a3b92432ccf9077633ca431c30b10312146209885090c316e40b8485f89c6123a428c30b047e209c9078139109b0054099484b9b4e086c64a482b9242098455a47cd878a33aa308c2d10ffe15ec1ff89368567097412f861082fb11bc7cc412f83fa05f416580650f9a0acc0fc81e703ca07a4415812e909324a48ee88e0908f147488c48458a7e12344934843817e015a418c17105de0d1c2dc482d905a20c44a3826115c120b62bf857b12a60984573412f85960b2418b830b0496138c0978827027204cc00a882d042904be271831706320c2c1f98f9b007a04bc03a883b0272185c1f78170825f08bc005830b042a04bc412483b84160be241ac007241d20c63bf82610b7d20b6178846113fe2ee20bec7cd03f207940fe882d061617442ec8515137605f40b8482d80ca20b4168482f85ca0bca416c829105702d41c248298616092c22e882785ca01d4907482585ca04e2411c3ef02651f3615980ad1ebe42244ca81f903ca07f4185850f024e022430b881a856707f415982cb00ca1f34049481f8f6e0984859899b00011f368f69030856707e40fe82b30f9a207c3dc48218c2e18840b8481f8482207a159c1f903ce07f423e808905661ee440fcb7503ca0c2c1c6920f047e2076172881b88ba0b4440cc5d10bb205c2159cb75061602b4818838d241e0b9409380cf0c4204e447182b302e119568e282488c8b191432a8550902f00a424d8be8901f14cc2ed480d828e053409c44b58a2a12d4289480789861242402d0451e511d2e5fc8d0d194633bc362c74b04aa1b12401c07723851f4e29887d28ffb167489a47f7895a2ee234dc69b0f311fce33885510112019425e85810b391fbe3f7825f244d1fbe46b8261134d1f9e69c8d3d06a634ea079c3f307da03cc22947e181121e9a358c6b11d6d1f7e25687cc8fb7191c31e85da85670fbc26082b302661f5e20185b887270e4c7b184508acb033c2b247d38c9a1904044806509ba4b6c2c785da8f73055c1c2474b8d8a098483a4565806e15948c9804c8c231d2c49441238a1219c409186110f711f4629981c68f9f0dec1c247cd932a143a3e3c3e5091d1b1602284bb0052126c36284cb04a63d1a3e2c0450976462a3dec1c903e11ee60e4848e8dfb037c00f41218dfa04823dbc7b701fe040c46647b791b603dc47947ab9b7a3c8c74147a9992643b46db47a38a8e108a3cfc74316791bf614886fc8f1b089c10e8da48f13227473347879b6e385c1108e7a874b0e948838e528eb30c8c1938e648eaf0d1c142435189d20d423a7c7ad0a963eca3a4c88120111d160c890588caf19d47054653857e07ea321d0df1ed64012317c1bf015a04e230ac75d0d5243622b6c2df0f590136026804b027103ae075856d236918162528ffe8bdf12ec81943df87be3c5a2d2c5a50bde363c1e08d748bdf0ed41db8d7c8b4b219c6ca4567869a0d2c27484268acb033c1a2404980921d22091c04902450576024815c8abb012450045438092489228ac0491369142e0248abe89a7012455944b580921852230c04911f5117e024854288bb01248df40bd809202f222ac04914dd01a60248068880f01242b243e5809215721e9c04914090e660248a20872b01245be439380922f021a3c0490acd0d16024850a81cb0124072434180921ea214ac0490bdd07260248fc0838f012425a41a780923ce20d2c0491e6d0656024874482e3012432b41398092069a09bcc59189a0d845f940f1809215948d9407d8d06460a030cb3f08f63e7a02dc5550c95014e2428594809304dc3c6845d0eb201241d984528093012402986051616115409c8653034a117c22e81710eae018407881df0392093403e8b9116fe2e3c57a8b8309323ecc1ca879906422e2438e80d70aaa1da4325867d09a62dc402d821280fb190c329855102e206940ca807d15f61d3c5dd81c701a22c6411480bf1219071e22a8053177a04e43c38555064e05c424c806100720e648128b7317660874317407d834a194c0ef824d00a605c403086050eae190c2a88455152a1454583807d007240941aa8afe80fb0e4c0b8853d034a06540688aed185e08a488a82c9057e0812024c1710eb201f424c804880fb11545f18b9100c2014c3028b0b08aa2ef47a990a71789012602480530c0a2c2c09c87570f0e2f1438e87270cfe3cac349807d00a60e4c09c81f3080e3d641f291670236169458d407d88be117457b8fb316010126030839300a6181458581370f1a117406b85550eae07cc20381c9009201f40e3834508ae1dcc3158f531775071e02481c901ae0184191845d08c22f1414a871d2066134c3a1867d0736016c1a3835115fd01f606b832308ba11845c18bc5052a1c7426987430cfa0e6c02d834706a22e1a029c393026e1e348ce805316522bc4012879f008e11541a08b59077e11845a584a506621c7c341817123022f7c8c1405380a60a44585405388aa1e240b88b4307a63f545e2871d0e4e1a4c3618b090f3e11545a180310682035c0e38327008e014c5d1867d017201f40498b268f3f2d3422a8b3505222f1a3c4c455177a0a4459946cf89561b3a1e9c1370f1a0e1c1e99205068114568198798873300e41c98653034a3ca423d81f3049a) (ReplayFast.packedGroup 6 0xff449b45b59f4e41140ee42b38ffe490c2bd893707fe0aca296c22f00160194296858f0b39169e059801303e643fc2b7427f84fe0bbc1cac5fb091d0c6e13f82ef0bfa0ea2120c611024a08a43e38f10824b33c468786c517f5004e3d1801303f5034e75b8eb3189201f476340c199de2fe4686807d19ed004e12080b300261e8c105830b0fa603040699143095e3ca400387dd02ba038482786731ff503863f483b3024a08a47598c491d8e126c070412599ae33845f7849b00fa3362069c0b3002609043e980c10f46082c2d380d3024a0b341fe87e8824b02cc06087a30026082c092904f0ce60ffc4169242824b08a43f492431d66312476383b30932038603e8eb681a7169c11480b3002609043e9823f03d21e8c625820b061600ec1ca812507fa00ec1ca83b320f611f40608fa923ce0c6c9218eb318923b1c06980e11d0a16e43cc8ebf0aae0f8c34245a78166004c12087d301821e8c10587e10b760b3433b8a1b07fa207c2ed810d190631fc6408be518ee169c24f853d005211b43bc872506621c041af880122d616d23f0c0b3002609043e980c10f46082c3f0820c8fd3207c32a47e18166004c120823f03d2312c185803b20f611f41ca83f30b720c6c092d04f0382049433982f8863700ec7d48543002a0c6c3ee8170872b04340e083948fa73d7c01c87a683b720ec0ed8c0d0d8a35ea3e3ce0f1dda1b1463547a3802602cc0f982cb00ca1d1c2b7457589061e8a22ac83b18fe2f943628c76841b19549218cd7078e1f4a0fbcc451d523acc7588cd7004a2a1a0edcc7f0452365a009c1f70ade02cc10581f70aea0bcc10682df01820bec117800b061607a412080130076076c247887308a9004e11f80b3041607dc009857505e60b7c0608f29024a12bc0a684548aeb07cc2b74475879e11d22b7d0b1070911563f09242802707dc05982f305f60b7c10682e505ce004c002800903b615d40fd87c705a211542b747c7845e002c65a816900ca1fec15e456f845e002c18582d1103214cc12184f70ade07143df81388aeb02cc00981db03ee030417982e7041a0b7c17d822f00160c2c0ef81e903ca09043f4881d0f8d004e05981f701820bcc17382e505be02cc7948089095e1fa4126819f045e002c2ba82fb041607ec00980ed0616206416882bd02623f5c1e68404802709340cf82fb061620648ce801305a11fa617d820b0166077c0f981e5103a18b49218ff30fc319541478e85045233320fbc0b3015a0bcc0fb9049037e00e4092446f88de3e7a0fbc2fb0166082c117800b05e60b7c10682e70fc200ec01c81db03ee07ec0f4848f0fd21952439c61d07c91fa617982e50bbe10dc3f48a1d05a907de05980ad041608bc00581f3049a193403284f708aa15bc57483cd03ee21c438082290d4921c62ef8436907731bc1148d2e8fc302cc1058f2901121d1c0f987e106fe3ccc16a482b877a0f1c682481d8cde0aca3f7c0e51f7d0ace3f787ff05664774415480198ee320c1dd8c7a8fef188c0b847d399ae33845f78cd9152a01f2352c6a51b0d1c0663b8c8106aa31e232acc75045235b2308ce0f045232922dacc7d0452364a2d8c4070b71151e2a383c3078a3ad22a3ceaf078e3b1222fc3c11ad1082e10580b3095a08bc0058f29000e117c093862108fe1f4c4008f7488ff07cc16580650491117e3fb82f1241d10c663b821b1a710bb61768033078e3c346328ef505fe48aa176cc511dc63b3c1768cea868b31f410d8d3c85db008c05f922a848f31d410d8d36841702cc256822f00160c2c10587d303f607947948009048e092c0cc82f305f618843ab89c8848f12b48e2420b81661f7c8f284ad03e6091c1058cb5059e1fbc09386170c56189c1fe893701fe16947b091c505de0bca105c4ad00ca19520b4c5b50b62123a092c22f00160c2c10582e5024a04e2059c0b303f904be60d8219185502ce09783450c220b24380881d07e60ecc0fc8be1047e3cf46c881e9059601940598317189623d423f807d05da10c401e8169235211dc1488de082d30c5c165831918960c2c0b483e50b7211840b88613107505a6117800b06160f84258840701e23f2c2a3816908510bb6117800b06163d0c2a1919d08be06541e884b1000e0b940b682ed1f6e108a40ec81f021a10c203ec0470f32460438f826100f91c061a280928b7b16f438044558cde08bc00585cf08aa163a274c4e902e11ed6314879a8c230d140fc81fd03ca184416787ef07fa24dc07f85df105610ec953461183f207940ef81fd068a1ffc33286110bbe20ac2d191da88ff11fc6f747a3891216e21a2c1f903ce20747af830b0386447c032903103fa2dd423082c9063207940f481df025e0d12237c47b15d50d16032903116ea02b4117800b06160dfc79988e3068a11bc2dc83ef02720b940b682f915d618a423d87a3073a16521a2c06516ea0254010830b11c61d5c0569031068a1f7405c84b110de2bac24485b907c61ed2437c22f00160c2c10682e5091e04e42098132903b07e4097881d090207f403280cf059e02b429681e703ca07a4117800b06160bec17988e30b1e0ff457483f908a604cc0b58138886310c463682291a492076056881d209240c40fc81e503d207f4097822f00160c2c17d82f305a217cc10685d509621f422eac5cf0baa05c240ed031071a)) (q (ReplayFast.packedGroup 6 0x42244e487cd0f3e1f442da91e701a51e7e0098da9044e422417d82ab05e6272418385f30f9a1f447b0837f0f3e412416780a900ca0e041fd87d30c46114c3eec8310856120c3f647d38ace1e6a13ec03b04f91e7e00982ab044e36a417d82f3060e17cc84489c90f9a07cc3e891e701660e043cf47d1895a0cfc40247cd802607e45f08621067e07248af8284844f089c009803923261f340fd914505f60aac6d482f31392256c37547cd844e00e48c980130f9a0c2417d82ab1b520bcc4e482a70dd5097e12f825513c91f361138f9f08fa0bec01c82ab23260bcc4718285139108763f3821d13f5089e0098da903f207f417d84db228a0aac3e682ad058a0b1c152806505e61bd42f982ef0366059c0b5915106fe0d2c2de8c110432089c92f47cd802636a40fc81fd05f6136c8a282ab05e617cc87388e303e203ec2418485098207248da86f50c3a0bbc0b3919306fe0d3401b8c110b7a089c14888688f3f04ec21b825f2165136e8a280130c2e18840e486b307ab451415682c700ca05c21c0c3fd07fe0b42155c0131b5201e41c082fb0556422426d879b0c520bcc18382df07aa004c03c825103f6069c059828f08fe08a464e84d717da1b1466741a7807641ec23d8213256200540d344db802636a4155837f05f60e0403c81f903fa45d449884db055a1c8e3cd86f58c321fda26dc0131b520aac1bf81f9126245d40fe908905e60b9c40d8399a2ea06441cc42ab802636a4036838d227e2cfc969820f090611ec1728f9f03f207f426d82ab0dd7033c066813889b707c4055881a88ff1d2c74883571d310f560f982d487334ac424183d28703004c27190e120de084400782e7238a049c23c84ad011218840fc81fd02e20ab40f842f78a0e19c4284861704ff05a40b8426b8c8e0b8c15c42378f360bdc112c45b08ae0f342fc420d9c1619c417d41db888a1bd2097c66f073101f64719150803f08fc15e4013845e002c18580130a6e14a40ed815720261ec40cc8191033e02c40ef81e908fe44dc542867903d644540f9817d046e28648e1801f0c5612fc024834700fa03b401e838080fb04341d980678f9a212c26d8499230604bc3b98dd51bae37043cf8dd2803f004c0ed81570a5211fc80980b1150a470c3d88679032244540f281e903320c2c00f804b85f2115c2fe904b1061007e1ea801303b6055c294847f202602c454291c3046e1ec40ef8679032244540f5817d03e644dc0f281e90096066429b822f05f23c5450c800b007a007c11283b307c23d8413f87cd092a212c26d8a77041a01f4033422594320c34112840507c609aa112c219044a32bc6588353195909ae42584db0932460c3b9877b0cfe1bac89e826b010e2f9a1eac01303b6404c05881570a5211fc54291c3226e0be408687d107aa1c8a3e8c01308fe0be489b810d0766004c0ed81570a5211fc80980b1150a470c3d881df0cf2064488a81eb02fa07cc11b8a1903ca07a40cc822f00160c2c1f9883105c6115424a87cd025e49fc6d047cd843208941468ca8825f212c26d807d025e30641ad8be689b7323c10d8da2846f004c0ed902b0125035611b855e80cf305c6ee8dc11bb236846e98dd10aae073406a832500ce136c02384b90d0d08de11b821905160a447124237846e0a3c60f8df500fa378a11bcc151b8601f46e3420d841a346410c8d38841b0cc438f8683041a086411b47c78f8e2d1c2af8b571802126c03e47c78f8e1f3410c87d11c5a0f1471847d187860f1c71947cd8f9a375c1e28ddc8f9b0f0c1e38df08f8f40e43f3821913ea34623c6c78d078a0f0c77682271bb91e363c687a390ce3c3a23fc47f05e51a161e185a48a5b16941e38f0888ff004c0ed87b103d2404c0cc8529045e002c18582fb0ce227247058347097d115626f85f7091d104e07f85a4863f104c2d9848e841b346c8c18d2283ef122410a418b836e062a0edc0130a52076c0fb8a85095a083417888351e510836294820d150907de00981db05f607dc3388e0b095a08bc29486170c4e18ac41391e507060df44f884291e520024010813507f60ffc12e83ab13620c7c0f988ee863f0c7c25d8d2a84bb115412e8a0706562b2a22ac8f30656250a0fbc6711c1612b4271822f001614a4185861702e214cc0b48f2905a20014003800903f6483c0f4823f10de0e0c0e240d38caa034c92183c703ed0c7e47691691a55083625691c681a71954106924303ee08a425280d283b707f40fc81e703ca07a4009852908aa44dc54282cb062e076c413830b047e04e433c8529045e002c0b8831f05e2214425f431fa38e11f418f445583f208fc0fe81e500261154168852908fe19c44148e0a88ff07e411f81fd03ca004c22a82d106160bd4172845c88ab07a4294830b226a138c22a82f505ce206222ac529045e002c18585090fa10ace0db88d6841737ac2d2822510561f3467841db8c2e0b9c17c40e1880e0f82059c4550452076a009c013041602cc117800b056611fc0fd81e901c244540c68191049602242ce84f70a5a3e9c17c40e18b4e01941258199032202c47ba8a5f0c7a19cc17c82ef01c21d14308c3ff0bf700ec4a540e1a3ce03822d3d0310c824872159c0b30026082c18582f305f617cc2d390a903f6077c0f4852d2062092c0cc80b105de3d8452f85b5056619bc3ab80df11de) (ReplayFast.packedGroup 6 0x451415a80130a9a05c40b486c5056a012c17d8507017612b433891e5228a185c794854d02e205a4299800706fa470c313862b00120b441c083fb01aa04062038fbe81ab108c069801306e60974501926c817707e48a281fd01760ad4025801305f619c431586270c2e1424283879f06fa072424781f1001e43848e18a19009614dc2a68819068e101c1688067029e082a069c383009503060c981a301a102ee873804b0026451c0fc81fd228a02ec33886170f3e1ef205dc1f905f645dc94281f080d715dc239404b81aa0444009804b00d60afc94280bb0ce60bc482781730b7a091c8f2803b20f6450c084810d05aa11ec00a8459069d02ee088804b002601ac94280d5024e0be415f840f0b7a09ac32a406b80960444080812701aa0ccc088804b057e14bc31f82b9157a4a140e180d104f601ac01d80d28097004c025811101820bc4339904f0b7a1a4409d81590176094c47b9235125d02ee48d89ed01762a2a0b9c20f0422001c23d8f2882b3098412a88e9122a06ac045815b04e205cc35586a70de61c0c149821905b104ee93886528183004c02581a703fa035409381fb03be04440ac82f9070a0db4060850302760ac40d2848b08da0b341fe87730b7a043433f8d7f237630320d2c1590a06049c2dd8577034a0ffc22d85931e1e3bb41b08d10827701e4172813b073203ec1bd40c18026012c0ac812701aa098412a85e109fe23a42bf857d011603020d3c0130096056417c812701aa0444182831706320b2c3088065091607cc26d8577048105668fa826104aa247a025c0d50222004c025921d0ce60be490e863d038603448448305055607ec23783d28097044418c911f00ca0c1406a908903860ccc5a280130556012c0d382c90fc205c4178855d03e602f4068821b02b208743f6848308f6122483d85b901660fcc114d0b3133626da10ec79b0856113c1f5840482b3044418281c30026035419982f1017a03440549089168a0d2c3cd8629233a0904059828f08fe08a40ac421b8562004c12a853d0e96086c0458e2313c609c44f041a781aa004c08882ab223e0194164804b05e20c640e180d1015242241828333168a0cfc31586270c2e12b48f291c3085205c428784830b72069c1f983eb043a095457089c52166169210ec9ef06562a9a0d3c0d502220c140e18013066602f48448b4507e60fac0d3821d12c626dc08185a4843b42cc1a285a508862d720d3c2550cc608742098b5d1da22a02025c12702220c1488f80650632004c06a82ab09b60b240e180d1015242241998b450096069c03282f901520d4422d8457079a0fcc2fe87dc86a3019417c812708c20f847b082ef0bfa0d443cd4461880a1e6c3e9860f07d63d8a0d3c2f9060a01e417384612562120c24485b92096115c3cd404b80ca049c844907b034e11e423d87ed00961e6a348d23704c2095446845bd8b7a1a42362c1fb03921642359c2cb101d09ae01d907b23ce042423d801501b60374109826b05dd1a4691b80f72501184606a8111060a004c0fc8be105ca0b9c2da440f881e18440bc46539252094c54145e184c209544748d5d123d16f61308255230916460fe81fb095a45e226dc3e51f4111be1cc8479090a201417742b18562178468642b1843608a471a42ab838603440559089060a07e40fe81f107320c644968ab10391035606a809284fb0c147ba818f04d605c415882ee81ab035408883050026070c13e80391f3e14bc329847b0c7a19cc59f9193012a0be4034895b05dd09f6088928501a909ee90e863f0ce64b5415c82f904f6148210ec25512fe26144c089890b46211a06ac0d5012506960d2884904a62a0c8ee898a834b098412a88d123ba244a06ac0d502220694339921d03e63e7c044847b223e0bc4237904f228e2d5401c807b060a464c1bf90e711c601f47bb86eb02660fbc37a81710be20872113c0f713d1069608881c301aa00e4182919306fe03343758f9f223e11ec7bb811101aa00e48c9830500263e7c23c83d303f60b2418c847b167e02240938b5500f6439c47182f9034a012c099854b043b0f8c00983f307da0874113886d04aa06ca113c99b18be34ac4d8825524de1b1434841b393d22a8429d8a9c81ab0354049404d800a46c402640d5802607e4088911f00ca07f41648319060a06cc47a822705e245542ae90e700fa16f40f884c103921bd4309878d01a9097e375806902d9089e0fc837f03fa0b2418c911f05f2004c03283050d66238c03e84790906121426087570b222cfc7bb8f6308ae1f1a0d9c4db024d04ee002800f21423ca2097d1450c2e18848c985b48223004c6d482ab044e0dfc13e82fb0f9a1f443f0813b025e416c1ff803b022206cc179412f802609f409d81fb03da089c6d4837f05f60aac3e687d10fc2422417989c90562479c12f866f025e176c04b87b484bf04ec11380131b520dfc17d82ab04fa1f343e887e1061201940b8861d01a504ee009827d058a04ec155822705f61f340f98da90fa2422417989c923ce02cc07b825f0bbe282a3f0c6190be226643cd47d18612422430b8621095a242c0b882f313920ac415481fa8f9b07e40fe8be10f3f185c31083d48b6b07241e9427d802636a4113908905560bec17983070be627243e6879f0b6a412413e905a8b6b004c15582271b520bec17983070be6))) (q (q (ReplayFast.packedGroup 6 0x335a176c4a105da0cc2359c08b010e23ca355c3531cdd1a9e61c8c1304562faa352c36d2431014601480508d2f126c2508ec68d2300a40198c028d0b140472946818ae205da1bdc7390a890b761bd863705b919de28f88528ccf0ba4143466187b2116a20cc13901ca1062261c48909851696667828d19e114ce7e78a5285c30a9c1708138892311e47fc43c5952e1012174c0e305d10bbe1c18126843b08742484195832a043a15cc2b90b4a0f1417744399d5610e4299835319b5195638086a506ba0d8c6b94653802626b2322c4e90691186e6a8861b1d0118be2a587ac8b0735242c18e688417171c2b180e781ce038c10582828c370a3c721461189d20d3a2ffcd451caa0a3c71c45f786c6354a2f0c5e1197a1c1472e45e18bc20d7c1b08cc88bc339ec2edc363198916f6799809089b70b7c496409189b60242282c66f0bb5122e90d85050915165e2b1859684d719cc13545b390ae0f92274c4e509d116be49c841510a912fe25f8033005e31c22cec821133d16462eb8f948b070a446d9457d9b6a38fc1468e70838f161c0e342bb8cee16b415d456b89d6139c2ea412182421a02299ceab19ad14b664e86b91bfd14367008e0506b6327a282d21b16be0f0c786427f861209fa26dc4db210a332226dc35509b5137e11a868b02e1136e1ae8cbc883310641d744a5806a129226bce831aa60a3c722421782e21d1c10b44d580f224b2264ce551a8a0f1c72444c388fa143225fccbd0056351a252c02f190d122e77583c51dc502f6255861b017911fe0e4848e88ef11e452b42b78aae0ada239c64d057911be24d84c9066111b6236846f1bae0d6c646446f86a60d5c649446d9922374c1b08de48587393465d83571c910aee16182ba88c30e0c3ef443188ee1eaa215c0130f0d10a60098788801b0ad40064423802621aa209c0131145103e0098f4c87ab004c34b4399847e0e621dfc01311850ee60098706872b004c8f4437b80262c32132c01304c909c62b5827086e70c2c31743518cca3f6a1a2c5090a0e072e15a848e80c7072c03142678026099a196c5770659029e33480a68657196c2d74325864a1b4a020c01300810c7e6d88e61045632f218ec0131a2e354c1158c7085fb398c6d882911a8d0bbe1dc86851dc10bb6390850485d3039c09c416382c61baa0b3c01502ce4062172cc4506c6312216cc2d917e60d545fc42d986c60d5c62e42b99e1214b47f285a48563455c22b42ab81ca134a151c65f0eaa119a149d1d905460a4c0fd42a3a3b219c4322912f0b061ff414a858e8527451433885090a0e048c40741a58ce245140e881a484fb0c7c0b8412181de048213dc2fd050109c6171828284db105c228426b8be205c2130c6670cc229f2127c24f05f5097653289d084ab449c1d68066839345140e4425388761cea123c4990f89086e2fe821a848300548e14237888a1b9a10ec5b30985086e214842b079a3efa10cc2ef05f108466d88e63051a38ea105c307027106ce90182bc834f004c46f41a583da141c284849104fd068e30b89e6832745140f88aab0f7905f67098cbd044639820b6c49b092e39820b4c0130dbd05860098e111ca6088c65d41598066345a09dccb90d723912092ced31ae20efc7664049860a01241f283e080eb01d4136411185be0a0c2448aea81c30f940704109894a12a44698df681ab0bbc2fb839481a72d5c2af8dcd180102f628a850e81672ba40e34089904a02f2033c5fd1f2d01363388550809701a404a401380ce013402586710aa2019406982b50fe60ff42018093021a004c16581f310e202ca009c04d00ce012c33885510a4a034c291864900260352033c04b009a0ad40098067021219d42a88089022212f42ce85631e5207ec00280fb063a0bea088c2cb05f50426025804d00ca2a1417d40678096013406982b50026019c33a85830aa2192429180d581aa07e40fe83d503e10356002800f04260582033c0d5009a019c5f040d58026034c025804d00ca2a1403c8093046d02ee007884c816f10d42af406781a6024a026c04b017619e418282b50026013431386170a12141c359806502e205a4362804b017619e406982b5009a141c28486270d66019418282f10c2e05c40b4855d00260844049862b06fa44dc29b831700ce07e48f28f29000a001c0048021016e208c8e1813902aa05b42118049097e12cc2d98fbf0766035404384d70212049465241098932132c3bc8725066210c41478cce81ab035447c84430116237206ac0d511aa49f446640d58cca211429f82a280cf141c2848679060a05c40b481c90b6a12fc0f88049001e00448e18764809b012c05d8679002645dc2a6804d03fa3dd40fd8591095a06348e3827d05f1013602580bb0cf20c142a68013062e0afc06a8171059645dc1be913701a601348a391e5095a3ca40f984db0a26001400480b70912208c2dc813907c648e41f983eb08b6034c00980670b4a317c69582ed0f6e02fc1e2812480cf019c12980870365019e3db8949128e1354479404d81760b2c15f8317009615348bb867906fa44dc18280d30a6e004c0fc81df07a607c40be81991bd248e44138005002201348e18757143204241d983f301e2115c0334109821e116c3e340d5a2ee137c28984ad03f20f4c17492390bfd02ee02582fb0a0e185c33880bb095a) (ReplayFast.packedGroup 6 0x14dc091801304da41da091c17100e30bd442683931ec615a415c405fa2ee0b2c22a82f480931534024805f0ce20df42848507056a064c09181f9086a3e7c794827f000e002403891c305920fec31391e5228a040415c88311099048e0c9805f0ce201241be853703e606948a2812303de0fec0a78189026e0d1c2ae8011068a17cc0f487bc8313062415c8617080e09020f7d1450a12141c15a8446832718ac02f41378ff61d5a038c405043a0b42024c05f0ce20df429b83ff00e207e40ef9145024615340d28381012618ac178855d026e004c02483d10f5641da024c1f90ce215340d28049068a07bc0f48192826f0ecc20b818907a21eac23640718a9a017c338837d0a123ca400391c300120ad40f984351f3e47941f983ff0a0e14dc13f8381060a1d5c17880710c5601241a284b31f320ecc1f0838720ee004c22882ff096e004c09b8379064a0d6c24c828f0aae34e41188d72826f0d4c1b081370bde33f225bc50d06a60d8465042ff8fce132c17f44519212243c0d088ce888f10143268820886b191c3248806882f23fc48791dd119d09b6228826d0df221540c442e78f760b443f083c4851327c427091530699084640e897280bf0bec02f8f9b00be0a241be8fc321aa0afc10881f908b6048459691b510a2465483b4211895a3e7c28984e108b641da02fc2890cf20df47e190d505920afc1829177056a0ecc1f985b90a2a123c24a84ad0a9a05c420b859907b6084436a802906621c7436691fb0de23f0c17c82d30bfa21441738a1f0afa385c02f8db6882f19e418291771f860afc2dc854d02e20ad428a848f095a10d21e0c5530f650a2615f8013059220ac7e190d509de215c3048405096e15fc2238f9b05120fac1e04289808219e41828171082e0ae414487cc882f19e4182804102e2004c2288393082e210c04987de8c130afc1648013008220ac33c83051f8645dc27783f30b7205c42ee843501de1824220880e8c1315dc32d86090f421e443a0443587663f0c86a82bf0a6e09c40c4c435168e2d5c2af8c010312460a42bc0130cf23f0c86a82bf060a45dc27784ad20f6144c28a85b907e60fac25b83c188b60ae21dac3c1076a39da429c4ad12150b6e51d8a6914d60b6c52344b794d2275425b8a6a908b211473e485189c23ccc1a491c30bfa059a426c5df14a5210e4808907138e2442418c01320ed1f8603382a91ec51e3e0098120844b089417c47118a2a1e3a329cc1b18ca0a3461f446d88da41dc4d685a5017e1c4205bc55f0242300405b86531085043e01b810e8f1b07240f8473987fe100c2c945ef893617ba265d0770f1a1ce424c84cb006647e2327ce73077639f218fc013063d048e28381228bdf00a42f744e78026193a074c3ad01d109ae182826a873306641cc424389ce090a37ec1d50df915960e9885e860f0c1c418412983a204a212fc0cf04bd0cde8ba856481e7065c079432386460cda18dc6170fc1012633c804882470744091421b82d6086a074c0e90635130e26189970cf62182425c5190a361da231dc013000218ec534482b905625f2424cac50e6a2b32423ca5d23ae29ea422cd4f051e390241dc6d30f3920d60098a351222096c53d47398e7233aa416c83f145520ae53e853f148920a60039222904f004c4e5825b13b520960428906904720fc4b7481f907e28da40eca3b23ba29a21a0c5b90681090e12192b090370b144d7480f94864a9c4bd45e98bd21c72326c63f0c99201617482808da706dc36947cd96ce3652122c3d3048a20c2253c27102de16d221ac4a7086a377424c8dd888ab0c1c22a88188f770b443e687bb08090b8e15482e302e1200607b8b5d24c11fee1838280843b0c1410e4163860e058a108c2fd0b3208422d2c9ad0b491c4662b828d18790d6e667835b1d151be63888282878b0b441e286f884f745842ae824504f50c9662b80bf19e104ae596812b050108c611883248fcf1f9c6a747f7a1120f4a13ec55308c5087610e827c865f0afc19747f38cca17123f4c8551ec204823f3cc09017e31f23efc8ed017e1d922f7c5ef0f310ede72d8e63076e39723eec02900662ff22d9c2a522c116560f2838081a716cc2ca40b7816e034a3e8cf1f02411f3616282c70df31be420247c98bbe257450481a114191f1e0f281f88f8b465c8dc47b58a4241223c7c78f02e11eae49291de84830ea47df82411c6d1e7e74d835719a91e3e0e48534894f10d4253849d1dd510969548424843b192410e478d9dc6341c1ab8efc8ca30a0c42b855c8c9b191c326865104f9039e07382848f130d5c1b18f028f0f3e4c62a836517e11dee4728edf1b1a0eec6bc4765900220ac49d8cf08eab28ac4a68a508e97003c11a470f802632ea327c1bb0e1d1706332864f0cca1702144c2890bfa1e3a044d2b1011101a603490428e77392465d83611c9d142e1f5850a8e7302fc6284721907e2972111c0130445151e1b18c508a7725ec4aa853b12ed088e6a98d33044631c20afc15f2305117e2a38d6108be35ba172c2e517dd0a8e22082a28e0f20fc481470580e60d3a380c07302711ae635c870106c20d8c761470199c60d7c66f46f38be60bca096ca51025a28aa373c9d1010a240a36fc47d1e511b4e0dd87c88d8b00e48d745858b0a1634247415f82be1dea047c069011d1ae67598eaf06ca)) (q (ReplayFast.packedGroup 6 0xf3407685210042024405c81490caa0944147852d062a091c2f7853d1d2102be17d800103e60bcc2f980cb00b20f841c383b307e6178401e80b9015e110c3e440af815e2a5408a8bf506c6318a08ad181008e011470440cb87fa188c227803d05a20a6c17983b306fe045416f8f33012202e432a825102920a3c012852d062a17bc0658e88822b00f416882f32112093c15482e30c8a0492000c3830002447c17982fb0be62064429804107062ba422980bd109a48fc1928408817b16bc048400183e600f41c18405022a3d3c0938621067e11dc25686170aca143c485817109c20b9c2db83eb017a0ae44758801000104561bf803d02a2070c15f831901a204540bc863b0bc105e620283cb057201041f581710f36107c30741159ebe00f41c1845b05e2194408a80010c76048c40085f71a8d045622d8453007a101405c83e3022a0fac20a86f5024b010404841158eca23b43bd8023245604540924151807a10140f982d1078a43f40bc819b02a217820cdc03d0796122c00981890a7a10ec1a34189807a0e0c6294179885a105401e865522fe10da0a9c0a90426090c24184890b72085a0a4c2d9031104a60578e5c822b21941b18ef307763bda057cc511d9e33ac77186af1dc901c61ba807706f2067201ec4030079014e8d289da807b06fc02981fb228a00f40fe8039019a012c0cb8071243a45ec0944071807a014c0fe8039037e45140258147019a00e404a806d037e3e7c23e835a80a700f40a482c50592014c01c8f9f08fa06fc06680e70096066c89f824e80a705240df803d228a0b24162814f00f60fec02983730096008441780ad07fe40c4020807102aa0bcc10e816b140501c61ff81bf070602e40578071067e039c09040af822a069c214841317d20bcc0b5850108a6280c73d405387f607e40df803d228a0b24162814f07fe033487381f101f61214260805301ce1fbc3c782fb109a1bd415c403d880606fc06880ad007a4ac423d80af037e0ccc93540af837e034401e80ad256211ec24480a921c201e410780af21120ffc162839903f23ca400483fb04363efc22987d281d310fc21e89de807b0fec0df80d1015a02ac05483332112030401e815303fa07ec01d907b0dfa11e41e98179049d00f61ff81bf01a24224060814f058a0b24074803c8327002436f40e9815e02a41c182fb05e6093c1d680e903261f4a074c0af0152114c31185f90fda15d426f403d85920b140df80d1015a02ac84480c107fe0e0c01e81f903a607c410f84c100a611dc49682fb05e6213437a80e90571105e2a08ea71bee0a2c6cd410982123e1210ec25d0cca0872203c07706990e4e379862c86f310841a7405388f2014a1adc9af1f92039c12743478f46364a1a2c83f14a50c96045883f140d0c5675182b719a50c2654a83091dd6127c7744309892e12647764193895a064a028c05100523e0217fc83f13a10bd622c80f0856f1e241ae8ed683a742243da81d303aa093a159c5e90f3101c6511833f00e109fe24e8499092e37da136c27b0ca609b425c82071b8a36946f882b71bc909ee6f68f0d051a3a72136ce951bbe0a3477a425d907e296a0c9c19325b6267c261405f837a017a122ce7b0bb63972118c09304da0124897824507020c241be825d0ce20ee4118426d80920974338845884bb0bec122c093009219e4122845907720c141be912f04610916049867900922a1489783b907fe0fcc182837d057e0be41208a1f08ae19144fb4241860a05ac18b8241044a152a120c23501761c02118c645012108767e7825c8423004c2de892c83db0d7c1aa8d8283133154626835d17e1045608a8db1093a397a061c01301850546009884c825707cc3e8410f8082170c61740bd8c560c14020810f0c7502de0c4890e80e311dc2dc80bc809301243138070809301c405b82cf059601241fe85d102a204ac08683fd09de24e48a28821247e145c18a887f0e7904ae1658c2f025617cc3ec41518c5601c2095c04110c630ba05bc071009218ac09582c9058a02dc1fd8151029e07b410881f9228a188430b81c9024209ec0b782df048a1172108c4ad228a064a0f6c041126e30bc15c830b03da07e40f486210b6220820f6c30b095a3ca40048621020104ae05b810d03da07e405b840500e208443e882bf05e204ac090421183da07e40ef9145016e1014038862b0026010410e8821057e0fac0f7c2b9042107b6024914523ca07cc25680b7080a01c4310862b1216143c8e2882109c20b9c2db83eb061a0ae439e863b0bd603dc47540b787fe02dc168830900e2012431081ef0c5608c43e381f9055a07b441085150a6a0dd4049907684630fcc02480b705a201c431584ad23ca3ca41f080090c420cfc48591c507621f8417941ef809202dc0f7421d809230bc16881e50add07be61785950add02de02482c900e2185c04986730c560bc415f81ef03f2072405b8785105207c490787b883df0fcc0388049057e0c14256819388ee0cfc48585b910410626009921514f102de1d983e11ec202da091cc7119960a3c65c410f85720fac41040718092049a02fc1bb05650126024805f0ba215348a2882080bf45dc02485d10bae0fe415a83fd0cea0df416782cb058e153402f84ad03f20a248a281710246465408781370242004c0384123895a451408681711f86) (q (ReplayFast.packedGroup 6 0x11425d84d90046017426687731e5619f403190bd023a1ad209bc0411026149c29185290a4a274c4e5813713ba163c0a0c04124ea0bfa09bc38311ce190c3d989d10eb61b6c4e08151211904ce0278955007a44dc82789db0ce604cc4ef404f809e054420089cd1896437c09b882711ce045c4ef8441065904de027815108022734020830510260e0c0a089df05ee2a12027c151009e276c1c1913703d6239c4aa84010282064486f89cd13be11343b081371396144404f86d902a70d84724404f809e255401e81330402277a027c151080206dc0a889cd1896272c027867711ce13f408b89de82a30b2415f92ab12a904de10089550ce614fc4e6852f18960afc47389cb009e276c09b8e4f0c56394a027d0df0ec214440db809f0192013c36c89cd0f061d6c39b86db0ebe1d3433290c90a3e15241ae8371047613140ef81e3127e1b244eb872d0f5d04de33284ef0ce644dc4aa853f139a312c4e583b9026d050633288e70376110490341378376119c3ad8737013e09f41ae907f06fa274a099c4410cbe239c0dd84670eba1e2c27e8133210e15dc4ee413389fa110432f911f11ce06ec233875d0f16421c2bf812f87fa2752002c005060a00dc84481c306662d1401b803d021a42248ce8037000e0f443e94005860a0e0c88f869d000904ae182911f0b260012092c281050600540fb411189b2082207dca6d04b228ba036c50300d903b61f88404815702ac2d540eb800a000401e83fd0219003e33280ea800b03ec000838301da11dc8f2800f03860afc002400f807a0b4400080ed23ca0e0c09386170c421f1c00781f881e31fb43cd40ed800203b401d8f2908f607cc07d8333007a20a48f380f104263d7c3a3847305a103c601e800101da479c01d8f2908f603ec1999089049e070c09c87ed1fe61e6a076c1f901f6000401e882901da03c407a81110f8e0ab403c8722822300f416883991eb903c600080fb03f203b401e8785211203c415f82a5049d03c60fc8333211200f416881c306323d7c1978b4506360442076c1f901f60ccc84480b905f60be40e182bf06323d7c07682d302722d142da83990bfa26644968457143e03c413d411599960d8c731411182e20ab43de40fb800200f403e40f38706014c07b80ae81d719a453c40b3802600f404ac9dd139a47744aa406d8a022b6a002cf5f012900060368383000207e405981270c42185c002800f855a0dfc388400580da0e0c23b833f000a422400081f9016603ac1e9800f0022070c87091b5049d0016059806d0706000401e80cf024e07e400282bf058e0ab44108041025500160758005025d02ce0598f5f000201b41c187c71e9e00f4093833f0c2e0b44179837f10a2045483b40b3800201b41c187c7015a033c059833f01ce03cc08a812081e702b41c18127019e0cfc073803d05a20bc4385903100820482075c0fb03e213042ce40958fee07e2036c095057e070c00081f9017203ac78a8f5f01a20e64496806d01db0c64253406d80da0482075c095057e070c00081f901720c6407584a7024903ae04a82bf0386445400081f903ce0c6406681c303be00f40a0811102de03ac40282e901ce04dc0ab86eb05e212241d381330b3e00f40798a1f085603b20a0c0b9024b04840098c010242157c014806c81db0f840f740b38c920e34818409581da00040fc81d10962025416385d10bb20fe41fe812503ce07a401e82f305f6238c059813308a605ac375412585e6439c17d85f30f79025600081f9007a3c7c04a40f184fe09b2076c00103f2077c01e80f104de3c7c1528271024a1dd417d81a905e6016426d82df085a40c40768481103e0a7437f876308c9049600081f9007a03c478f82a504e216cc26d811507fa1fa41a2411580822062078c0011e2a048405c801300d90256095801303122d1c29e841680db30045a38b57040e1df435040018002451c03640538026014c4e8406d80da03c40008039007a0334067809507c2039417d82bf21ce1efc02540958002033c03680f11f3e11f423d803905f6445415f80cf019a00f4202837f23263ddc375812907de0ae42128a1f0c761032036c0f100023e7c23e803905f60be40e182bf019a039c04a806d00ce115a078c0011f3e11f423d81f3024a3f5c5748747167e04541f080cd019e03940a8814106320bc4135825f07da03c20a8c3f50bb20bd20a0c03d05a205040cb81b282831bac153824e822b00040f981251f3e11f423d84950072033c0668ae91fae00f405c8141222a0afc18c826b05560ae4501863b1cba045461b4141819e03341c191930dd604a415c8113109a48fc7b780130a022aba094c3ed0fdd04963118619000200e404a806d03e63eec8c98f9f08fa00f41c186eb024a0afc05d83ef184205c2092c2f3049e0a9c0b340af802600f41c18140800300048448383015e12b47a78f2907c200244858127067e143c0d1882109c20fac40540eda2fe25ba065c49f092e3a02057c1f3000202bc0e19115057e0c6406580d121120ccc7af83b307e603b41f08f61024a0be40a98066824b02e450f812502522a5408a412598ca30fc1478c0881db070c5a28319057e44540f9803d08ae089417c815308361fb42418241060d032e0e180d121120ccc5a28f5f039e0e0c17884590ca202a41a5879b01520d2c1d983332112) (ReplayFast.packedGroup 6 0x4514274426da28a191212fd1450de9012e8a2804a84b345143754247a28a2032121d1450b6909068a284b482bb45140ae423ba28a1572118d14508b908968a283e4844345145a2421fa28a0a520b8d14502e104e68a28138843b040c2bd80ea843713dc81841c9839207ea0cdd1450335085e1fd83ac82f3158423a416f897a44d2044d1450111042e3598825009d04162808d5281cf168c3f940e380724442015c02b004a00cc5f840dd882a1fc40bc40d7830a1d74354884e819b298c39f8a34811f0e0c140816f0ca2038c5a240518a3e08ea000c05106aa0d74676800100a20d540478009004200dc6bc914509460a441458eeb1d1e3ac42b18b8d0b8e480c16f82a71c5e1bac1108104811f01441aa914501ba0004251808f1dd6042c06b8d7900620a2c7478eb12222158c7178105019e033433382e101cd04168ca8b8d05a6041206bc0d707bd042e0098e5e811f01441aa8001011e0a446bc408fa28a037406b83db228a023c08540dd80a20d541ac8ee2800301441aa8dd900a20d541ae8ced228a2d5404988e3007a3ea40008eb080a3014467e84ef056d01460498ed706be3bf406e8d85019e03340288bcb07660f1c1de8f051df61584094841880a33b5c1af8efd01ba36142508e6d002601440e7c0f7009d014662d80b900a2011c77840dd979600dc10b81cf01af037406b9194842f00dc5e5808e80d3451403441f7887a07da0afc38302bd084e07f8800841f139479741018a160402104c0cd066d01662c48058840f061c3e041f7836e41c20f7c7c705a1057e0af846102be0c2c36781be82bf1b3c2718213000e427c83781be81cb453c20a84890c1e0ebc5b180e481d7303c6c08d9901d6366c6be815f1aaa07b6014853d0efa1a940f540eb81d607b40fe40eb968203ac02441ed895a35f40af914719060d5c28784e11b11057e607815f1b3635540f68c831b321abc6c041ed83da36240af8d9b06aa35f20f6c1ed1a4e00e41c191ae82bf36646aa8013181e14dc0f7815f1a4d07be0f79147190507be60785371b32355405f8d7d102e36020f6cc0f1b3214dc6aa801302bd07ae24d89f32375057e0af8d8083cf138420a8b850fe200541d784d308fa187c2a7914a81c319c42838383056a142402481e720f607ec2a691450c56185c070847e83cf0e0c02481fc83c7110c02741298ac204a20e9c35f0d5507461ed8630839f0f6c08541c780261ea4662822b1cf506262f38277202104b66fe8c9b06c637e207dce3b1a8e0a3c73140db87e63eca060c0db022e188430b81a70c5600f41c1837f018206fc0fd84ad23ca1184388850f0712166c270901f07e60f841c3883107060624027844320ee11a4057875f0eb61d3439b812d201a03ea06dc1a701b506fe07581fc834f069c0d9d14501d5069e8a381fc811f00f40a68147011d068e1e38604833b004c1e4419b8956265c96d85d51445065e72381970336335405f8c428337065c05c8092832f310c0cb8dcb1c8e004c75282071d2d057e24e815e832f3a4c0cb8cd50072451c7538355204a3a6a0cbc07b1d260d8c1b0879f1d4e3a8425691908297024c31582ee828b105450e4069a3f6052c0a280688323056c33487c082f3184400a84d282d739fc61c82b31ccd055e0b8815d2146124a0a8d02d1f1d050696890de826f2b3c07f89a8826727ec0f68d7706b235ca097c3b7076a193a08ec3631c91036e06080ea81af036c37540c98fb618b2016c02d004e2faa051c0d7004a12e433f874310961da48dd839b0686028c1b840b38cf2382a050c305007a00142a140959ec2449c789405b864e016a035c3830461018e8a281d1038d013e027895500c6276c89b8f7a80c7013c4aa806313ba00f447381bb22b21d9c38c871b02662742031c141009f028405989dd00c60b1c2d690ab009d018e4e68f7b0166277403589db036e02841fc89d722b21d7c37d804f222a064412681df2241013e0db806b13b6013c47391590ec21e0c288875b0db61d9c059806313be197c40a88111396209c28f812f0a91013e06489dd009e03244ee806b026a02844e8864300a61d1c0ef81e50129032688f8f7a80d7018c03589dd070602844098093226a3f0c8bb80c905963dea064c1fd095a0ff4247845b09c210e2035c06313be032403589d68193032403189df0b3606dc3fa40c99ef60284182867902e217741f9806313be06dc3e589d480c7018c05989dc80c70ff403140b38bbe04da031c06324262742031c0630192013c4ee40638166239c40a881113b619a44de875b0ec21d9c36d85110f0604744e68c4b1396209c28f90c90a92013c031411d8166239c4ea89bd0ebe1a8c08c8a7481930b2c14940b38706276c33481b7014211ac3b387190192274408e900500a61d1c0ef81e5016504760db838313b619a423589d10ebe1bec050883f00a61d1c65a81df139a44841fc89d6819303244ee8d9f0706276c3348abd139a046489440c98ce60322050c0a1023a100c4ee40a181422552097c0632191028608e89dd014204ba0a0c40312a904de02789d0823b010409982fe81d31d843d940a1876606dc0208517023a276c1c18527026e239c4e989df01d2028432f827d21a205042b88d9f06ae0a7a08ec66907f2275c1d98d9f091903260a8921c80c7125c0db8303013e1e4c7c786d90192))))) (q (q (q (ReplayFast.packedGroup 6 0x2940f981b305a20c340e180a105e209943148fb70dca1af409988f504e501ee02090310e8e07a415a802100f60ff4009803d042901ee0d982770b1d008604780410e8e3d7c8188209045e02e418682650dca1af4374872500f609f4009804f01c61e9c010801303fa23d405781d9066203dc68c408f811e01043e1803d05a20296020903104fa0dfc79980a5019e0b52052c04120621dd407181fc80f7029401e8013011e25ec2d1838312f225f432e80410e8e077c14e807b03b6013a14ec03d00263d7c914408fa23e023c135c0130539023e1fe822f011e029408c8013009e447c1c183d72005029600980410f860294521911f05b9029600980410f860e0c520803d12d602e411785bb0cc60b8418682650dc619fc17181b30ae20dfc51c81b708d605043a8875f0eb6131451e87910e6e02941f985c5147e164c2cd826a85c7004c01e896b022e3df452242e1802601043e182dd8bbe28da16cca3704c62902160c013108d0ae65aa81b2856f0d7c61c42b3a12248220b2c1650c190ab63e28798810f021404342ab821a10dc0374215821a085214ec03d12de41b43b38719007a1c6c4b74215a06a01ba0f6c593053907ae01a87dc806300cc01887a483cf19bc22c405b8972016a0bfc50f070a1384569415d82fe240a0a5c013073d01be6b08d6b1a8a07ac0378d6d1806052c63a815d017e0d5c6b284e10c4a079c55680471ac5079e0ae806f1ada0ecc0f388ee83d7052c63a8c030a6e351405f88171ac5052e0ae806f029635b2037c6911ad601bc38f86831a8a0f9c6b141a185d608520aec15d18ea35a41b08d6082bb35a46b0815d1ac235a4049835306fe45b46b2415d86be35b2072c3fb0fad01be250833101ca0ecc0758d6106c60d541af8c751aca35a4037868b074e05746b18c031ad613bc6a2853d03da07ac026836d034103962b883b31ac223bc22f836306aa31d40728d648553043407542a59da2013a14ec57f01d50a1e94d804e837306e453d402f805e00a401a8be685070f64035422d9cc208b472c427d82be40c206fc0df2395083e107809084f7243c12cc1bf11fd07d601388d883ab004c35340a58a3a0cf41b7903d014a0ce204acf1f03f1004604a80110ac6480c0ea8259055e0a9c0fd41d5802218a430e862702ae1e6c0ea804104fa1ae20eac0950ac6480c31487ad050e00541bf856682af18a431385e0812b189c04986290d72189c0ab82f301260044314861d0129055e3138093002218a430e856305e21e04563801502ae0aa40b1c27b0f35055e2b18781001207740fe4095850609f2008c563050a452483e801102c6024a008c0950b1216342b18285001245240ee801505e20b7c7b092030c5218743138613053a0a1400881d5007a0b4410d878d03e902562b18285001245240ee80150c52025483e86cb24061874313861303aa0a9412c84db007a40d40ab8132854b158c14280150c523d84901862701260a763e9829d22920bc40498629054a082c1ff81c4854b0ddc3cd429d8ac60a1400a8629012a024c0ea86290c3a184c3cd8157869e1fc423d8156852b29543a88a5a801708bc00584f685271874309817082b30a4c0ac8db0852700d40188d46850701042f042819a8e352c1aa8d5284e7495c60840c98cde0322113c4ad0019064e1d581930751084e00985e0837f233c0db8119037e084c3af82271222013c07b813f0d3e1bdc178869920d1089e804804e842719940db87d4837f19940db87d5120606dc38a86dc815f089c0df8013087e084c15f80410f8602ba109c8cf0582084a0dfc1bf044f06ac07c858b087e061466841bf8026089c0df896a844f10fc01e82c9042745fc48141bf887e004c467838312f219a4276875f0ece1e4438c897112de0b2c4bd85a31bcd06868cc834c810f021c02741978e5e0a043618087174500de01b83db235906561458291032d04160828195130e0fe454d811b0342089c49541a1888627a20cac403020b177c5488195020a44dc4c34105826a177c5488aa1020a06840df4195832a023c5488a9f062624620cac1950342261c5508105037f10147248e511c960f8c1398c32832b2a7c0478919137a1d843c1875d0f16413c3398aa3252e0b745164105857e14fc540408f8bbe023a069c5d70365028e0b885f104d9023e08280a3038600f439e821301a6045c33982f1057e28b44f48a89011e2a04009863281a7034c0ca81be842700f408641bf8b2606fa0d0c0131459034e082803d0e7a065455080a306fe034c08b8f7d1545034e1c1812b036619cc25780d2832b447c05141058146070c0568195223e04120cac03d032a00dc0684105814600f439e81051896084a082c0ad038603441bf8105022e068407590a32336189c7bb8132834315c40d941058706164c07581a1024e48240098104834316fc57040a394a60e0c5668501007a1cf40db801306fe2122012c1b702361684331915907d2419c3af875b008e1e4439b811b0b4206dc1f481a10cc643d42e5848d20ce15542638025014648ba140d1bb008e2caa0d7c04f035e06b44814271854a09c206ed14501b903968a280e4811f45140474129a28a04a20f3d14503cd06568a28194837f45140df4157a28a055a13fd145094d034e8a280d284fb45141714101a28a040213dd1450c2109de8a2856a84df) (ReplayFast.packedGroup 6 0x26347ca8f77030a3044056803f033900e60e1802b243a045c31e80a903fa00e40fd91930156018402540a98b4e07f4071802a80c33e7c23c81f100c20abc10c402b8056070c06880a90666422411080c1007a3fcc2f0879b0ace029600286d6805700ac0d981c301a2447c06080a5131a198407840a5838603440548333211208847af80c10ce60c6c314879b0ace05e415f81ac8057070c06880a906664224110911f018200f405c811705aa0d341a5898d061200ac1d985af00260292015c1ff0e1a01bc0f68ea900562fa20ffd181008e33641b18eb683eb00a419841ed8e1a3ebc172853d0d61079e009850106f5078633b8735151d00fe01f81f08003000493441db85960afc164882a83a7027c12d85a8834b389c65583631c51028e35c843909c21cec02081fb0542143c289854f06fa069405184c10511043e165810e837f18d42e041ab8c724342018c0311a31069e07b806e826314ac14941198232020c1fc8131141e26f43ad86db0ebe1bec16581a713f242348904131859a0c3439e810d01ee04c20d3cc4b057604140ef851f04b61e4a098c2cb00dd046616682cb034d020e08c8083247d04665098119128a2b8c098800e8107284c08c8093035610b4041815b05e22b02041c119128a003c04188dc8357003c00981190dda251208cca13001e022c221803d136e06ac2328229023106e62a582f2835b422412181f8835318040f641a7821a1edc037419b897232fa0c2c15f1eee1782087c0ad057e043a052c2b3014905de257859682bf10340e9822c8263111409840498182012209ec53d0237004c00e40cf87fe085a060c38304ea0e0c09380c1023600f40af821503fa451c06740c1834e4224060411b8366189c1c1819a81fb00f41c189a701ee282a057cf791fcd003e0278443001e29b40578979023603dc49540d7836e119c7bc8b78815f013c01e890d003a02bc0df8a7a815f00f448681ad07fe299c21f84650eba1aa43bb8f9101f9003e611804f07e6299c3f58a59026a085416583f3026a08540278a670fd6296407b81ab14f2003c2bd8177057e290200ec04f03620074486803d12f2035c0ed8a59015e0afc3328a41036603dc34040d7803a24343bb80af022e06e200ec0d712f20ffc00e40d78886007406b811b14da0fd406b8185026a02e453c86151075035e09a80b901ae29e441d875f0d4649e206bc3fd003b299c21d801d0b761ddc0579115059a24340d48979009e0fe4536811b027a02fc06b401d94ce10ec53c800f003a45fc52c82c9057e25e40f08a40803b29e40f38a3103b6296410a8a67087600f40e0904f121a0fec31f86730376027c53d879d0f961d7c3ad86370bc617943c886db14e6292c0fd81fd03be08f400e81ff148213d412a41e794f2299c0ed843b004224340dd879d0ebe1e4452c8c4b1482079c200897883cf413c339801d14f5076e0f1917e837f197c10390da837b31c466583c7197906863c381a0836b1c1c12e882d013e0f020d0cbf50a8e318a031c26b00c5052e135814a82eb0ad410d41718b12079a01ac03503e904a61e7812882a7004c04181ad1ee504ce19781fc8183189c06040f3804203ca038c26f00e104a60cf81288263139c80481870c0e1d7208cc75f0eba1a8c354813f030a05d2083c43f01af162c06b846480bf46ec72f401f833e007a002c03b03fa00147ce81b2800b001402f8107007607f408c81ef185e3e74035411987fa017a03dc07b185d017e7cd805e800b0014164805f807607f2002c03b03fa0014165805f015a0afc1658005021f02dc009810f040902de00980b6821f004c12c825b12d2039629f8a26805f00bc5b58c170046323205dc0bb0271033e009870f019e054c72740cf82c2004c3158299095a02c628984e1058502be1c1911f14f1029681a82a880af004c02b8021015a177c52d805f8092060a02bc0a5015e010416881e50492015c010805f015a11340cf8b05057a166c3fa40af814a015c0098a5d242625f2052c0ad014a060a056c07b05920afc16580210026015c41580ad015e243c143897a815f004c102882b015e25ac0db81410fea14f431a82a2815f00842d18013037e1ecc7ee87f2815b004c415857712f6004c010890f24aa013a03dc02100f61ffc1678063058e023c08c805705821bbc1c0893680f7008403d80570581023e00982d911fd01ee2dd86010cf6008403d80ad011e1c6c0de87170ec648b41fb8936815b008402082d1021e079409885b7016209240b884eb0341023e0108013120606ec16287f9146d01ee2dd80130aee01ec0da890904c629b203dc90303760a52031c013221a25e202bc02100ae42c41c280490e11015e010804900ae018c0f281e900f5015e03182cf00ae053c020804d00421ffc009804f07fe087449b406380ae01040f281e905a219bc03183930ba2097a031c5cf00c501ee020861d0526089407240578042010418682cb057e0b24339808f014a0bc411d80ad03e601ec0498309045e02bc78a8b471802015c20b40af802620a408683b308b219ac04385a51585015e05f853d04ce015a056c0a5004242c40208a85070902960108048811f189c31482f1011d028660e89ad18a9023e0108041150a024c3cd8fb70f7101ee009827a804308bc0208013017200f413e87c30e8e02b4818802100f6)) (q (ReplayFast.packedGroup 6 0x154624816f00110156049805480bb0b7c092817318960bca02ac4ef05c9011602284d900ba008c02a840b0d1a1b343b481890221023610f818080af03e4046830d00ae04aa046c30d011a01041318257001e04f405c8671003a052c35f8a3481f300347f54057809e11241c480f900ae003c0b48671027a063c347830e831f013c2248127030a260c35685110bea0df45284169809e05a42258a5c82d3015c007804f08920e240b489830d521c4c188830f026209820b4c04f010e1afc0a04057809e05a40c2805682d3013c07c84491065050e18980828263010405c40c980e2088c1e3816881530324005c00b012f175c0fe400b8b0e2d5431380a90c5216042e682930262002c2eb8143012e1e6a054c5810b0e012c054402584de00920c1c3b3035105fe025818280c70034031414b801a052a0bec04b0e11058e0258f5082bf012c542413d80960ee2094c04b0aa1042e09a81b6820f063c09440ed8096195a055c04b131d015e0d88106809b20240af401d80ae003600682c90092013400682c900f50036201800d226e012c106801c801b02ac0068175002606bc02783ff02c610fc2bd917f07f60a52055c00500260ffc39c82b30155007605a8013226e0034166804f03620674804875d0f16111405b801d06563ed409e81be816b05f4025804d8082013417d408b80264194080403d860200f2017cb3b0db1002604980a2800b001402481fc800b00bc025869d00a6012c31584ad000a0124310861723ca0f841f981c91e520024045833f0761022e029800500960e840e584dd09c2407c0cc81ac805f0ff4002c00500a500363398f86800b003400280930c5600bc05a843f0116331205ac093000a042c42c402f8c56024c0258477067e003400284ef038a020c08580ed0cd209e408280bd02fe02d41138cbd198e2fac65f8495005e1a6a0e2c0490876393a006c00500960124277800f009e00340d8867701e60a840bf400d80960014049804f1e9e1bb2002c049002608540258049038a05f400281e903f50016025833f009605f402482a10aca00340cc8745000a252c12741c5a09e19cc029416f80963d3a059c04b016505963178164806b1054512848915e62e14382824703a100c60f58035006102a615a816e803b007405441c3803a09ea098c2b50261043e00e810e837b007436241b7803a1b4a03dc01d00f5046600e8118836b00740da40b7803a02da047c01d011d05fe00e817e836700743ec41af803a06ba085c01d021501a600e8068835b00743e740c3803a030a0cec01d1069061600e86e683030ad42c240d5856a03520bec01d185d05d600e87fe82c7007449b415f803a1dfa0aec01d0729055600e81c4829300744834141803a2442095c01d119d049e00e8902822f00744874113803a23fa080c01d120103f600e893281e7007447e40f1803a2412076c01d11e5038e00e894881c3007446840d3803a23da068c01d1199030600e88d6817b00741c240b9809644d2058c04b016219c41dc87970c521782058c04b226e263c7a88ff30162012c4c78f510ce20ee43cb838300d6114c05c80bd021502e625f804b016644dc1c18537198e32f40de8c71197e041481a87b70972060423740b1a26e012c33883b91eea063c3fe804d0a4e263c7a8912f0f2e024449e8415089e03b2056c04b225d01e603c824e81573b2c09e8ec8815320d42bb80b68127007404940a180960132038c01302f9018614d82ac80a7049c025c37d009215342a787970096028c315804903f60a8412084c10c8e144c2708fc300260e0c024845b0562013c1fe8155031a06647ba800d01862aec0ae404b80920a8402587970c5602c2025c0490f2e0a842a7854d20ee138440191df2386144c089801501c2040201fd0df0eba1e2c3af87910aee3eb429e8140807b168c3b84039854e082a015c07d1052058a012c071080d00862d78280803b008400e883e804300f4015802112de0e0c4d3895d077e14741bf89a0804300940db802b0706008456b8a0b052e10cc82f40218706030401f803902e2020c01081b70056282c21f925c807f00840158383004a2b6486f875f0eba1a8c3548a0b01161dba012c1b7004a00841bf801d0056140421181e10a2e1f0a012c021005600f41c1802505a2012c00e803e80972b6429f8ab4804b034c012802b007a0aaa012c02100721624337801d0056030401e8e5307263fcc037850101f900860158383001e19a401082a5146d008601c802b007a00842d682c70a0a1624155402185360e0c007801d0056030405c8a5b06fe00843e387c303ca07ec15c8531041d008652890df0eb61cdc36d875f0d4620f44208a2b0eaa270430584cf14ea009200ec02b007a0e0c009801d0042018c02980f30cd24b3201fc0c10d0900e617d802b8182070c88f802b007200fc009804b00c206cc095898d0766028415c80d10fda0522030c0c100563124025c03f00260e0c00e8039005614f427e81db188d00fe01c80c10056447c61a8c3906be30dc7ca81b3186500e6060802b0386045c33981b3057e02ac314861303420ae40fc878d004230dc15b8c34805700e41bf802b0572070c06081b3057e07e401f86730c52184c055878d004206140af847b09123ccc0ba403f805600e415c81f9057e06cc06088f506fe447c1c180b90922) (ReplayFast.packedGroup 6 0x13f400a40018002050a03ec001023101ee000808280f3000403d40778002046a007c001001d018e000806280e70004047406d800208a2035c001036501a6000817480cf00044ce40658002262a030c00101a5016e000896280af00044d3402b852200b2012c001003e014c015805f002a0094007805709fa076a02bc05300be005441f800122050096000801f00a600ac02f8015004a20fc03640258126007c015805300be009402b807100ba016c07d405780020c84015805f003e014c00a82cb06122a4c1d9805b005a12fc2bb857306621c7428084f906c6231c3b4819b198d009600080bd06da00ac02f801f00a600541d9810901260c7c25283312212075438e867f2376160c0128db2805700ac02b405b87b6178202bc01f00a601060498fae805700ac00f83fd0002046c0068013009e06c403780f712fa25ec27e8577046d00ae006807d07b6028a00fc01f00ae016c1fe801303c60104339800d000a43e47eb802a80b7015c00f8005012643e42f04057800a024c0308faf003e0ff402b81e307fe016c09580870a75016e000800f009e03dc19a405780c200b400280150126007c02b8091143a088c038840f03460d8c38e8cc3194e016c65f40618002004c0f1804f023600341fe804105e206cc04580b702b6198c06b87c10255017e000800d021e01ea02bc049002a0f341e8801f01b6048c1b2884480830004009806302ea013c8bf8040803f0014000805708b219cc02f807b003d017e22c867300ae017c0008013001a018c02780a5034d017e02b801f87a2007a02bc5f1089e449c21382f3031a19cc7ba804908b1007e227805700be001422c8ae91fae19cc0dc805d105e007a02fc121239a059202bc00500ae113c1f082fd01f60e74002874f037a178202bc3b3089e116433982f3224e0e8c1d080671ec20a6c02b835f0029015e72791b51cf230dc6fd82ad1cb9007e2ff824f00f20e040f9801f049901366a3804b86c631c2016ce550092005473183630126332a013c0010179009602480690037006c00a89410d7619fc00a8363003a30d200dc01b005a00542518beb198e076465e8695197d006e0eb80150456006c2188f9d1975006e00a822b197615c40eb80152212075411586f1233a071c00a801b09b615b406f8cbd024a0ed40308c9a803b000405e8e5706da017a00bc01506c6024401a8cc2802b30e400e80011b76009c73f8015199202f4733836d032e46ea00ac01500d207f200ace7f1872005c00086bb0cfe005405e4017803a39840128093003a024449691cd002d00966dd84a90052076200ec001003a39841d980930122178405e8377004a1074123810c804b354c47883bd1cea05e4729401d800239840b5836d017900561b691bb1ccd0006049801501da000400e8024800300240128015045e012c29b82d506fa3ccc0d280011d66335c05f82688003012c01282d5014600541be8487082a3ccc0d28009000214dc19086970052013466c8ce319ba12e48c187730ef219fc3258725227a0e2c198404d8052012c34b80010a6e0d8c05f8be91d6d0096012801500960df40268f330f6207cc7d7404d80960242012c025002a05f4059804b06fa084404885e11e6610b480980991f9e049c52e90db009d00960fe801501da007200ac37d004a02ec026804b000205b402b85371e6601940f98015010a001c03b80731e5208c423d84af069201ac31884bf0b5e04b470385e10ef210b43928533066201c2042c0bb004a015c11a834d017226340358084802b02ec01280651e66015c056867905960afc89b815f04da08d400a8007004a02ec02b804d0156012c794847d095e059c142806b0c6216bc26b82db022a04ec147822280cb0cec026804b03f213540ef80cd00ca057c3a5813280cb20b439f85ed14a1009605d80570142149c11a8073015a19c401280b10462055409c85250fe2023405580c302c60374032840521fa0b42061c5d72282041c49a40bb80960134048408d8ce2012c046845880af013402b4085809a012c22d8a1704890136098804c80cb0b1c16783f902aa02ea026c5df02fe013419d8065025219640508013001a030c0938a5d07120df43fa81ab14a101360bf85df010a03e4162804b0f3610b403281290cb20284231875f0df60134088814f0aee15fc32a8ab7159e0a3c1fb90b915a9013603281290cb2012c3cd842d08c61d7c3c8817f0bbe021407c82c501422ae456e80e70ae201ac02641118b22094207cc0f902fe0e24025879b085a021403280a10bbe04f42bc8111050604da09ec04b0f36044407f828315a10446025879b233a195207cc04b0f3610b4032817f0bbe0e2405089a90af226aa042c17f00ca028407c83f307fe0e2404240f980ca028422d80a281e33ad467283631d95021600980c3029603c48fe8085028103c652e857705290216009825723fa28d202bc04b1f5d01060c283288003024c020804b0001010602080b302fa0bea020c37d1e6603e4027833b0222012c29b8041061a015c0428d0d17ee32cc67684d9005247441764085809e06c404280f301e219b4221879520fd01061be8f3301f2013c19d8111008202140c280f301e202c43a481da808303e41be8cb3198e010409e815f0cb2049c5158a5104664342088c04b0f2e1c3207cc04b081d0156148806e8013))) (q (q (ReplayFast.packedGroup 6 0x40eb803109520764360872500de068c078402180aa3ad200ec40307fe00840038001000a014c0278013016a008c04f8313005e0974420883d14a610fc00e4023824e3fac0a440218042080400c402180320b340038021002600d400082d300260034014809f037626f4017804316a619dc3ad84d91f56008c36d86d1231e0142014c3ff0292000c014804e806b00340008141013e021c01740218026147c1fd800d060619a401a8037000229c442d8a7d10ba05042d0809f037626f4017804316a61d6c10180230eda008416b811f0d1100de527827901f900d600986690a3e0fec0068303006a000441b8a491072040452689bd013e06ec01785a10eb619dc3b68603003900d60098001006a0ffc12985e50cd2147c01b81bb00ae044c01e876316d100de28f800d09a100d60e0881b01de0ffc000804f04a640240d880ae804b1adc012401d813e147c80391f103a61d6c24b84c50db61c0c0228f8e8027007402c803705e2018400982cd006a25a44ab806520a600e201ac013021600d402dc65f087a03fc0fb857f03161d7414f86a906c6260c02e401d800e0c4c00e4037806e0004027800f032203ca01bc0011451004e02d8037002601860008a34806f00dc02e80f700360afc00080e480bb000402740378ce6413c01b40138026016e0008a3280b300045154013802600fe0038005010500de0008968802701dc0068013007e25a201ac3fd0209007600080f28037000c0374017801e208c87986692251000e0518003001a0432001c093010a0f6c00d85fb0126001400a80910276009c01a81cd06da1d6401b816d002e30d465e801d1cb6395c011872f0e56156c06c84b9008e000c3b5807f010213c40304017800a005400d8093006e05b41ed85fb0276073400b83630ab62fac65f84b9008e46ec191867f09e2461a01bce5f06c6331a00dc005002a00dc00d80a51b61015e0dd811680a702d400a404382a226f201dc001007607f4000800f000a07ec0ef804303ca05740da811d0029010e021806900c647740394043800a1cc40de8fae80770ff410a40298206060a010c40b0086011c1f44019800e00e404380930042006427e84fb0a0225f402789770d8e110c27689690eba1aa4399802912f600ec19d836700a60fcc019897280a7009c1b68005080a0ecc2278cf50342341c2f481f48053013c0028171206a05ea00cc0210072024c04380270032014c0278969088600a42764053807208e4013800512c2014c21690eb087617c44af805912ca33bc01c802700a610ec0028cf701d2004c0dd86690a221e0c06380c50a8a1ca4263869a80a700e400c8957200e00a63ae873306d20cec56940218072021c0dd8669085e15643ad875d0ec21d4c39985110f06014c02787e30fca004c28081e707aa029c063836b093600a431b851b0a32061c04d809d00421042029c0390ab21d74354808708e100ee5698026807300040954033806615ec068805b137a1d7c3c880e712b200e4189895c8073016c068804f04f2312c4ab4033820610fc8bf83b30b7615ec08680eb0b2606c41a8875d0d521d84288875f0f22039c7c8803900a600ec625803280a7019c1788056807700ec070851f077e04aa01dc15312da0bc4019403993220bc44c9403392de054c060402584b6147c370908d0f2500861cb871d06620e441c786868017067c01c4007801e0006005806d00a6024c0008007001601b401083b3004a164c21840258016004c00a8571007500860038025063a002c009801500da00047fe8020804b001c18f892d00260054012808f239a0242012c00700260d8c1458c8680170ffc049800b000e00940028033014210c2019c4030b260014003809300160c740128629038e0f0c18f402580260014046400b81260014003814f0749001e0038093001600940a78147029a058483d847b03f601d40448246804b001c00580930131002e8f28007804a002c03680130126014c003807100ba03ea003c013001601b4012809300a600cc6a88e81081e0a3c0034033804a024c00580330026132401d8049002900ce24d8013012612fc005806d06621c7c3418053002a0d8c2809183197d0096002800b00da2d540008f950425002e005800516aa009400991a90bc100960098fae80430094045400b802600b41fd83ff000a004c005861b004203ec09a80130066068c1478727186238f434991668043004c00a80cb17fe351c0758d431a9207342ab84b900f62154010819280f70c8403d81f509e63ee2005c01307fe001400a80cf10aa022a003c05d1c85000600085d70016174c0558f75031a025c0ee800700fa0be204bc097000102ae000800b05f501f60fd83fd095e05dc55289cf01aa03d411240018002100c036400180020b34009801507fa00ec03e40018026005420183fd007601ec27f80e300022b42044c23f0111023e009808e81470f74012409980263fcc2f0403b802613bc05180ab002600ec04c40ab89de004c18f801b014b0d8c64340a39272215406481450121028618e83c7063d02661d98ff3227604ba047cdad045632e2046c0150117140403d406d800a022c046801f00da004c2808014811b024c009815681170234037808b0126004c024804d0029022e7ce808a811b3d0c045c01f021901160228050810b1784024873a8107) (ReplayFast.packedGroup 4 0x2c00082cb0027013c0048025006a00640038001001619a47688a4505e200f2004c007000a002402f80828013001c0028009007e02fc049924719c5002e009800b001a04d400e8003004e05640214013800a002c00680408017002c03c803a801f073c00d400b8016004c01d800f05a205e487e8b55080a0f640424013800600b401d8049002a003c000825d0aee1c84049801f0089003e01d8001058e0fe41fe8823002e03fc426400b8076000c02480150002003c00581f9005200c4011853903be011c0258095002600dc01583b307e62ab41c48b610529012e01880030092005400082c70bae0ff43f4835f0a6500ae017828f00550116438804c806f21c4017402783e600dc0134043801600a401191670d1a19fc2e48026803b08bc00e401383de004a01ec06b002500de8588012806b312c009400b801636e2018c00b1b6100be0058d168057002c6d640298016304a011c00b1b65008612580128017075c0fe805f0006002c8d480930109002e0248093001606540eb841701d6157c146836318e5004616f81248017000c01080230bae00448d0802907e60c5c0058319002212442b1920303ae07e415f8271068209fa014c01105f5008e0eb81fc8043024c01180210092017c00a802b0095008e0eb802100be0bf2010c021000a)) (q (ReplayFast.packedGroup 2 0xe003800b0012413c33986410592003400180250e8a00d401080110e7217fa004c0070016000400b800900260afc4de81db0ebe1e4400d897b006625ac4b9801901cd006e00380010026013c4de875f0d46017c0dd800301ee00bc09f81f31a92182c69440198ae2007a009c007001600040094017800e) (q (ReplayFast.packedGroup 1 0x400180390012070c15f800e80130024003800b0002013c1658003007219a400280a905e210b406b8100801300040018039036e050402d83fd0291) (ReplayFast.packedGroup 0 0x70002002c00180050012003400a904f0ce613f40a040098016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31166 : (runProg 6 (evenMask 217) (s31166,get4 s31166 0) p31166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h48 h78 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4096,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,(R Z5126 u78 78),Z1025,Z1025⟩,⟨(R u108 Z2284 108),(R Z6735 u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3177,(R Z7354 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u38 Z256 38),Z4460,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1282 u90 90),Z5436,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2529 113),Z6899,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,(R (R Z7565 u88 88) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z476 26),(R Z4787 u86 86),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6008 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2769 38),Z7015,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3579,Z7814,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z727 15),Z4954,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2066 104),(R (R Z6356 u28 28) u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2992,(R Z7144 u99 99),Z2992,Z2992⟩,Z3817⟩⟩,⟨⟨⟨Z35,(R Z4148 u78 78),Z35,Z35⟩,⟨Z1083,(R Z5190 u78 78),Z1083,Z1083⟩,⟨Z2341,(R Z6777 u68 68),Z2341,Z2341⟩,⟨(R u94 Z3218 94),Z7419,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z309 15),Z4545,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1364 u28 28),Z5492,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2547 49),Z6924,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,Z7629,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z529 15),Z4827,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6088,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),Z7049,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3635⟩,⟨⟨(R u79 Z753 79),Z5004,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2115,(R (R Z6456 u28 28) u98 98),Z2115,Z2115⟩,⟨(R u63 Z3024 63),(R Z7192 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4271 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1168,(R Z5349 u86 86),Z1168,Z1168⟩,⟨(R u48 (R u38 Z2362 38) 48),(R (R Z6815 u68 68) u116 116),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨(R u127 Z3250 127),(R Z7497 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z370,Z4708,Z370,Z370⟩,⟨Z1426,Z5690,Z1426,Z1426⟩,⟨(R u113 Z2635 113),(R Z6951 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z7677 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4858,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u38 Z1875 38),Z6166,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2877,Z7081,Z2877,Z2877⟩,Z3688⟩,⟨⟨(R u79 Z790 79),Z5049,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2153,(R Z6580 u99 99),Z2153,Z2153⟩,⟨(R Z3092 u44 44),(R Z7217 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4318,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1198,(R Z5395 u86 86),Z1198,Z1198⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6873 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7529 u88 88) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4748,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1479 94),Z5850,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2732 113),(R (R Z6979 u28 28) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,(R Z7758 u98 98),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z634 15),(R Z4916 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1942 38),(R Z6256 u98 98),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2946 113),(R (R Z7108 u28 28) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3761⟩,⟨⟨(R Z940 u20 20),(R Z5089 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2187 u98 98),(R Z6708 u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3126 63),(R Z7263 u99 99),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,(R Z5142 u78 78),Z1048,Z1048⟩,⟨Z2302,(R Z6744 u68 68),Z2302,Z2302⟩,⟨(R Z3199 u30 30),(R Z7366 u99 99),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u38 Z265 38),Z4488,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1287,Z5447,Z1287,Z1287⟩,⟨(R u113 Z2534 113),Z6904,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R (R Z7588 u98 98) u99 99),Z3327,Z3327⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4793 u86 86),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6028 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2790,Z7032,Z2790,Z2790⟩,⟨Z3594,Z7839,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z735 15),Z4961,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2084,(R Z6380 u88 88),Z2084,Z2084⟩,⟨Z3003,Z7151,Z3003,Z3003⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1092,(R Z5315 u86 86),Z1092,Z1092⟩,⟨Z2345,(R Z6785 u68 68),Z2345,Z2345⟩,⟨(R u94 Z3222 94),(R Z7432 u28 28),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z328 79),Z4552,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1371,Z5502,Z1371,Z1371⟩,⟨(R u49 Z2551 49),Z6933,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R (R (R Z7643 u28 28) u98 98) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z544 79),Z4835,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6104,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),(R Z7054 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3642⟩,⟨⟨Z758,Z5010,Z758,Z758⟩,⟨Z2130,(R Z6480 u28 28),Z2130,Z2130⟩,⟨(R u127 Z3049 127),Z7200,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4288 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),(R Z5357 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z2366 38),(R (R Z6827 u28 28) u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3254 127),(R (R (R Z7502 u28 28) u88 88) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4728,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u84 Z1437 84),Z5732,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2668 u36 36),(R Z6957 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3505,(R (R Z7686 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u108 Z601 108),Z4888,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1918 u102 102),(R Z6188 u28 28),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2884 u40 40),(R (R Z7086 u88 88) u99 99),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5056,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2159 u44 44),Z6616,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7225,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1205 u20 20),(R Z5401 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z6882 u68 68) u116 116),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7538 u88 88) u99 99),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4753 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1483 94),Z5886,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2743 113),(R Z6995 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3550,(R (R Z7766 u98 98) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z659 79),(R Z4937 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6280,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2955 113),(R Z7114 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3765⟩,⟨⟨(R u84 Z950 84),(R Z5095 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6716 u68 68),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3139 63),Z7270,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4057 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4125 u78 78) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),(R Z5173 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2318 u47 47),(R Z6749 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3208,(R (R Z7399 u28 28) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4508,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1308 26),Z5457,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2538 113),Z6909,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z7595 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4798 u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1629 u28 28) u30 30),Z6044,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7036,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3614,(R Z7852 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z744 79),Z4979,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2090,(R Z6400 u88 88),Z2090,Z2090⟩,⟨(R Z3013 u90 90),(R Z7167 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1130,(R Z5324 u86 86),Z1130,Z1130⟩,⟨(R u48 Z2351 48),(R (R Z6793 u68 68) u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3233 63),(R Z7452 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4656,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,Z5601,Z1382,Z1382⟩,⟨(R (R Z2593 u98 98) u116 116),Z6942,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3458,(R (R (R Z7649 u28 28) u98 98) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z557 79),Z4847,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u36 36),(R Z6124 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2850 127),Z7067,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3671⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5034,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2135,(R (R Z6536 u98 98) u99 99),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R (R Z7205 u88 88) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3885⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4302 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1184,(R Z5365 u86 86),Z1184,Z1184⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6844 u68 68) u98 98),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3259 127),(R (R (R Z7509 u28 28) u88 88) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4736,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1443 u90 90),Z5737,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6967,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3524,(R (R Z7739 u98 98) u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u108 Z610 108),Z4902,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1923,Z6212,Z1923,Z1923⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7092 u88 88) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5077 u78 78) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2166 108),Z6628,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3107 108),(R (R Z7248 u98 98) u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4360,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1236 26),(R Z5407 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2515 49),(R Z6887 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7545 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4760 u78 78),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u94 Z1530 94),(R Z5964 u68 68),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u38 Z2756 38),(R Z7000 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3564,(R (R Z7773 u99 99) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z689,(R Z4944 u86 86),Z689,Z689⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6296 u88 88),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2965,(R (R Z7128 u98 98) u99 99),Z2965,Z2965⟩,Z3774⟩,⟨⟨Z969,(R Z5101 u78 78),Z969,Z969⟩,⟨(R Z2241 u99 99),(R (R Z6721 u68 68) u98 98),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3153 127),Z7289,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4130 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z5180 u78 78),Z1077,Z1077⟩,⟨Z2328,(R Z6756 u68 68),Z2328,Z2328⟩,⟨(R u94 Z3213 94),(R (R Z7408 u88 88) u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z300,Z4532,Z300,Z300⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z5486,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2543 49),Z6916,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,Z7610,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z518 15),Z4806,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1645 94),(R Z6064 u98 98),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u63 Z2808 63),(R Z7043 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3619⟩,⟨⟨(R u79 Z748 79),Z4990,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2107,Z6436,Z2107,Z2107⟩,⟨(R Z3017 u90 90),(R Z7171 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4267 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1153,(R Z5344 u86 86),Z1153,Z1153⟩,⟨(R u38 Z2356 38),(R (R Z6804 u68 68) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3241 63),(R (R Z7489 u28 28) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z353,Z4684,Z353,Z353⟩,⟨Z1390,Z5607,Z1390,Z1390⟩,⟨(R u49 Z2597 49),(R Z6946 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R Z7663 u28 28),Z3467,Z3467⟩⟩,⟨⟨Z576,Z4853,Z576,Z576⟩,⟨(R Z1789 u36 36),Z6148,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2860,(R Z7072 u98 98),Z2860,Z2860⟩,Z3682⟩,⟨⟨(R u15 Z766 15),Z5040,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2143,(R (R Z6560 u98 98) u116 116),Z2143,Z2143⟩,⟨Z3068,(R (R Z7212 u88 88) u116 116),Z3068,Z3068⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4308 u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1191,(R Z5370 u86 86),Z1191,Z1191⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6859 u68 68),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3264,(R (R Z7523 u88 88) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z426 1),Z4743,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1468 u30 30),Z5750,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2707 49),(R (R Z6973 u28 28) u99 99),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3531,(R Z7746 u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z620 15),(R Z4908 u78 78),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u38 Z1932 38),Z6232,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2929 49),(R Z7097 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3756⟩,⟨⟨(R Z887 u20 20),(R (R Z5083 u78 78) u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z2174 108),(R Z6692 u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3116 108),(R (R Z7254 u98 98) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4041⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4368,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1261,(R Z5415 u86 86),Z1261,Z1261⟩,⟨(R u113 Z2525 113),Z6893,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z472,(R Z4766 u78 78),Z472,Z472⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R (R Z5984 u28 28) u68 68),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨(R u38 Z2763 38),(R Z7008 u99 99),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3574,Z7804,Z3574,Z3574⟩⟩,⟨⟨(R Z695 u30 30),(R Z4949 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z2013 104),Z6336,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u26 Z2980 26),(R (R Z7134 u98 98) u116 116),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3799⟩,⟨⟨(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R Z5120 u78 78),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6729 u68 68),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3164 127),(R (R Z7310 u88 88) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4098,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,(R Z5135 u78 78),Z1037,Z1037⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6736 u28 28) u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3185,(R Z7356 u98 98),Z3185,Z3185⟩⟩,⟨⟨Z261,Z4464,Z261,Z261⟩,⟨(R Z1283 u90 90),Z5440,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2530 113),Z6900,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7566 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u26 Z478 26),(R Z4788 u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6016 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2773 38),Z7023,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3589,(R Z7815 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),Z4955,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z6364 u88 88) u98 98),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2994,Z7148,Z2994,Z2994⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4160 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1086,(R Z5191 u78 78),Z1086,Z1086⟩,⟨Z2342,(R Z6778 u68 68),Z2342,Z2342⟩,⟨(R u94 Z3219 94),Z7421,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z315 15),Z4546,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1366 u28 28),Z5493,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2548 49),Z6930,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z7630 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z531 15),Z4830,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6092 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),(R Z7050 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3637⟩,⟨⟨(R u79 Z754 79),Z5005,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2116,(R (R Z6460 u28 28) u99 99),Z2116,Z2116⟩,⟨(R u63 Z3025 63),(R Z7193 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4272 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1171,(R Z5350 u86 86),Z1171,Z1171⟩,⟨(R u48 (R u38 Z2363 38) 48),(R Z6817 u68 68),(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨(R u127 Z3251 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4722,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1427,Z5705,Z1427,Z1427⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6953 u88 88),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3496,(R Z7683 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4884,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1885,Z6168,Z1885,Z1885⟩,⟨(R Z2880 u40 40),(R Z7082 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3697⟩,⟨⟨(R u79 Z792 79),Z5050,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2154,(R Z6588 u99 99),Z2154,Z2154⟩,⟨(R Z3093 u28 28),(R Z7218 u99 99),(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4322,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1202,(R Z5396 u86 86),Z1202,Z1202⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6879 u68 68),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 Z3269 63),(R (R Z7530 u88 88) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4749,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1480 94),Z5851,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2733 113),(R Z6980 u28 28),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3545,(R (R Z7763 u98 98) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z656 79),(R Z4918 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1943 38),(R Z6260 u99 99),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2947 113),(R (R Z7109 u28 28) u99 99),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3762⟩,⟨⟨(R Z941 u20 20),(R Z5090 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2189,Z6712,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7264 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4049 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4112,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R Z5145 u78 78),Z1063,Z1063⟩,⟨Z2313,(R (R Z6745 u68 68) u116 116),Z2313,Z2313⟩,⟨(R Z3200 u30 30),Z7387,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u38 Z267 38),Z4492,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u26 Z1296 26),Z5451,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2535 113),(R Z6905 u28 28),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7589 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R Z507 u78 78),(R Z4794 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6032,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2800 u102 102),Z7033,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3595,(R Z7841 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4963,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z2086,(R Z6388 u88 88),Z2086,Z2086⟩,⟨Z3005,Z7159,Z3005,Z3005⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4180 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z5316 u86 86),Z1095,Z1095⟩,⟨Z2347,(R Z6789 u68 68),Z2347,Z2347⟩,⟨(R u94 Z3223 94),(R Z7445 u98 98),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z331 79),Z4628,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨(R u113 Z2572 113),(R Z6934 u28 28),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3454,(R (R Z7644 u28 28) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z551 79),Z4836,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6112,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),(R Z7058 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3644⟩,⟨⟨(R u15 Z759 15),Z5011,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2131,(R (R Z6484 u28 28) u116 116),Z2131,Z2131⟩,⟨(R u127 Z3050 127),Z7201,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4292 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),(R Z5360 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2367,(R (R Z6828 u28 28) u68 68),Z2367,Z2367⟩,⟨(R u127 Z3255 127),(R (R (R Z7503 u28 28) u88 88) u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4732,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u84 Z1438 84),Z5733,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6958 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3506,(R Z7687 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z603,Z4891,Z603,Z603⟩,⟨(R Z1919 u102 102),(R Z6196 u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2885 u40 40),(R Z7087 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5073 u78 78) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2162 u44 44),(R Z6618 u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3097 u28 28) u44 44),Z7226,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4327,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1207 u20 20),(R Z5402 u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z6883 u68 68),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 Z3273 63),(R Z7542 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4755 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R Z5918 u99 99),Z1491,Z1491⟩,⟨(R u113 Z2744 113),(R Z6997 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3551,(R (R Z7767 u98 98) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z660 79),(R Z4939 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6284 u116 116),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z7115 u28 28) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3767⟩,⟨⟨(R u84 Z951 84),(R Z5097 u78 78),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 Z2218 108),(R (R Z6717 u68 68) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),Z7279,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4126 u78 78) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),(R Z5175 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2319 u47 47),(R (R Z6750 u68 68) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u94 Z3210 94),(R (R Z7401 u88 88) u98 98),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4512,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5461,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u113 Z2540 113),Z6913,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z7596 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4800,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1630 u30 30),(R Z6048 u88 88),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7037,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3615⟩,⟨⟨(R u79 Z745 79),Z4980,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2095,(R Z6404 u28 28),Z2095,Z2095⟩,⟨(R Z3014 u90 90),Z7168,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4256 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,(R Z5325 u86 86),Z1133,Z1133⟩,⟨(R u48 Z2352 48),(R (R (R Z6794 u28 28) u68 68) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3234 63),Z7485,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4668,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1387,Z5602,Z1387,Z1387⟩,⟨Z2594,(R Z6943 u116 116),Z2594,Z2594⟩,⟨Z3460,(R (R Z7650 u28 28) u98 98),Z3460,Z3460⟩⟩,⟨⟨Z562,Z4848,Z562,Z562⟩,⟨Z1782,(R Z6132 u98 98),Z1782,Z1782⟩,⟨(R u127 Z2852 127),(R Z7068 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3672⟩,⟨⟨(R u15 Z763 15),Z5035,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2136,(R Z6540 u98 98),Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R (R Z7206 u88 88) u99 99),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3974⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4303 u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1185,(R Z5366 u86 86),Z1185,Z1185⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z6845 u68 68) u98 98) u116 116),(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨(R u127 Z3260 127),(R (R Z7510 u28 28) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z406,Z4738,Z406,Z406⟩,⟨Z1447,Z5740,Z1447,Z1447⟩,⟨Z2700,(R Z6968 u116 116),Z2700,Z2700⟩,⟨Z3525,(R (R Z7740 u98 98) u99 99),Z3525,Z3525⟩⟩,⟨⟨(R Z612 u68 68),Z4903,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u38 Z1929 38),Z6220,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2912,(R Z7093 u88 88),Z2912,Z2912⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5080 u78 78) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2168,Z6660,Z2168,Z2168⟩,⟨(R u108 Z3109 108),(R Z7249 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4362,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1239 26),(R Z5409 u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u49 Z2516 49),Z6888,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3294 127),(R Z7553 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z463,(R Z4761 u78 78),Z463,Z463⟩,⟨(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R Z5968 u68 68),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94)⟩,⟨Z2757,(R Z7003 u99 99),Z2757,Z2757⟩,⟨Z3566,(R Z7785 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R Z692 u30 30),(R Z4945 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6312 u98 98),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u26 Z2969 26),(R Z7129 u98 98),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3793⟩,⟨⟨(R u84 Z998 84),(R Z5115 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6723 u68 68),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7290 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4132 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5184 u78 78),Z1079,Z1079⟩,⟨Z2329,(R Z6760 u68 68),Z2329,Z2329⟩,⟨Z3214,(R Z7409 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z302 15),Z4536,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,Z5488,Z1341,Z1341⟩,⟨(R u49 Z2544 49),(R Z6918 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z7611,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z519 15),Z4810,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1648 94),(R Z6068 u99 99),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u63 Z2811 63),(R Z7044 u99 99),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3620⟩,⟨⟨(R u79 Z749 79),Z4995,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2108,(R Z6440 u116 116),Z2108,Z2108⟩,⟨Z3018,Z7172,Z3018,Z3018⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4268 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1154,(R Z5345 u86 86),Z1154,Z1154⟩,⟨(R u48 (R u38 Z2359 38) 48),(R (R Z6805 u68 68) u88 88),(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7491 u88 88) u98 98),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z356,Z4692,Z356,Z356⟩,⟨Z1392,Z5635,Z1392,Z1392⟩,⟨(R u49 Z2598 49),(R (R Z6947 u28 28) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R (R Z7664 u28 28) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z586 u28 28),Z4854,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨Z2870,Z7074,Z2870,Z2870⟩,Z3683⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5041,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2144,(R Z6564 u98 98),Z2144,Z2144⟩,⟨Z3071,(R Z7213 u88 88),Z3071,Z3071⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4309 u86 86),Z194,Z194⟩,⟨Z1192,(R Z5371 u86 86),Z1192,Z1192⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R Z6860 u68 68) u116 116),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7525 u88 88) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4744,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1470 u30 30),Z5751,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2719 49),(R Z6974 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,(R Z7747 u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z621 15),(R Z4909 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1933 38),Z6236,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),(R Z7098 u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3758⟩,⟨⟨(R u84 Z906 84),(R (R Z5085 u78 78) u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z2175 108),Z6696,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3119 u116 116),(R Z7255 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4042⟩⟩,⟨⟨⟨Z247,Z4424,Z247,Z247⟩,⟨Z1273,(R Z5416 u86 86),Z1273,Z1273⟩,⟨(R u113 Z2526 113),Z6895,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3316 u112 112),(R Z7562 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4767 u78 78),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R (R Z5992 u68 68) u98 98),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94)⟩,⟨(R u38 Z2765 38),Z7012,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3575,(R Z7805 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z696 u30 30),(R Z4950 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z2029 u99 99),Z6344,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u26 Z2981 26),(R Z7135 u98 98),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3800⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R Z5122 u78 78),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6730 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3165 127),(R Z7316 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1045,(R Z5136 u78 78),Z1045,Z1045⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z6738 u68 68) u98 98),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3194,(R Z7358 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u38 Z262 38),Z4468,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1285 u90 90),Z5441,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2531 113),Z6902,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7576 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z481,(R Z4791 u86 86),Z481,Z481⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6020 u68 68) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2775,Z7026,Z2775,Z2775⟩,⟨Z3591,(R Z7816 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z731 15),Z4958,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z6368 u88 88) u99 99),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2997,(R Z7149 u116 116),Z2997,Z2997⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4164 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5192 u78 78),Z1088,Z1088⟩,⟨Z2343,(R (R Z6779 u68 68) u88 88),Z2343,Z2343⟩,⟨Z3220,Z7422,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z318 15),Z4547,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1369,Z5497,Z1369,Z1369⟩,⟨(R u49 Z2549 49),Z6931,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R Z7631 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z539 79),Z4831,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6096,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),Z7051,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3639⟩,⟨⟨(R u79 Z755 79),Z5006,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2121,(R Z6464 u28 28),Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z7198,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4284 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1174,(R Z5351 u86 86),Z1174,Z1174⟩,⟨(R u48 Z2364 48),(R (R (R Z6819 u28 28) u68 68) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3252 127),(R Z7499 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4724,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u84 Z1428 84),Z5725,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2652,(R Z6955 u88 88),Z2652,Z2652⟩,⟨Z3498,(R Z7684 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z594,Z4886,Z594,Z594⟩,⟨Z1887,Z6172,Z1887,Z1887⟩,⟨(R Z2882 u40 40),(R (R Z7083 u28 28) u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3703⟩,⟨⟨(R (R Z810 u78 78) u112 112),Z5054,(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z2155,(R Z6596 u99 99),Z2155,Z2155⟩,⟨(R (R Z3094 u28 28) u44 44),Z7223,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4324,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1203 u20 20),(R Z5398 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z6880 u68 68),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7533 u88 88) u99 99),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4750,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1481 94),Z5867,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2738 113),(R Z6981 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3546,(R Z7764 u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z657 79),(R Z4919 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1944 38),Z6264,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2952 113),(R Z7110 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3763⟩,⟨⟨(R u84 Z948 84),(R Z5091 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2203,(R Z6713 u68 68),Z2203,Z2203⟩,⟨(R u63 Z3128 63),Z7268,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4051 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1064,(R Z5146 u78 78),Z1064,Z1064⟩,⟨Z2314,(R Z6746 u68 68),Z2314,Z2314⟩,⟨(R Z3201 u30 30),(R Z7395 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4496,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u26 Z1297 26),Z5452,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2536 113),(R Z6907 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R Z7591 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4796 u86 86),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1606,Z6036,Z1606,Z1606⟩,⟨(R Z2801 u86 86),(R Z7034 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3596,(R Z7850 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z742 79),Z4964,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2087,(R (R Z6392 u88 88) u116 116),Z2087,Z2087⟩,⟨Z3008,(R Z7160 u116 116),Z3008,Z3008⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5320 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2348,(R (R Z6790 u68 68) u116 116),Z2348,Z2348⟩,⟨Z3224,(R Z7449 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z334 79),Z4640,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1376,Z5507,Z1376,Z1376⟩,⟨(R u113 Z2574 113),(R Z6936 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3455,(R (R Z7646 u28 28) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z555 79),Z4838,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 Z1729 38),(R Z6116 u88 88),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u127 Z2847 127),Z7062,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3649⟩,⟨⟨(R u15 Z760 15),Z5029,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2133,(R Z6488 u28 28),Z2133,Z2133⟩,⟨(R u127 Z3051 127),(R Z7202 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4296 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5361 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2368 38),(R (R Z6840 u68 68) u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3257 127),(R (R Z7504 u28 28) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4733 u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1439,Z5735,Z1439,Z1439⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6959 u28 28),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3517,(R (R Z7735 u98 98) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u108 Z604 108),Z4895,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1920 u102 102),(R Z6200 u99 99),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2888 104),(R Z7089 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5075 u78 78) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2163 108),(R Z6620 u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3100 108),(R (R Z7235 u28 28) u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4328,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1208 u20 20),(R Z5405 u86 86),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u49 Z2509 49),Z6884,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7543 u88 88) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z455,(R Z4756 u78 78),Z455,Z455⟩,⟨Z1493,(R Z5956 u68 68),Z1493,Z1493⟩,⟨(R u113 Z2745 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,(R Z7768 u98 98),Z3559,Z3559⟩⟩,⟨⟨(R Z669 u78 78),(R Z4940 u86 86),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1977,Z6288,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z7116 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3771⟩,⟨⟨(R u84 Z952 84),(R Z5099 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2219 108),(R Z6718 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3151 127),(R Z7287 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4059 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4127 u78 78) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),(R Z5176 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2326,(R Z6751 u68 68),Z2326,Z2326⟩,⟨Z3211,(R (R Z7402 u88 88) u99 99),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4524,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z5462,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨Z2541,(R Z6914 u116 116),Z2541,Z2541⟩,⟨Z3392,(R Z7601 u99 99),Z3392,Z3392⟩⟩,⟨⟨Z512,Z4801,Z512,Z512⟩,⟨(R Z1631 u28 28),Z6052,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7038,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3616⟩,⟨⟨(R u79 Z746 79),Z4984,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2099,(R Z6412 u98 98),Z2099,Z2099⟩,⟨(R Z3015 u90 90),Z7169,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4264 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1135,(R Z5326 u86 86),Z1135,Z1135⟩,⟨(R u38 Z2353 38),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3237 63),(R Z7486 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4672,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,Z5605,Z1388,Z1388⟩,⟨(R u49 Z2595 49),Z6944,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R (R Z7651 u28 28) u98 98),Z3463,Z3463⟩⟩,⟨⟨Z565,Z4851,Z565,Z565⟩,⟨Z1783,(R Z6136 u99 99),Z1783,Z1783⟩,⟨Z2855,Z7069,Z2855,Z2855⟩,Z3675⟩,⟨⟨(R u15 Z764 15),Z5036,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2141,(R Z6548 u98 98),Z2141,Z2141⟩,⟨(R u127 Z3062 127),(R Z7207 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3976⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4304 u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1186,(R Z5367 u86 86),Z1186,Z1186⟩,⟨(R (R Z2397 u78 78) u112 112),(R (R Z6846 u68 68) u98 98),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨(R u127 Z3261 127),(R (R Z7511 u28 28) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4739,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,Z5741,Z1465,Z1465⟩,⟨(R u49 Z2705 49),Z6970,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3528,(R Z7744 u98 98),Z3528,Z3528⟩⟩,⟨⟨Z618,(R (R Z4905 u78 78) u86 86),Z618,Z618⟩,⟨(R u38 Z1930 38),(R Z6224 u116 116),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2920 49),(R Z7094 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5081 u78 78) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2169,Z6668,Z2169,Z2169⟩,⟨Z3110,(R Z7251 u98 98),Z3110,Z3110⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4364,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1245 26),(R Z5410 u86 86),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R u49 Z2517 49),(R Z6889 u28 28),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3295 127),(R Z7555 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4763 u78 78),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z5976 u68 68) u88 88),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u38 Z2761 38),(R Z7005 u99 99),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3569,(R Z7793 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z693,(R Z4946 u86 86),Z693,Z693⟩,⟨(R u104 Z2006 104),(R Z6316 u99 99),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2977,(R Z7131 u98 98),Z2977,Z2977⟩,Z3794⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),(R Z5116 u78 78),(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨(R u108 Z2271 108),(R Z6727 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3162 127),(R Z7291 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4140 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,(R Z5185 u78 78),Z1080,Z1080⟩,⟨Z2330,(R Z6762 u68 68),Z2330,Z2330⟩,⟨(R u94 Z3216 94),(R Z7410 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z305 15),Z4542,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1362 u28 28),Z5489,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2545 49),Z6919,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z7627 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z524 15),Z4811,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1657 u88 88),Z6072,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2814 63),Z7045,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3632⟩,⟨⟨(R u79 Z750 79),Z4999,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2110,Z6444,Z2110,Z2110⟩,⟨(R u63 Z3019 63),(R Z7188 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4269 u86 86),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1155,(R Z5346 u86 86),Z1155,Z1155⟩,⟨(R u48 Z2360 48),(R (R Z6808 u68 68) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3248 127),(R (R Z7492 u88 88) u99 99),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z359,Z4700,Z359,Z359⟩,⟨Z1393,Z5650,Z1393,Z1393⟩,⟨(R u49 Z2610 49),(R (R Z6949 u88 88) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R Z7665 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z587 u44 44),Z4856,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u38 Z1873 38),(R Z6160 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2872,Z7078,Z2872,Z2872⟩,Z3684⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5044,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2145,(R Z6568 u98 98),Z2145,Z2145⟩,⟨Z3073,(R Z7214 u88 88),Z3073,Z3073⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4311 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1196,(R Z5372 u86 86),Z1196,Z1196⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6861 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7527 u88 88) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4745,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1471 u30 30),Z5752,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2727 113),(R Z6976 u28 28),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3538,(R Z7755 u98 98),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z622 15),(R Z4910 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1934 38),Z6244,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),(R Z7104 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3759⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5086 u78 78) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u108 Z2178 108),Z6700,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3124,(R Z7256 u98 98),Z3124,Z3124⟩,Z4043⟩⟩,⟨⟨⟨Z250,Z4428,Z250,Z250⟩,⟨Z1274,(R Z5417 u86 86),Z1274,Z1274⟩,⟨(R u113 Z2527 113),Z6897,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7563 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z474,(R Z4784 u86 86),Z474,Z474⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5996 u68 68) u99 99),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2767 38),(R Z7013 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3577,(R Z7812 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R Z697 u30 30),(R Z4951 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6348,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u26 Z2983 26),(R Z7136 u98 98),(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z3810⟩,⟨⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R Z5124 u78 78),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6731 u68 68),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3166 127),(R Z7318 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R Z5141 u78 78),Z1046,Z1046⟩,⟨Z2300,(R Z6742 u68 68),Z2300,Z2300⟩,⟨Z3198,(R Z7361 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u38 Z263 38),Z4472,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1286 u90 90),Z5442,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2532 113),(R Z6903 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z7577 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z500,(R Z4792 u86 86),Z500,Z500⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6024 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2781,(R Z7031 u116 116),Z2781,Z2781⟩,⟨Z3593,Z7817,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z732 15),Z4959,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2083,(R Z6372 u88 88),Z2083,Z2083⟩,⟨Z3002,Z7150,Z3002,Z3002⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4168 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1089,(R Z5314 u86 86),Z1089,Z1089⟩,⟨Z2344,(R (R Z6784 u68 68) u99 99),Z2344,Z2344⟩,⟨(R u94 Z3221 94),(R (R Z7424 u28 28) u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z320 15),Z4548,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1370,Z5501,Z1370,Z1370⟩,⟨(R u49 Z2550 49),(R Z6932 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,Z7632,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z543 79),Z4832,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6100,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),Z7052,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3641⟩,⟨⟨(R u79 Z757 79),Z5009,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2125,(R Z6472 u28 28),Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z7199 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4286 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1176 u88 88),(R Z5356 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2365 38),(R (R (R Z6826 u28 28) u68 68) u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3253 127),(R Z7500 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4725,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u84 Z1429 84),Z5730,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2658,(R (R Z6956 u88 88) u116 116),Z2658,Z2658⟩,⟨Z3501,(R (R Z7685 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u108 Z595 108),Z4887,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1891,Z6184,Z1891,Z1891⟩,⟨(R Z2883 u40 40),(R (R Z7085 u88 88) u98 98),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5055,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2156,(R Z6600 u99 99),Z2156,Z2156⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7224 u116 116),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4325,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1204 u20 20),(R Z5400 u86 86),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z6881 u68 68) u116 116),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 Z3271 63),(R (R Z7537 u88 88) u99 99),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4752 u78 78) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1482 94),Z5872,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2739 113),(R Z6993 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3547,(R Z7765 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z658 79),(R Z4920 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6272,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u113 Z2953 113),(R Z7112 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3764⟩,⟨⟨(R u84 Z949 84),(R Z5094 u78 78),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6714 u68 68),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3137 63),(R Z7269 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),(R Z5172 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2315,(R Z6747 u68 68),Z2315,Z2315⟩,⟨(R Z3203 u30 30),Z7397,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4504,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1298 26),Z5456,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2537 113),(R Z6908 u99 99),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R (R Z7594 u98 98) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z509 u90 90),(R Z4797 u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6040,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7035 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3613,Z7851,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),Z4965,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2089,(R Z6396 u88 88),Z2089,Z2089⟩,⟨Z3012,Z7162,Z3012,Z3012⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4188 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z5321 u86 86),Z1129,Z1129⟩,⟨(R u48 (R u38 Z2350 38) 48),(R Z6791 u68 68),(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨(R u63 Z3232 63),(R (R Z7450 u98 98) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4644,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨(R u113 Z2576 113),Z6938,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3456,(R (R Z7648 u28 28) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z556 79),Z4846,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1730 38),Z6120,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u127 Z2849 127),Z7066,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3651⟩,⟨⟨(R u15 Z761 15),Z5033,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2134,(R Z6492 u28 28),Z2134,Z2134⟩,⟨(R u127 Z3056 127),(R (R Z7203 u28 28) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3884⟩⟩,⟨⟨⟨Z146,(R Z4301 u86 86),Z146,Z146⟩,⟨Z1181,(R Z5362 u86 86),Z1181,Z1181⟩,⟨Z2380,(R (R Z6842 u68 68) u98 98),Z2380,Z2380⟩,⟨(R u127 Z3258 127),(R (R Z7508 u28 28) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4735 u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u84 Z1440 84),Z5736,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6961 u98 98),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3519,(R (R Z7737 u98 98) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u108 Z607 108),Z4901,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1922 u102 102),Z6204,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2899 104),(R Z7091 u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5076 u78 78) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 Z2165 108),Z6624,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3101,(R Z7236 u28 28),Z3101,Z3101⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4348,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R Z5406 u86 86),Z1235,Z1235⟩,⟨(R u49 Z2514 49),Z6885,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z7544 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z459,(R Z4757 u78 78),Z459,Z459⟩,⟨Z1499,(R Z5960 u68 68),Z1499,Z1499⟩,⟨Z2753,(R Z6999 u98 98),Z2753,Z2753⟩,⟨Z3563,(R Z7772 u99 99),Z3563,Z3563⟩⟩,⟨⟨Z680,(R Z4941 u86 86),Z680,Z680⟩,⟨(R (R Z1998 u40 40) u47 47),Z6292,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2961,(R Z7117 u28 28),Z2961,Z2961⟩,Z3773⟩,⟨⟨(R u84 Z953 84),(R Z5100 u78 78),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u108 Z2225 108),(R (R Z6719 u28 28) u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3152 127),Z7288,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4060 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4128 u78 78) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R Z5177 u78 78),Z1075,Z1075⟩,⟨Z2327,(R (R Z6754 u68 68) u98 98),Z2327,Z2327⟩,⟨(R u94 Z3212 94),(R Z7407 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4528,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),Z5463,(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2542 49),Z6915,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7604 u99 99),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z513 15),Z4802,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1644 94),(R Z6056 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2806,(R Z7039 u88 88),Z2806,Z2806⟩,Z3618⟩,⟨⟨(R u79 Z747 79),Z4988,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2102,(R Z6416 u99 99),Z2102,Z2102⟩,⟨(R Z3016 u90 90),(R Z7170 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4265 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R Z5341 u86 86),Z1141,Z1141⟩,⟨Z2355,(R (R Z6802 u68 68) u88 88),Z2355,Z2355⟩,⟨(R u63 Z3238 63),Z7488,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z349,Z4676,Z349,Z349⟩,⟨Z1389,Z5606,Z1389,Z1389⟩,⟨(R u49 Z2596 49),Z6945,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,(R (R Z7658 u28 28) u99 99),Z3465,Z3465⟩⟩,⟨⟨Z567,Z4852,Z567,Z567⟩,⟨(R Z1788 u36 36),Z6140,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2859,(R Z7070 u28 28),Z2859,Z2859⟩,Z3680⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5039,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2142,(R Z6556 u98 98),Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z7211 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4306 u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1190,(R Z5368 u86 86),Z1190,Z1190⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R Z6847 u68 68) u98 98),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨(R u127 Z3263 127),(R (R (R Z7522 u88 88) u98 98) u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4740,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1467,Z5744,Z1467,Z1467⟩,⟨(R u49 Z2706 49),(R (R Z6972 u28 28) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3530,(R (R Z7745 u98 98) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z619 15),(R Z4906 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u38 Z1931 38),Z6228,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2921 49),(R Z7095 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3739⟩,⟨⟨Z864,(R (R Z5082 u78 78) u86 86),Z864,Z864⟩,⟨Z2172,Z6672,Z2172,Z2172⟩,⟨(R u108 Z3113 108),(R Z7253 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4366,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,(R Z5411 u86 86),Z1254,Z1254⟩,⟨(R u49 Z2524 49),(R Z6891 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),(R Z7556 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4765 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),(R Z5980 u68 68),(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨Z2762,(R Z7007 u99 99),Z2762,Z2762⟩,⟨Z3572,(R Z7796 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R Z694 u30 30),(R Z4947 u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2007 104),Z6320,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u26 Z2978 26),(R Z7133 u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3795⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5119 u78 78),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u108 Z2272 108),(R (R Z6728 u68 68) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3163 127),Z7292,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4144 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z5186 u78 78),Z1082,Z1082⟩,⟨Z2338,(R Z6763 u68 68),Z2338,Z2338⟩,⟨Z3217,(R Z7411 u28 28),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z308 15),Z4544,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1363 u28 28),Z5491,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2546 49),(R Z6922 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z7628,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z525 15),Z4812,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1659,Z6080,Z1659,Z1659⟩,⟨(R u63 Z2815 63),Z7047,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3633⟩,⟨⟨(R u79 Z751 79),Z5000,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2112,Z6448,Z2112,Z2112⟩,⟨(R u63 Z3023 63),(R Z7190 u28 28),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3875⟩⟩,⟨⟨⟨Z88,(R Z4270 u86 86),Z88,Z88⟩,⟨Z1167,(R Z5347 u86 86),Z1167,Z1167⟩,⟨(R u48 Z2361 48),(R Z6814 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3249 127),(R Z7493 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z365,Z4704,Z365,Z365⟩,⟨(R u84 Z1425 84),Z5651,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2633 113),(R (R Z6950 u88 88) u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7676 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4857,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u38 Z1874 38),Z6164,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2874,Z7080,Z2874,Z2874⟩,Z3686⟩,⟨⟨(R u79 Z789 79),Z5048,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2146,(R Z6572 u99 99),Z2146,Z2146⟩,⟨Z3082,(R Z7215 u28 28),Z3082,Z3082⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4312 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1197,(R Z5394 u86 86),Z1197,Z1197⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6870 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4746,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1478 94),Z5844,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2731 113),(R Z6978 u28 28),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,(R (R Z7756 u98 98) u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z630 15),(R Z4914 u78 78),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1941 38),(R Z6248 u28 28),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2943 113),Z7105,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3760⟩,⟨⟨Z917,(R (R Z5087 u78 78) u86 86),Z917,Z917⟩,⟨Z2181,(R Z6704 u116 116),Z2181,Z2181⟩,⟨(R u63 Z3125 63),(R Z7261 u99 99),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4044⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4458,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1280,Z5432,Z1280,Z1280⟩,⟨(R u113 Z2528 113),(R Z6898 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R (R Z7564 u88 88) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z475 26),(R Z4786 u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6000 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2768,Z7014,Z2768,Z2768⟩,⟨Z3578,Z7813,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z726 15),Z4953,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6352 u88 88),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u26 Z2984 26),(R Z7143 u99 99),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3813⟩,⟨⟨Z1023,(R Z5125 u78 78),Z1023,Z1023⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z6734 u68 68) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3175,Z7330,Z3175,Z3175⟩,Z4095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31166 ok31166)
