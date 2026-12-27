import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s33035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 7453376416366379712562) (lf 57349)) (node (lf 88859811084653856798556166) (lf 6420241649148895789096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747652) (lf 7896161339924160348238) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6912794663) (lf 945863686705791044) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3424633) (lf 8560199086184591867974) (lf 5033271307)) (node (lf 33538124849165) (lf 11543150636) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418185) (lf 105012756414476) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 1044956066809110620) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 963880277192015907) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1015860) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803989) (lf 945846088077295652) (lf 14832803989) (lf 14832803989)) (node (lf 8389615707) (lf 7231925398996240449556) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719763613) (lf 113254932774928) (lf 121508719763613) (lf 121508719763613)) (node (lf 565315) (lf 117661971955796) (lf 565315) (lf 565315)) (node (lf 53332555767837) (lf 882810542271004722) (lf 53332555767837) (lf 53332555767837)) (node (lf 3457297) (lf 7748515306650433257508) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335431) (lf 3440975) (lf 882806687940509752) (lf 1335431)) (node (lf 2751782949) (lf 100066832859176) (lf 2751782949) (lf 2751782949)) (node (lf 1053955576127045770) (lf 981902374833176662) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751488355205487820872) (lf 936857580520210502) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 7896107278036934131756) (lf 131403384971407) (lf 131403384971407)) (node (lf 123159329751240) (lf 1004396185324437524) (lf 123159329751240) (lf 123159329751240)) (node (lf 7718199347) (lf 8560027917512914272268) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237127) (lf 1008892084880637968) (lf 1237127) (lf 1237127)) (node (lf 1405189058262892584) (lf 1080987063388209204) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 48934106603593) (lf 1004403883113906214) (lf 48934106603593) (lf 48934106603593)) (node (lf 1056891) (lf 7674692292762348781588) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 119855089664016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 15033401440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1008927827197329564) (lf 1044940128856637490) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490079) (lf 1044925280483475492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3391835) (lf 8560280143281303289912) (lf 1351813)) (node (lf 15637749925) (lf 7896107275837910876200) (lf 15637749925) (lf 15637749925)) (node (lf 61028331806791) (lf 1004384090159480844) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621465768) (lf 111063492919370) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1171471) (lf 1080956280485314600) (lf 1171471) (lf 1171471)) (node (lf 1369155862459154472) (lf 11677368366) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 118211795902611) (lf 945860935041040404) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 846753701665669132) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 900814488306286608) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 119859250413626) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694859) (lf 91265841168422) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056383) (lf 7231871364596804927524) (lf 2056383) (lf 2056383))) (node (node (lf 1318945) (lf 109961632350236) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 7896161336625625464904) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194929471084095537184) (lf 122607895248952) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326251) (lf 8117504232420335550502) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1368199) (lf 3195235) (lf 8560280145480326545468) (lf 1368199)) (node (lf 102816082649227) (lf 8265096200508301541416) (lf 102816082649227) (lf 102816082649227)) (node (lf 8191291231262545068174) (lf 846753702135431180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175161517) (lf 1044949475577888848) (lf 16175161517) (lf 16175161517))) (node (node (lf 3422724115) (lf 13423108168) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579237) (lf 9150512897748741242926) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369429) (lf 860285396368900132) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621024345) (lf 936825694213242892) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 51129237020685) (lf 622608) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 131954818023496) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956933029675162) (lf 1004413778987139114) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248952545) (lf 801730899531415588) (lf 17248952545) (lf 17248952545))) (node (node (lf 29140078370853) (lf 963856087936237596) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745223) (lf 981897974504865868) (lf 57730333745223) (lf 57730333745223)) (node (lf 106994141370981130044981282) (lf 103360469073980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326265) (lf 8560172049193664806954) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 936846584934170674) (lf 90119)) (node (lf 127005338443943) (lf 95668786282536) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979623499) (lf 8855401038958056620110) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257831) (lf 107758515585092) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3219847) (lf 1044943972181147718) (lf 11476770955)) (node (lf 12684992683) (lf 109962706092076) (lf 12684992683) (lf 12684992683)) (node (lf 62127843418129) (lf 990868890211549196) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584161873) (lf 7231790286609372577804) (lf 7584161873) (lf 7584161873))) (node (node (lf 10182981059645083369476) (lf 131952334995532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 1008916274136809524) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 122606553071652) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 8560090972305744085012) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 131948912148496) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 14228095060) (lf 1614019) (lf 1614019)) (node (lf 68725718556749) (lf 909832140035276850) (lf 68725718556749) (lf 68725718556749)) (node (lf 3277077) (lf 7674737337554715590692) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3162451) (lf 8560181064089500958776) (lf 1335443)) (node (lf 7046766631) (lf 11274911784) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140427) (lf 8855446081551400173658) (lf 51132727140427) (lf 51132727140427)) (node (lf 108807751488355205487591464) (lf 108864469663814) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000834017446539126980612) (lf 1597456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 927836086473424940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131956429430984) (lf 1004403881905946644) (lf 131956429430984) (lf 131956429430984)) (node (lf 1990835) (lf 7674611223571009454092) (lf 1990835) (lf 1990835))) (node (node (lf 14429642899) (lf 837761893560287248) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 116560447045686) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882121) (lf 882796792805621798) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007735) (lf 8560136008302017871892) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 92369446043676) (lf 1564833) (lf 1564833)) (node (lf 109964384813188) (lf 927851479636213832) (lf 109964384813188) (lf 109964384813188)) (node (lf 1826911) (lf 882810542673657912) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 8560090982201348735014) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3178845) (lf 882808886963765308) (lf 13221601413)) (node (lf 32438747504683) (lf 900812292772921384) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 860278797688422412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 990902975072010314) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 900814494413422636) (lf 5301723147) (lf 5301723147)) (node (lf 63225878470707) (lf 102266258800686) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 81370236518420) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 7453367388276404027404) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 1080958476085461008) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 12483264570) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584825608357357895706) (lf 1004423674323501094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 7748380198661611896868) (lf 1958111) (lf 1958111))) (node (node (lf 1319069) (lf 119857237147676) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 8043744296414825070664) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890896033) (lf 882808887433527356) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195187) (lf 8560280133385698639910) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 8560181070686570725444) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 9150548923247225389096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 1004410478438940684) (lf 1712209) (lf 1712209)) (node (lf 1917100) (lf 115455096979538) (lf 1917100) (lf 1917100))) (node (node (lf 5570453523) (lf 14228676692) (lf 5570453523) (lf 5570453523)) (node (lf 29140480991253) (lf 954863182198259764) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076869) (lf 860290893927120932) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872528070710259286072) (lf 6125057704176870785044) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127663781805736280076) (lf 14630469648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900734476825231388) (lf 14227767372) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 53332555817045) (lf 105014769680426) (lf 53332555817045) (lf 53332555817045)) (node (lf 3285391) (lf 7748461263454904713252) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414891845003001860) (lf 7896134290838605381660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333810761) (lf 113258019799116) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 1004423675799896124) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 7674674294856513683506) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 7231970454783723536440) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 11274715176) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 8043744303011894837332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 1004423676336767044) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3441021) (lf 8560226109981379395658) (lf 11476885643)) (node (lf 11611185293) (lf 117659287601196) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192721) (lf 1044957718492545036) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 6272631652368769122316) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408787) (lf 1008922875703066708) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 1080977167783411764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1044940127917113380) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 7453313349478921994260) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939724) (lf 1008919572671741968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 105180088500219139439820828) (lf 936846585403932722) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3391773) (lf 909817290588504100) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 936849883469054008) (lf 1409392645)) (node (lf 57728185999397) (lf 119858042454056) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688525) (lf 122606552866852) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789404841) (lf 990900776048754758) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95118293049483) (lf 13087506460) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583686701) (lf 8265069181109560524844) (lf 7583686701) (lf 7583686701)) (node (lf 50033618214931) (lf 882786897200971796) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 6936804511016068513804) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237141) (lf 927833887449874448) (lf 1237141) (lf 1237141)) (node (lf 67623924949035) (lf 136351656640566) (lf 67623924949035) (lf 67623924949035)) (node (lf 66526963769417) (lf 1004411579695415334) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105595) (lf 7748542319452104507412) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 8264916049926136627228) (lf 1564827) (lf 1564827)) (node (lf 47833655336967) (lf 1008916274136842312) (lf 47833655336967) (lf 47833655336967)) (node (lf 778319) (lf 891813887665029176) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 8117396146029278461990) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3375457) (lf 8560181066288524214332) (lf 1105927)) (node (lf 90068884532267570048622626) (lf 1008898681950797864) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912858300559) (lf 765688908842614796) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056427) (lf 1044957722653294666) (lf 2056427) (lf 2056427))) (node (node (lf 13892706443) (lf 1008913530458210348) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 113261375242286) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056162730178) (lf 1004423673115541524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 8560172032700990390284) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 1080959575597105168) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 7896134307331279798330) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139083) (lf 860288695306485802) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 6789167521225479897124) (lf 8658067577) (lf 8658067577))) (node (node (lf 319523) (lf 10469998620) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 8265123239698251857992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397716005126304) (lf 1004411581171810364) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391797) (lf 7231970447087142141994) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646727) (lf 3285391) (lf 8117477227315245695044) (lf 1646727)) (node (lf 4094009387) (lf 9150593959243499175976) (lf 4094009387) (lf 4094009387)) (node (lf 44535523155985) (lf 909804096918732812) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449731119) (lf 1044950569250971730) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 622644) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 1004410480049553444) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130793) (lf 7674584206371291693076) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572230805) (lf 1015824) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916332482716) (lf 16107044940) (lf 103916332482716) (lf 103916332482716)) (node (lf 51133398294605) (lf 1004423674591936554) (lf 51133398294605) (lf 51133398294605)) (node (lf 3350935) (lf 7305757420083579682852) (lf 3350935) (lf 3350935))) (node (node (lf 774711505958748292) (lf 8043735265026314502172) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512069) (lf 116556554731596) (lf 13490512069) (lf 13490512069)) (node (lf 1990819) (lf 891820484734795844) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 7674692309255023198258) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 7305793459875714990136) (lf 1335429)) (node (lf 8486285992611741450374) (lf 954855485616848936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509461643) (lf 9150593983432754987092) (lf 129206509461643) (lf 129206509461643)) (node (lf 66527500738601) (lf 909835989198389318) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 3359103) (lf 8117513262709334491216) (lf 1155085)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 860278798225293332) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314385) (lf 7453223273088327909388) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 954848892909928580) (lf 1008926176385433690) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 1008923970718318644) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951382) (lf 1004396186532397094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227422780) (lf 8560117993903508357140) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270359) (lf 1008923970718318608) (lf 270359) (lf 270359)) (node (lf 97926681115943860034904130) (lf 136354072559706) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 121510733455517) (lf 105015306551346) (lf 121510733455517) (lf 121510733455517)) (node (lf 3359007) (lf 8117504231320823922724) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 8117513249515194957880) (lf 4630683653)) (node (lf 12416524455) (lf 11275305000) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 105015977697340) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803241) (lf 1044957722384859206) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 94567463469188) (lf 11275624488) (lf 94567463469188) (lf 94567463469188)) (node (lf 3020234769) (lf 981879285088993324) (lf 3020234769) (lf 3020234769)) (node (lf 102158438020455122562727954) (lf 909808494965243924) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2031858) (lf 828739303156154380) (lf 2031858) (lf 2031858))) (node (node (lf 1515669) (lf 1080956277062172688) (lf 1515669) (lf 1515669)) (node (lf 103916399648939) (lf 109963645616186) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900403601495457864) (lf 945860936248999974) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2105535) (lf 6272640672762163413028) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 10469408796) (lf 1826967) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 7822347338732888768584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1827023) (lf 936853738202202168) (lf 1827023) (lf 1827023)) (node (lf 3195179) (lf 7674728331454972461094) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 8560226102284798001212) (lf 4765048839)) (node (lf 96218878664843) (lf 8265069178910537269288) (lf 96218878664843) (lf 96218878664843)) (node (lf 113813078204559) (lf 860288693293219852) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 122609505861712) (lf 16040943787) (lf 16040943787))) (node (node (lf 927837190347636870) (lf 1008901984982138926) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1089973376620322978) (lf 123156980039726) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 860278799299035172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 7674755338759085572108) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 8321925136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 116561655005256) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407855771) (lf 1004410480452206634) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034785) (lf 7674611236765148987428) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368227) (lf 7896107269240841109532) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 9150593976835685220424) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 936853738470637628) (lf 942181) (lf 942181)) (node (lf 3506487) (lf 846770194340085802) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1646761) (lf 3482023) (lf 8117504248913009967172) (lf 1646761)) (node (lf 33538124898317) (lf 95669054717996) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192783) (lf 1004417075508805644) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 122610311200856) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 1335420) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 14630469684) (lf 31339772796951) (lf 31339772796951)) (node (lf 117112149942421) (lf 909817291058266148) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018041) (lf 6936723450620822208532) (lf 17249018041) (lf 17249018041))) (node (node (lf 88521223348365) (lf 963880277192015888) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 119860592590926) (lf 516143) (lf 516143)) (node (lf 51133398229021) (lf 860288695843356722) (lf 51133398229021) (lf 51133398229021)) (node (lf 3244301) (lf 8560136017098110894116) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 8265105201110486532124) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 1080983764853276748) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 1004413780731969604) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 7453367409167124955186) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 7674737345251296985138) (lf 90117)) (node (lf 88859811120682653817520134) (lf 94569274638376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8265096221399022469198) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 945863680263340100) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3449251) (lf 936857580050448454) (lf 5033517067)) (node (lf 95119232770189) (lf 954857684640104492) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388905489) (lf 76972190007308) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040714415) (lf 1044957723861254236) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931262867980292) (lf 1008916278633300040) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 109956263641140) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295802005) (lf 1004418176631062564) (lf 14295802005) (lf 14295802005)) (node (lf 8389615675) (lf 7674647256766074994708) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386137229) (lf 117653516156944) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 123159530176596) (lf 581699) (lf 581699)) (node (lf 68725987057741) (lf 882803389875388466) (lf 68725987057741) (lf 68725987057741)) (node (lf 3490065) (lf 882795692824231972) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3457359) (lf 8560172056890246201400) (lf 1204363)) (node (lf 31338833174565) (lf 102265856147496) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 8855446079352376918102) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807751488355205487820840) (lf 1004417079401119814) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 8265042159511796252716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773448) (lf 860285395295158292) (lf 131955422773448) (lf 131955422773448)) (node (lf 2023667) (lf 8560036924712169029644) (lf 2023667) (lf 2023667))) (node (node (lf 1499287) (lf 1080949679992307728) (lf 1499287) (lf 1499287)) (node (lf 12416639145) (lf 102266795671606) (lf 12416639145) (lf 12416639145)) (node (lf 66526426882133) (lf 860290894061338662) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056887) (lf 7748479269057321205780) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 1080987063388209168) (lf 1319067) (lf 1319067)) (node (lf 117111478853765) (lf 136355548954736) (lf 117111478853765) (lf 117111478853765)) (node (lf 123160135155868) (lf 1044957721042681906) (lf 123160135155868) (lf 123160135155868)) (node (lf 3178789) (lf 8560280132286187012132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3473755) (lf 7305793462074738245692) (lf 1613957)) (node (lf 15637881001) (lf 8265042157312772997160) (lf 15637881001) (lf 15637881001)) (node (lf 61028197556295) (lf 860277698176778252) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080992019110232232) (lf 111057050468426) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1140973575) (lf 92369916493864) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 954858784151732270) (lf 1466419) (lf 1466419)) (node (lf 133605361361107) (lf 945837291984273428) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147507) (lf 8117414146134136815628) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107144219) (lf 94563100622864) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 123157785346106) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 122606687289382) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023663) (lf 7305658340891777351716) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 10469605404) (lf 2214830097) (lf 2214830097)) (node (lf 113812943986823) (lf 8043735289215570313288) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194929471084095471648) (lf 1004423675531460664) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211569) (lf 8560226090190170095654) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3309923) (lf 7453376426261984362564) (lf 1630343)) (node (lf 6862972516324592599178) (lf 9150539916047970631720) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297806) (lf 1004406080392364044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1966314) (lf 1044949469739343952) (lf 1966314) (lf 1966314))) (node (node (lf 5570207763) (lf 13423370312) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579221) (lf 8265123225404600696878) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995625029) (lf 1004400584444756004) (lf 51132995625029) (lf 51132995625029)) (node (lf 66527500640313) (lf 8117504218126684389388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569877) (lf 13825064976) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 136352864600136) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029609626) (lf 945860936517435434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 8560090981101837107236) (lf 3162371) (lf 3162371))) (node (node (lf 88253503491431971867082756) (lf 981870486714155036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852101) (lf 1008919572671742028) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 122608163684412) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 8560199070791429079082) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3424585) (lf 8117504239017405317170) (lf 155655)) (node (lf 100616656707719) (lf 7895990182247599030312) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979639883) (lf 963883578277150798) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 122608700555332) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3375485) (lf 7748569370736682729546) (lf 13624254603)) (node (lf 11611234445) (lf 11543347244) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192777) (lf 1004423672578670604) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323209296) (lf 7748299120674179547148) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 83418980840616371454885892) (lf 1008919577168183374) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7010591510958326464662) (lf 117653516156980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 990896932388569124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 6936804515414115024916) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 954876376337989648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 119861129461846) (lf 1630403) (lf 1630403)) (node (lf 51132995575837) (lf 909824987639660594) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293461) (lf 891802892078989348) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3195219) (lf 7674755362948341383224) (lf 1597587)) (node (lf 57728185999399) (lf 113260972589096) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388921869) (lf 9150593986731289870426) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205353373736) (lf 108858027212870) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017453136398098442) (lf 10939367440) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8781505959233624260750) (lf 1008900880974053420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 860290892853379092) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 765688908372852748) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 11274616848) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 117659958689846) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332287332425) (lf 1004410480183771174) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007711) (lf 7453367392674450538516) (lf 1007711) (lf 1007711))) (node (node (lf 1826977) (lf 7379454319987958022172) (lf 1826977) (lf 1826977)) (node (lf 116561454579844) (lf 954873077803089992) (lf 116561454579844) (lf 116561454579844)) (node (lf 794719) (lf 882806688410271800) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 6936804525309719674918) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3244381) (lf 8560172059089269456956) (lf 11074183301)) (node (lf 32438747488267) (lf 927833887450169384) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644899552838074382) (lf 747674510333100044) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255266891) (lf 1004423676739420234) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723143) (lf 900827139401121836) (lf 5301723143) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 837765193303277614) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 122605479329812) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 7674728317161321299980) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 11677319184) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 900822185156345914) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439179) (lf 1044940128051331110) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 747687704002871332) (lf 1958079) (lf 1958079))) (node (node (lf 15100813469) (lf 123155772080156) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 8265105225299742343240) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1153045214564942032) (lf 1004410481660166204) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227955) (lf 7231925411090868355114) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 7674755369545411149892) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 963862687556223016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523156041) (lf 891789698409218060) (lf 44535523156041) (lf 44535523156041)) (node (lf 1966252) (lf 122609640079442) (lf 1966252) (lf 1966252))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 12482723892) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076821) (lf 1004406082002976804) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872496543862660726840) (lf 6789140490831622602772) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85837127663780156267462668) (lf 15033171984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399599773) (lf 14362001484) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555817037) (lf 93464864423978) (lf 53332555817037) (lf 53332555817037)) (node (lf 3293443) (lf 828752497295687716) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044026257412) (lf 8043708243428550230044) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101532535098593321030) (lf 963886874261880908) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1925315) (lf 1044940129527726140) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 828760193877082162) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 7674692312553558081592) (lf 1106053)) (node (lf 127005338427527) (lf 900812289283096616) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233316286277107722) (lf 8265105231896812109908) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15503777959) (lf 1044942878508122180) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3473789) (lf 8560235117180634153034) (lf 13624369291)) (node (lf 12684992653) (lf 119858310889516) (lf 12684992653) (lf 12684992653)) (node (lf 101553901283135817486237712) (lf 860277698713649172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248952553) (lf 6789140486433576091660) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312389) (lf 1008923975214694486) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 963886874261880884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1044925280483532836) (lf 135804116066455) (lf 135804116066455)) (node (lf 1130536563082215610) (lf 7674674278363839266836) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 8117414155484147122316) (lf 1080977167783411728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 14362312790) (lf 46734412161093) (lf 46734412161093)) (node (lf 105181121517887267174711324) (lf 1004417078058942514) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3473693) (lf 8117477209723059650596) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 8117504242315940200504) (lf 2483134469)) (node (lf 7046897705) (lf 123156577386536) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 122606687084582) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915977) (lf 1004423676470984774) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293049477) (lf 1008895937198424092) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154452497) (lf 8265105209906579554348) (lf 3154452497) (lf 3154452497)) (node (lf 102158438020456222141603906) (lf 1004410478975811604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 7231952416195958210572) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515671) (lf 963862685005709328) (lf 1515671) (lf 1515671)) (node (lf 94905178124558541550665770) (lf 12214829110) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584173128) (lf 909832139229970470) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2105591) (lf 8560199058696801173524) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 6862972507520915324956) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 1080973869248512072) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843423) (lf 1004411580903374904) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 8560118003799113007142) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 909830484728037436) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 1080956277062467624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967751) (lf 1004396184787566604) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925323) (lf 945870277333106768) (lf 1925323) (lf 1925323))) (node (node (lf 11745222791) (lf 11678277678) (lf 11745222791) (lf 11745222791)) (node (lf 133602945163411) (lf 116559910174766) (lf 133602945163411) (lf 133602945163411)) (node (lf 8043744303020015894674) (lf 1044940126843371540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 7453376395475658784780) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 426000) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 8265069188806141919290) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 860290894329774122) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 6936741473815424745508) (lf 8658067569) (lf 8658067569))) (node (node (lf 352291) (lf 900805692481929244) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 8855419050058031251528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564843680) (lf 909832140706365500) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359031) (lf 7305757423382114566186) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490266247) (lf 3408241) (lf 8560199085085080240196) (lf 13490266247)) (node (lf 3020251149) (lf 783720896652492844) (lf 3020251149) (lf 3020251149)) (node (lf 53331750412361) (lf 1004413776973873164) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194347) (lf 1044957723190165586) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (node (lf 11363464596172608782356) (lf 13825065012) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14832804051) (lf 891817740586237988) (lf 14832804051) (lf 14832804051)) (node (lf 16712130745) (lf 7748371182666264117268) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914386186381) (lf 109956263641104) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684984476) (lf 16643981388) (lf 12684984476) (lf 12684984476)) (node (lf 68725718605909) (lf 1044940128319766570) (lf 68725718605909) (lf 68725718605909)) (node (lf 3457287) (lf 7674692301558441803812) (lf 3457287) (lf 3457287))) (node (node (lf 92370051022980) (lf 8265096193911231774748) (lf 92370051022980) (lf 92370051022980)) (node (lf 128107132035271) (lf 981902372551442508) (lf 128107132035271) (lf 128107132035271)) (node (lf 1089999768120737954) (lf 1004411581708681284) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3178821) (lf 846774592386596914) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 7453367412465659838520) (lf 1597573)) (node (lf 8486322021408760414342) (lf 963862685005807656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314768011) (lf 1008922873085821012) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528037642313) (lf 909835982755938374) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42332338626565) (lf 3383707) (lf 990906273405534288) (lf 42332338626565)) (node (lf 61026049810471) (lf 11543740460) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353743) (lf 747678908379611156) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731804368) (lf 7674584201973245181964) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1237015) (lf 756690501989793808) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 1080981565829988404) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553853078) (lf 860285396503117862) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227422780) (lf 7231970434992514236436) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 778273) (lf 1080981565829988368) (lf 778273) (lf 778273)) (node (lf 97926090784102505085681668) (lf 14630748250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890928797) (lf 122607492595762) (lf 123709890928797) (lf 123709890928797)) (node (lf 3408159) (lf 8560226089090658467876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 8560235107285029503032) (lf 4630814725)) (node (lf 128105521160359) (lf 900812289551695912) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249052440094493458444) (lf 122608834625599) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789159081) (lf 936859779543466058) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 94568470126730) (lf 92369916100648) (lf 94568470126730) (lf 94568470126730)) (node (lf 7583670313) (lf 8855446056262632734764) (lf 7583670313) (lf 7583670313)) (node (lf 102158438020456222074355730) (lf 1004413777510744084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16644980948) (lf 8560117989505461846028) (lf 16644980948) (lf 16644980948))) (node (node (lf 1515681) (lf 1116985074618007568) (lf 1515681) (lf 1515681)) (node (lf 103916399648923) (lf 12482871354) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900407449987498056) (lf 945847187588923430) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056439) (lf 6567788577942053109796) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 981870486713958428) (lf 1564815) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 7896134315027861192776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 1004417078461595704) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 8560172046994641551398) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9666409167489918418951) (lf 3514795) (lf 945859281747066940) (lf 9666409167489918418951)) (node (lf 129204361732267) (lf 8855364989270316662824) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405532717199) (lf 828739303625916428) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250187) (lf 990906280049344592) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957261) (lf 1335348) (lf 5435957261) (lf 5435957261)) (node (lf 1089971177395601554) (lf 131953073193006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 909804096448970764) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 12214255632) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 117661166649416) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003407790235) (lf 891806191083634730) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969249) (lf 765702102512386084) (lf 8657969249) (lf 8657969249))) (node (node (lf 1400995) (lf 8043681221830785957916) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 1008916276016054344) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 945860937725395004) (lf 876647) (lf 876647)) (node (lf 3522871) (lf 8117414162626811232298) (lf 3522871) (lf 3522871)))) (node (node (node (lf 109962438164612) (lf 3252619) (lf 8560226106682844512324) (lf 109962438164612)) (node (lf 4094009381) (lf 7379481350381815316524) (lf 4094009381) (lf 4094009381)) (node (lf 53331750412305) (lf 945860934504169484) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 127550328922200) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 1597564) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 15033172020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916693) (lf 1004413778584485924) (lf 14295916693) (lf 14295916693)) (node (lf 16712016057) (lf 8560036929110215540756) (lf 16712016057) (lf 16712016057))) (node (node (lf 121506840682645) (lf 981894675969933328) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 123159127523406) (lf 1564859) (lf 1564859)) (node (lf 68725718605853) (lf 1004403883919212594) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453))) (node (node (lf 30239724199943) (lf 8265123215508996046876) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027399365) (lf 119855089664076) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 936856487451033668) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 7674728338052042227762) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 891810588660383794) (lf 155653)) (node (lf 100617059377319) (lf 8855211866882985787432) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 8043744299713359953998) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 1004418178778546244) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3506553) (lf 8117504250012521594950) (lf 9597722763)) (node (lf 11611234469) (lf 100067101294636) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192781) (lf 122604942458892) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 6789068428839538032652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046450943836164) (lf 116553870311459) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 954873077803057204) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 105014367027236) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255332443) (lf 7748434233061047418900) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506572181645) (lf 119852807847952) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 131955623329876) (lf 614467) (lf 614467)) (node (lf 53332555702301) (lf 1004410480989077554) (lf 53332555702301) (lf 53332555702301)) (node (lf 3522833) (lf 8117450188125295378468) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3490127) (lf 891813887195267128) (lf 1335435)) (node (lf 57727112241189) (lf 7379535391378320605224) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 9150593984532266614870) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807456308923179341512744) (lf 945864779774967878) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 8855337969871575646252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131956429430990) (lf 1004400583371014164) (lf 131956429430990) (lf 131956429430990)) (node (lf 2056435) (lf 6936741460621285212172) (lf 2056435) (lf 2056435))) (node (node (lf 1761431) (lf 774711497837576208) (lf 1761431) (lf 1761431)) (node (lf 136901614297257) (lf 109963377180726) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332287348809) (lf 1004406082137194534) (lf 53332287348809) (lf 53332287348809)) (node (lf 1056879) (lf 846758099712180244) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 6420223628153316507676) (lf 1319063) (lf 1319063)) (node (lf 116561655931074) (lf 16107143280) (lf 116561655931074) (lf 116561655931074)) (node (lf 121510666338460) (lf 860290895269298232) (lf 121510666338460) (lf 121510666338460)) (node (lf 3195173) (lf 8560054953404329705510) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 7674728343549600366652) (lf 10000375941)) (node (lf 1044936279962468516) (lf 8855337967672552390696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100948774286038799349235726) (lf 738667311078342668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1117020816129196200) (lf 122609103208522) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3154255887) (lf 11544059948) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 6863008546213539004462) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410819158163) (lf 1004418175557320724) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 8560136003903971360780) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 927836086473162768) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 131953878499386) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961290) (lf 990896932522786854) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023647) (lf 7453232293481722200100) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 116558702215196) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 8265096218100487585864) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471083827036192) (lf 1044940129259290680) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3244337) (lf 8560235097389424853030) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 7674737355146901635140) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 8043744278822639026216) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125265038) (lf 882810539720867852) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16108044460) (lf 1044957723055947856) (lf 16108044460) (lf 16108044460))) (node (node (lf 5570224147) (lf 1597516) (lf 5570224147) (lf 5570224147)) (node (lf 33538661834789) (lf 981880384600621102) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995624981) (lf 860288694903832612) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417176) (lf 8560226075896518934540) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 51131384569869) (lf 14227767312) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 13422788680) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956382669815962) (lf 945849386612178986) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 6936804524210208047140) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044227608610) (lf 1008892084881031196) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 1080977167783411788) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 990896933999181884) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 936842186887659562) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286727) (lf 3457353) (lf 8560226096787239862322) (lf 286727)) (node (lf 127005875314855) (lf 8855220874082240544808) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081278475) (lf 8265123242996786741326) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 990899682979577924) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3391869) (lf 936859779073704010) (lf 11476787339)) (node (lf 103915460010125) (lf 113261241024556) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750363153) (lf 1044940126306500620) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194345) (lf 8559955859918876213260) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981059645553156100) (lf 1008919579315667022) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653869361651925158) (lf 963883575726948404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 990882084351082532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 7231952420594004721684) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 963883575726948368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 123159664394326) (lf 1663171) (lf 1663171)) (node (lf 68725718556701) (lf 1004413779524010034) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326229) (lf 8560181053094384680996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 909828285704781880) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 116559507521576) (lf 3825541157) (lf 3825541157)) (node (lf 51132458688581) (lf 1008926171620704346) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803303) (lf 122608834773062) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017453136196747268) (lf 123156241842192) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3154485289) (lf 1080958476085723180) (lf 3154485289) (lf 3154485289)) (node (lf 50033618231379) (lf 1004406080929234964) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 7231925394598193938444) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 900812289282998288) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 891817740720455718) (lf 66526963769429) (lf 66526963769429)) (node (lf 909407) (lf 7674728321559367811092) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 94568469331996) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 963880277192048712) (lf 1630279) (lf 1630279)) (node (lf 778331) (lf 1004410481391730744) (lf 778331) (lf 778331)) (node (lf 3326245) (lf 7305739406784581795878) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3277149) (lf 7674737350748855124028) (lf 13221666949)) (node (lf 58827831894059) (lf 954855485617045544) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858300615) (lf 1004393985764278284) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 1044946177043005514) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 94568939356204) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 109962840309806) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 990896931314827284) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 882782498684698636) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 95662612267024) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 981886979388571706) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139091) (lf 1044957720237375526) (lf 138003542139091) (lf 138003542139091)) (node (lf 1827007) (lf 8117315080136474017828) (lf 1827007) (lf 1827007))) (node (node (lf 1843361) (lf 131951865233436) (lf 1843361) (lf 1843361)) (node (lf 7896134315035445444742) (lf 9150548940839411433544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714698912) (lf 891817742196850748) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277107) (lf 6936804527508742930474) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 7748542345840383574084) (lf 13356032135)) (node (lf 1417261) (lf 8855419032465845207080) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 1004411577950584844) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 990907373118521426) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 14631329882) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 954865381221548084) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 882810541331480612) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445145505848) (lf 6936714443421567451156) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736230924) (lf 16107044880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685099180) (lf 14630469708) (lf 12685099180) (lf 12685099180)) (node (lf 68725987057755) (lf 122606955724842) (lf 68725987057755) (lf 68725987057755)) (node (lf 3318163) (lf 8560118002699601379364) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552453) (lf 8265069172313467502620) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614661) (lf 981901273039798348) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 1044957721713770556) (lf 1925283) (lf 1925283)) (node (lf 3277117) (lf 8117396152626348228658) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 846777890921480248) (lf 1138821)) (node (lf 6715398561535624495238) (lf 92364077432872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 9150548947436481200212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 1044942872669577284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3506557) (lf 1044946171204403274) (lf 13624500363)) (node (lf 846771849111306380) (lf 123156845821996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553901350691461164236816) (lf 738671709124853780) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175145169) (lf 6936714439023520940044) (lf 16175145169) (lf 16175145169))) (node (node (lf 14295474325) (lf 1008923977362178134) (lf 14295474325) (lf 14295474325)) (node (lf 1515577) (lf 981901273039798324) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 1044957720103157796) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1711438235534573660) (lf 7748461254658811691028) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 8117414157133615890572) (lf 1008922871206674448) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55530505183301) (lf 123159932829786) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890978005) (lf 945860937054306354) (lf 123709890978005) (lf 123709890978005)) (node (lf 3490077) (lf 8560199067492894195748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 8560226100085774745656) (lf 4630618117)) (node (lf 101716168335525) (lf 131952670539816) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 122607492390962) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 1044943978019749958) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774704907278172292) (lf 774711505823563816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686697) (lf 9150548925446248644652) (lf 7583686697) (lf 7583686697)) (node (lf 102157552558725185994768402) (lf 891794096455729172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712098005) (lf 7453313345080875483148) (lf 16712098005) (lf 16712098005))) (node (node (lf 1319061) (lf 981877083783626768) (lf 1319061) (lf 1319061)) (node (lf 94905178124558541550665754) (lf 900819986133090358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691792317210438565960) (lf 1004413778718703654) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105583) (lf 8117504222524730900500) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 95667980976156) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 1117002666804346952) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1827035) (lf 909832140437930040) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 8560136018197622521894) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 936852082492309564) (lf 4764852231)) (node (lf 90068884532266470469812234) (lf 92367298854952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858267791) (lf 860285394758287372) (lf 114912858267791) (lf 114912858267791)) (node (lf 1925291) (lf 1004418179583852624) (lf 1925291) (lf 1925291))) (node (node (lf 13892706439) (lf 13087653934) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 117659421818926) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929188018558074372242) (lf 1044916484390510612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 891789697939456012) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 117653515960336) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 13422395464) (lf 1548349) (lf 1548349)) (node (lf 138003542139035) (lf 882810541734133802) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067553) (lf 7231889378995314442276) (lf 8658067553) (lf 8658067553))) (node (node (lf 417827) (lf 7600959364060951412764) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 981894678251782216) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 909830485197799484) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 7453331375972059414570) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384581) (lf 3441009) (lf 7748569367438147846212) (lf 1384581)) (node (lf 33538124898341) (lf 6715398563727063498796) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434569) (lf 936853735249412108) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 120959097602136) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 16644333688) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 14227767348) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 891802892548751396) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775456441) (lf 738671708655091732) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572230797) (lf 927851479636181008) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 1015884) (lf 516155) (lf 516155)) (node (lf 51133398294557) (lf 1044928579018416170) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178765) (lf 846766895805202468) (lf 3178765) (lf 3178765))) (node (node (lf 94569074278532) (lf 954848891231698972) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 1008923970718318668) (lf 14027399367) (lf 14027399367)) (node (lf 7047258181) (lf 909834889686761540) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 8560136024794692288562) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 7674728341350577111096) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1008898681950601256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 8265123247394833252438) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129453998121) (lf 1004413780866187334) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 24740957921293) (lf 3408255) (lf 1044949469739286608) (lf 24740957921293)) (node (lf 96218744414351) (lf 900814488574951468) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 1004393986301149204) (lf 132506252353737) (lf 132506252353737)) (node (lf 1990771) (lf 738667310608580620) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 85765396856848) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119913) (lf 1008926169741606964) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 1004400584578973734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065559612) (lf 7305757411287486660628) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 221207) (lf 1008926169741606928) (lf 221207) (lf 221207)) (node (lf 97926681079912863791333380) (lf 131956428636256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123160135155924) (lf 990896933328093234) (lf 123160135155924) (lf 123160135155924)) (node (lf 3440927) (lf 945846087607533604) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155205) (lf 3342681) (lf 990893079266000952) (lf 1155205)) (node (lf 15637749927) (lf 7600959370658021179432) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 860268902083624972) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 1004417079669555274) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 774704907278172292) (lf 927833893154439208) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583670289) (lf 9150593961442522431532) (lf 7583670289) (lf 7583670289)) (node (lf 120410953392339) (lf 936830092729516052) (lf 120410953392339) (lf 120410953392339)) (node (lf 1982676) (lf 7231970430594467725324) (lf 1982676) (lf 1982676))) (node (node (lf 101165808402580) (lf 783720896249823248) (lf 101165808402580) (lf 101165808402580)) (node (lf 138001394393267) (lf 116560715481146) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 1004418176765280294) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 6789149506826970382372) (lf 2056431) (lf 2056431))) (node (node (lf 1826959) (lf 100066027552796) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768159698950) (lf 8043708267617806041160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332555800657) (lf 1004418177973239864) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260715) (lf 8560181054193896308774) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1171591) (lf 3539297) (lf 990895278289256508) (lf 1171591)) (node (lf 102815948431499) (lf 7896161319033439420456) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532684431) (lf 1004403881369075724) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 990906273606893648) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389081661512728588) (lf 1597492) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1089973376418857106) (lf 136351119769646) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133264076883) (lf 860280998322323492) (lf 51133264076883) (lf 51133264076883)) (node (lf 2039929) (lf 8117477196528920117260) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 12482723856) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 119860189937736) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675210) (lf 1004411579963850794) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018097) (lf 8560054952304818077732) (lf 17249018097) (lf 17249018097))) (node (node (lf 1466531) (lf 8265042150715703230492) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 954876376337989708) (lf 48933703852103) (lf 48933703852103)) (node (lf 942183) (lf 1004418178241675324) (lf 942183) (lf 942183)) (node (lf 3211577) (lf 8560136020396645777450) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1138699) (lf 3375481) (lf 8560235113882099269700) (lf 1138699)) (node (lf 3020201997) (lf 783720898263105580) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434513) (lf 945832893937762316) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 127558314950744) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 109962102145096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 16107044916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832804037) (lf 936838888822538276) (lf 14832804037) (lf 14832804037)) (node (lf 1153058410315186360) (lf 6936741465019331723284) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103914654638221) (lf 1008916274136809488) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 131955220676686) (lf 1564855) (lf 1564855)) (node (lf 53332555767885) (lf 860290894866645042) (lf 53332555767885) (lf 53332555767885)) (node (lf 3326221) (lf 7453367401470543560740) (lf 3326221) (lf 3326221))) (node (node (lf 56628540203047) (lf 981870488995971100) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 1080987063388209228) (lf 15638012101) (lf 15638012101)) (node (lf 7047274567) (lf 936856481008582724) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 882803389405626418) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 8560199075189475590194) (lf 286725)) (node (lf 96218610196615) (lf 783718697629237288) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829174317131) (lf 8265105228598277226574) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257863) (lf 107764958036036) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3187075) (lf 8560226107782356140102) (lf 10403029131)) (node (lf 103915460059277) (lf 102266124582956) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395921) (lf 990896930777956364) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 6936642381429482881036) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645553156114) (lf 123156241842252) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135802102669479) (lf 963880277192015924) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 90166329540644) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 801722103438393364) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 123151745384464) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 136353669906516) (lf 680003) (lf 680003)) (node (lf 68725987057693) (lf 1004411580500721714) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178773) (lf 8560172045895129923620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3211601) (lf 8117459206319666413624) (lf 1597579)) (node (lf 3825541159) (lf 109962437656616) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921925) (lf 1008923972597448790) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751456828358694338600) (lf 1004418178912763974) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000833945388945089052676) (lf 1335312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176664260750) (lf 9150485875051465343020) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069898670280) (lf 828743701672427540) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1990867) (lf 7231889365801174908940) (lf 1990867) (lf 1990867))) (node (node (lf 12282159251) (lf 783718697226534928) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 12214435894) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 882810541465698342) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056863) (lf 8117414150532183326740) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 756690502795198492) (lf 1319055) (lf 1319055)) (node (lf 954873085387358340) (lf 16644014200) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123160135106716) (lf 1004406083345154104) (lf 123160135106716) (lf 123160135106716)) (node (lf 3227941) (lf 7674647266661679644710) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 7748515319844572790844) (lf 11074117765)) (node (lf 1400875) (lf 9150485872852442087464) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1004392886252634124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621220008) (lf 990902981514461258) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 5301739535) (lf 13087637548) (lf 5301739535) (lf 5301739535)) (node (lf 63225878454323) (lf 100067235512366) (lf 63225878454323) (lf 63225878454323)) (node (lf 133604958691475) (lf 105013293285396) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147447) (lf 7305793435686459179020) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 1008900880973791248) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 136351925076026) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357961242) (lf 990883183862710310) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 7674593222366639472676) (lf 2023615) (lf 2023615))) (node (node (lf 6509830161) (lf 117658213859356) (lf 6509830161) (lf 6509830161)) (node (lf 118210990497927) (lf 9150539933640156676168) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345474257) (lf 882810542942093372) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162419) (lf 1044926379995103270) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 891820484265033796) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 8265105207707556298792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092016033906830) (lf 882782499154460684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16108044460) (lf 115461539430482) (lf 16108044460) (lf 16108044460))) (node (node (lf 5570256915) (lf 13826023502) (lf 5570256915) (lf 5570256915)) (node (lf 33538661834773) (lf 12214255668) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 1004403882979688484) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 1044912086343942156) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663781805736280084) (lf 14362001424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 13825065036) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810525) (lf 1004418177033715754) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 7674674287159932289060) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 85770229088284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 1117005965339246668) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 990895278490615868) (lf 1892515) (lf 1892515)) (node (lf 3440955) (lf 6936804531906789441586) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 8560280139982768406578) (lf 155659)) (node (lf 100617059360903) (lf 819747494782468136) (lf 100617059360903) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 8855446074954330406990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781959) (lf 990899676537126980) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3416479) (lf 8117504252211544850506) (lf 13624270987)) (node (lf 12684992677) (lf 116559775957036) (lf 12684992677) (lf 12684992677)) (node (lf 62127843385361) (lf 1044912086343999500) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194321) (lf 6125057699778824273932) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537312403) (lf 963886874261880867) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 981897974504865844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1004423674189283364) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 7305739396888977145876) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 981897974504865808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 131955757547606) (lf 1728707) (lf 1728707)) (node (lf 68725718491165) (lf 936853737799548978) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375389) (lf 7674755351953225105444) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3277139) (lf 8560199078488010473528) (lf 1089541)) (node (lf 7046766629) (lf 117659019165736) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 122605479125012) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 990900782491205702) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017453136398098436) (lf 10940022812) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3154485265) (lf 8043708252224643252268) (lf 3154485265) (lf 3154485265)) (node (lf 63228026216531) (lf 882810540257738772) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 8560090967907697573900) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 92364077334544) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 131953610063926) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426865737) (lf 891803992060379174) (lf 66526426865737) (lf 66526426865737)) (node (lf 115457138689183988937637950) (lf 8560172037099036901396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 8043555121041219354652) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 981894675969966152) (lf 47834058006599) (lf 47834058006599)) (node (lf 778327) (lf 891817741928415288) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 828753596807315494) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 891816086218522684) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 981877083783921704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405666967755) (lf 860280996711710732) (lf 131405666967755) (lf 131405666967755)) (node (lf 1958123) (lf 1044946171204460618) (lf 1958123) (lf 1958123))) (node (node (lf 11745222795) (lf 1008900885470511148) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 11677564974) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361344659) (lf 990873288258060308) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 8117450174931155845132) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1008901980485435408) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 1008908577555447866) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 1004400584847409194) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445859000902036996286) (lf 8560036937906308562980) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 136349911810076) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 963880279742267464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214564941984) (lf 891816086688284732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309875) (lf 828755795830571050) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1384583) (lf 3342697) (lf 909834882774548548) (lf 1384583)) (node (lf 3020251173) (lf 8855446054063609479208) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434573) (lf 909832137485139980) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 1004423677276291154) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 13422362676) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 882795693293994020) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070709319761976) (lf 7231862348601457147924) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86322065875085) (lf 16643981328) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685099164) (lf 15033172044) (lf 12685099164) (lf 12685099164)) (node (lf 53332555816989) (lf 990896932791222314) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326211) (lf 7231970443788607258660) (lf 3326211) (lf 3326211))) (node (node (lf 94569275629730) (lf 7896161312436369653788) (lf 94569275629730) (lf 94569275629730)) (node (lf 128106595147973) (lf 1008922871206674508) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 891820491177246788) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 7231970451485188653106) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 8560136028093227171896) (lf 1204357)) (node (lf 8486322024707362447522) (lf 927833887449972776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 8265123246295321624660) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 1044957722250641476) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 8560280153176907939914) (lf 7453250302387237781643)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 1004392886789505044) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248952529) (lf 7231862344203410636812) (lf 17248952529) (lf 17248952529))) (node (node (lf 14295408773) (lf 1008926174237950042) (lf 14295408773) (lf 14295408773)) (node (lf 31339772813353) (lf 981902372551442484) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917328870719638) (lf 860280998456541222) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711438235534573628) (lf 828743701202665492) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 270363) (lf 981902372551442448) (lf 270363) (lf 270363)) (node (lf 42336097181701) (lf 131956025983066) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709890977949) (lf 1004418177570586674) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522845) (lf 936838888352776228) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 945857082723811384) (lf 2483200005)) (node (lf 11342766245) (lf 136350717116456) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140365) (lf 122608163479612) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803273) (lf 1044943972181205062) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 85771370446980) (lf 783718705078321192) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583686673) (lf 8265123224305089069100) (lf 7583686673) (lf 7583686673)) (node (lf 102158438002440724053245970) (lf 1004411578487455764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16644980948) (lf 7674674273965792755724) (lf 16644980948) (lf 16644980948))) (node (node (lf 12416458901) (lf 1008898681950502928) (lf 12416458901) (lf 12416458901)) (node (lf 94905178124558541550600218) (lf 8265105215404137693238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900407449987498068) (lf 1004417077253636134) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2105567) (lf 8560280123490093989908) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 837755296490618908) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 109959484899400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1827031) (lf 1004413779926663224) (lf 1827031) (lf 1827031)) (node (lf 3162411) (lf 7305793449980110340134) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 8117504244514963456060) (lf 4764917767)) (node (lf 102816082665643) (lf 7822347321140702724136) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717255) (lf 1004400582834143244) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 114355585351760) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 95668450983982) (lf 13892968591) (lf 13892968591)) (node (lf 837769598262853778) (lf 119858445107246) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206032956583854226) (lf 1044957719029415956) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 8560181039900245147660) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 123151745187856) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 113263120072776) (lf 33539064504365) (lf 33539064504365)) (node (lf 138003407855819) (lf 882798991828877354) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 7305676355290286866468) (lf 8658034801) (lf 8658034801))) (node (node (lf 1351843) (lf 7822320292945868685340) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 8855446071655795523656) (lf 44535120453701) (lf 44535120453701)) (node (lf 876645) (lf 1004413780195098684) (lf 876645) (lf 876645)) (node (lf 3424567) (lf 7674692304856976687146) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646725) (lf 3457393) (lf 936856480538820676) (lf 1646725)) (node (lf 24741897609229) (lf 6862972516317008347180) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523123217) (lf 936825694683004940) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194319) (lf 120952655151192) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 16644595832) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 14362001460) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916741) (lf 1004411579561197604) (lf 14295916741) (lf 14295916741)) (node (lf 17249018089) (lf 8560027921910960783380) (lf 17249018089) (lf 17249018089))) (node (node (lf 121508719730843) (lf 954873077803057168) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 117661569302606) (lf 516151) (lf 516151)) (node (lf 68725718605901) (lf 1044957720505810986) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195149) (lf 8117414159328276348964) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 8043744272225569259548) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1008926169741606988) (lf 15638012103) (lf 15638012103)) (node (lf 7047258149) (lf 909834883244310596) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 7305793456577180106802) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 7748515317645549535288) (lf 1204359)) (node (lf 1384489) (lf 92367298658344) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 8855419057754612645974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500509225) (lf 936857586962661446) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42333143965709) (lf 3441023) (lf 8560280156475442823248) (lf 42333143965709)) (node (lf 131403384971431) (lf 7600959372857044434988) (lf 131403384971431) (lf 131403384971431)) (node (lf 1080987069898670280) (lf 860280997248581652) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986896979) (lf 8117306059743079727116) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237139) (lf 10469212176) (lf 1237139) (lf 1237139)) (node (lf 11511308765289750364200) (lf 1080983764853276724) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332287348821) (lf 860288695038050342) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711438235534327868) (lf 7453331363877431509012) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 778267) (lf 1080983764853276688) (lf 778267) (lf 778267)) (node (lf 97926681115941660810297348) (lf 136354475212896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008927827197329564) (lf 1004423675128807474) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473695) (lf 8560235096289913225252) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1220741) (lf 3359067) (lf 1044936275599753272) (lf 1220741)) (node (lf 12416524453) (lf 7822320299542938452008) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139655) (lf 666609717040283660) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465800) (lf 1004418179181199434) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 94568470126724) (lf 981877088682983464) (lf 94568470126724) (lf 94568470126724)) (node (lf 7583637521) (lf 837765192095268910) (lf 7583637521) (lf 7583637521)) (node (lf 133605092925651) (lf 1004417076045676564) (lf 133605092925651) (lf 133605092925651)) (node (lf 2031828) (lf 7674692288364302270476) (lf 2031828) (lf 2031828))) (node (node (lf 1269787) (lf 11543085072) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 117660227125306) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278219) (lf 105014501244966) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 6936723459416915230756) (lf 2056415) (lf 2056415))) (node (node (lf 8191210140627507527822) (lf 102265050841116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 8265069196502723313736) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194929471084095537232) (lf 101161445818424) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3309867) (lf 8560199068592405823526) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3162467) (lf 1044938474623008828) (lf 1237127)) (node (lf 129205167038635) (lf 8043735271623384268840) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 860290892316508172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 1004423677142073424) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (node (lf 33538930286643) (lf 11677958190) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972369477) (lf 1004396186398179364) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440295513) (lf 8560199054298754662412) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 33537050976269) (lf 13422362640) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 123158724870216) (lf 68723570860061) (lf 68723570860061)) (node (lf 8191345281055680184474) (lf 909820589593149482) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018081) (lf 7674647265562168016932) (lf 17249018081) (lf 17249018081))) (node (node (lf 1351717) (lf 954848888547278876) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 963883575726948428) (lf 57729796874311) (lf 57729796874311)) (node (lf 942187) (lf 105015977639996) (lf 942187) (lf 942187)) (node (lf 3277113) (lf 7674728333653995716650) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2885787659) (lf 3408249) (lf 1044942872669519940) (lf 2885787659)) (node (lf 4094009357) (lf 8855220876281263800364) (lf 4094009357) (lf 4094009357)) (node (lf 53331750395977) (lf 1004418175020449804) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 1044956072647655516) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 954873083104755784) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 16643981364) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330671253) (lf 1004417077119418404) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 7231889370199221420052) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 1080973869248479248) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 136353267253326) (lf 1564847) (lf 1564847)) (node (lf 68725987057749) (lf 1004406082942500914) (lf 68725987057749) (lf 68725987057749)) (node (lf 3440913) (lf 7674728330355460833316) (lf 3440913) (lf 3440913))) (node (node (lf 88859811120685952419553314) (lf 1008892086760243228) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15638077641) (lf 123153624596556) (lf 15638077641) (lf 15638077641)) (node (lf 7047274535) (lf 1004417079266902084) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 8560172053591711318066) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p33035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc87642a586fe0a92155c37f055507be0eb81ee88cf16e4233426383b6098a133c1db04cd09960ed8264a37b0e3485243a987120ea22aec5b50ab90e9e1c483a687570e241d543a587120e92212c38d0849107e1c6841e883b0e3420e50c583ba4312230c5b908c1117e2dc845e88cb16e4232430d86fa0c32188c37d06210c4e1be831286a70dec1a9434d86f60d321a5c37b0695086e0ec821a842f076410b421d83b20872134c1db04d10b5e0ee82d685b7077416d44d9871e1362269c38f09a508560ec821487a30e2c1e8451d8b6e147228dc5b70a3514662db851886170df4185430f86fa0c3a861c0cf21850b660ee82d885bb077416e426b83b609aa1e9c38b07a50f3e1c583ce87970e2c1e543cd87160f32210c38d0841108e1c6842289af0e3c26b45158b6e145228bc5b70a2d173e2d985ce8acb16d42b245618b6a15822afc5b50abd158e2da8562a17b0e3485e45cd8b6617322e5c5b30b9517462d985d0a35b0e2c8d651a9864e46a2268c38f09a145de0ed917683e7075c0f950fd8b6e43f2896c1dd2259443e1be910ea1af012486b47af83b21eba40bc04d102d46ee33c869aa373019410c42a7842a086c30682a68f371e6c0d051b780720e7a8dad15b073d190632091b38bca1ae28cac12523291f5e44187d6a363095c1a551af8296062a8d6c06d0c260f4a8d5c0d3019e00b21cfc381073d46a61be86d102460c3a8a0c485228142d60a990b4a34f0ae415d896ca32f04948cb47978fe21e5a8d2c1450e0e12b42a345c58b5617128d1c52d0a46299a8d0c6090c89467e33a86730be5467642a8881910622028cdc381007204248ad839ea3330524058818aa32f16dc36b83c50a3546562db90c9230e1b5c28d5193839a04f28c8c38d0cbe17ca1a7c37b069d463e0e685ce8f831fbc3e0518d839206b40c7518b81e2135a8c4d185230f018410d44d18b6a16dc26851858c2218343a7518384ae0d32165c1d50595460615b8adc89ab0e3c07884d4a2ff0e3c26a517d82460c428bdc1d90c12085a1a8c37b06a145e60a58190a2ef197c04a8268a2eb1d4438c42a986fe0aa28b9c5f50c4d093e0e9807f049d45c6152916f8d0219f42f9516d8a1214e21cdc381073545ae0e9807f04a9174e24e87610ba545a621b8435085641c28b3c73b0e621bf28b2c1250a31458e1bd86a50d520d4a8b0c37b0d4a1aa41a6515f83a6020c12a515d83ae0a3402347fb8d7e1a9c282478b909e1fea0f9c04f03e507d6427878a808f011c0fa515b8ffa1e363f7878ca2b3178c2f28712a193184c86451578a5a17028aac5ab0eb612442e15153871616e42db83d2a2a3020c12947c7910e1f1a8a7c1d7009607ca8a6c2b51295452e07d84d885f70ddc17d51498716019c06b83d2a28f00b486682d3061d45161418047017d450e045841ea283124423c89808f23214c0f8c88f0f2102fe0eb81f0817702ec00a80be8433076410c513f81161082864c1d9219144f60a18548a1d316e406b90e8a277022c211446387160aa4231806d07a544e6329866690b3216c42c51378e0e051419a513586f61c3c339874ea26716cc2cd85cea26316d41bd87110e9d44be02683a8a25b1acc07d82da832b1a8c2f986cd0d75064e0c981a3032944ae2fb81e8a253180402c83baa24f0ffc03d5125807a02da891c7650fe544860c48293017d447e117826f216d447626d8108a23708bc7b54789839204f23b4c7f90ed21e240825119830602d20b9c1730169442e14c8fce8f6f442c3db5117845e42da88ac1852227011405b5111839206fa887c6db025e0c3a886c3e5207d203e407910b910e1fca881c087220544260718108a20f203c44387a2a20b009c00a83a883cf00d40e982770bf2079a881c085220304d409881bea1ff1a4c346874ea1fb1b6c0978518a1f7042c87cc7a921ef21c43c450f58f521da43c48108a1e70684420888f0f3543c640788870ee91bc637886f70e9d43be02483a8a1db19e415450eb811202d286ec5b30ba503b61c680ec8f5f182411d830500d2086a076c65f012a1082075c0ed01d606fa003c5ff000e189c86e87aea1d31a0c23150e786fe1a0c15450e586fe0a9a871c5b90d06119a85fc1dd217d43862dc84628f6b1ed4403c84f100d1ffe443880e8ecb1d943ff50df83ae07ca003c007000217fc10050dd910e219a40bc389102d21a644387b68fc304940df47718ee21f82417c769105d1d9e3b388688f9b1da43e648018ece200286dc81310f620b23d8c7b111121f223b6c76d0f7d436644487b0a1af0e241fc83a8902f140c1d542a386fe0a8a3b6c76d102d43563d888890f71434e44387ae8f7721ec3dd50d183ae07d2867c8570f0321e43c0412d825204b401650cd8256049c01650cb8242047c01650c980da086a863c7e31136222a862c0ef05b5430e39c873504b20a9a860d0c116620c5c51b50c186320c7451050bf81de1aa416d50bd8292053421150bb834e06bc0c850b987d2412a85bc1cf03cd42d639c873104ba0d42859c7390e62052c1a750af91e642b645482b711a942a685690a9215e42c65d8849112e542be245847517c542b68568bfd131212345d950ada15625fe5eb848712fd42ae23f848308d62642854c481090a11bc5df50a780ca01a40df50a580920eaa851c045023142861c084ed0735) (ReplayFast.packedGroup 6 0x26ba956c12f0a394aae36286e881f3051c0c540f581f203d40df461d8c3a0faa954c5830b0a15ac4fe52a7897a14524fac5830b0a15f44fa52a58396166c2e652a386f6052c0df43c381aa19dc1e152a182960d4294fc70b0e1e17ca94ec68301ae1192901c11d24054a6e0449296a53349341ce52978caa099a94ac46d090e11fc4ba52938d521aea107c0d3041e0aa2948c111022e00b2947c03d01694a3625e8518a517022c91e528985160d42943c29323a549ae341926aa50b19741345283822a063a940c7010e3549fe3808b98a4fb111c93dc82310ad49e61b59178a4ef0b1489b527581de0b5a939c12f0a3549c68b885c095c3031c0628ae0a3bf1d548ef526fa3560aa2936c38f071a157a935c0d7055149a635486b8a4071b2417d515180de01d48659151005920869018820a28f04743649146a4cf05440df52658e621cd42b19263835e4382930c79702d11fa63ca87e8912f0504381889702d1497e02280b4a383161c8e0525d84b2439292dc125227949660a18546a4af06bc2b15255840a0a941518743036a0c42929c4bd21f9494612b91b181ae46c2927c77d0ff94936313924b8ece1fd22e8c1cb0ba14926387825f06a1488e1bd9222a48f00fc8a6802ca48b183c1e8523384ba48ca921c04121a1490641a885487870f0c232523f811248f601e80b8a47747ec1cf52398ec2437291bc1c9031548d639e91e8a4670b3c016433782820cda918c147029200b2917c14f037d48b6092851a866f0d7c19b522b9082207a914c1150279489e369874ea44b10143388446a4471c2c1a792218d5a1d3a90fc1c9031d487602590d0a437189c90cc7670f49485e85e8466a42b00d405652138e1e0d42908c6a30d7547be1af91eea41f161c3aa85c2a41b095c398873506a206bc8f443378e060cda2e8c7610ba1482e32a82649d5309f475447e18b6e1f82406c80d10ad4826089810f0059481e1028311036a43b2902c82510c5480e41a850ca40301bc01651ff897a45928fec049074d47ee3d687fca3f31c1c2028548a19b433418851f7819a11228fac7110ac947ce2b28563097a169a8f8c6c9023a14328f7c7030b0e1d548b851ed82460c3a8f5c70b029e0b541a951e984ae43928f3c1570ac5225e38d87978f2e225a8f2c2430d35478e0308218a3c31d542c191dfa2e2170a8eec6090431476e0e590dca3b305342b151d78c260f428eac7010a91474e0e48115031947460ab87110ac5473e3a1851aa39b0cdc12390e4a397048c09e479182d21e442e151c98cde0ebc22451c78396173a8e2d14d00f51e163c28846a38719e487251b18d0643928d2c043232b018c03d51898c12461a3c9c7810f25460e41787f8a2fb10bc7bf51718e36455e4388852a2a3044409e514d80ba017c0df51478342218a89ec3bf0a35216e380885aa25719e4152485d8fd6217288fc7e30669446607d86b305b9428602090de914b004c00f811888c70dfc23148a386fa451a450c04522310a9e0ec82a6913f07648ca489d86fa45f244dc37f22e1223e0ec9188911b1d648ab488986f646c2443c5ad2349220e1bf918290f70afc8a648798c9a454242dc5ad2279213e0e7912a908b17dc88f41e3839e078a128c1d304a109560e9825484a7074c1294415870a10522e1c5ab0b850ed61c183b487770e0c1dd42fd86ee0bf2101c1d1040507fe0e881fe840307441004411870a104217fc37705fd0cce1ba833283d3073c0f441e5839e07920f5c1cf03d50b360ea82cc873b0e041ce47f1807242821ccc38107310e861c083a0896f0e1c25b43b787060eda1dcc38307710ef61c183bc89670e1c25944bb870e12ea25ac387096915262d68548888f16c422345458b5a15123f5c7f10fd51f6e3f887da8f0b1fc43c241a190b606823cac85b0f29206e42d881a904b216c41247ef90b621123c1c85b0f0500463f780108f5b1fbc3d6477d8fde1df23b5c84f0ed51dee427877a9063213c418405b90f2016a43bc87910ed208e43c8822901b21e44064835910620d2405c883101521c6447888c9083223c42047e5911e1f923e8c88f0fa1217e44d885e8edf226c3b7483f913620fa419c89b1065207644d881c8fc7226c3f147d391361f4a426c871109920ee438883a8fdb21c43f647df90e21f7a425c87b1095204e43d88128f8b21ec3e2477990f61de241cc8891071209e44488268fbb22243ee47c391121f0a3d0c8870f411d8e44387629053221c414472f91421cba44cc8a50e5d219644e872e90c7228c3974861913e1cba42fc8990e5d178643085e08f43217c2f0479f90ca17823cec8630bc106863d081a08f331e7c0d047738f3a06823b7c7990341016e3b9805a80231dbc008476b8ed600423b1c763002147060e285ab0b86214c8dfc88f111a13fe3818718809b013427f83aa866b0dd419a433786ea0cda2a3c5ad0a8d142e2d7850a8a1b16bc28644458b621112225c5b1089511262d88448881f0e142074413870a104a25cc387097117062d585c08b7f16ac2df45d38b66174a8c7c5b3231d461e0ec9186a14b0e2485251658b6e45928c8c1db2321462e1c7918a808f075c0235155838e45528afc64d22bd450e1c69142a2971acc8a5513b871a44ea899c1cb226544de1ba9136a27f0e3489f5129870644a2897c389225d43be1c490eea1db)) (q (ReplayFast.packedGroup 6 0x7441bd837f05922b040fec1fd03f61e7c3b1864900fa09aa9c4c4ed19014e161368275134e313a6b1d2e725be358c9c2538784da09d46248d54a70b4b7c6c082e50eea0dec1bf931d2706355218fc2f7063d4e063298668a6cb4d943ba4d6386f6358c9c08ca305ca2bb41979384a7030bc457a4d639ac6328c2768d989ac74e049c284e7263a4ba46b15385a63a327a9c0c2e50eea0dec1bf9382a5cf4b7c6708c4327024b9c6498ce905ce1dd41bd837f263a33749c1c32f27054b9e96f92e7027233929c1c299157d2c5629f8b14a703310c9b8c37b26e14dfe3c68108a6fb06241b7537b8bd21ada973cce125ce310c649937706f60b7c674937983060dba9bbc77505ee4dd61be8ae6a5cf03fc973537383fe1774165537185260db29b7c28318914db68698200a6d7007405c5369873e460c25b52e7862a4b9a9b3c0df233549d61bd837d24e909360fe824d0f414d9611081e8a6c70a641605361802e008c05b535f8532355298ec37b06fe195498e535d8a7e104a9adcc6504ee35529acc6890c494d5e1578ada98df313c98c8c6ea6ab17f431253538d361a2406d8992a2ff1a9c8bf534786f60dfc9a5532f83d247ec1ce47758eea4d1c99753518d4e17ca9a7c37b06fa0b5a9a6c07f0102355498c8df4a6970a5432a826aa6931a5466c534786fa0dfc11e917aa68b1a5431f53438bc619a29a0c285134d4cfe99f85f70bea33b299fce130bf23442997d32f0ee94cf63eb8772a677178c33153398d6e4cde2f48662a66b0adc56953338d0e1892998c653227d4cbe39c837d0e8e0dfc0309323043a1794996c6fd0d714cae33193298bd21ae2993c6a701e213ec8bf53258dba1ae2991c23925b14c8691d81e8a63f0dec1be92db1b014c76044826aa63701fc054531986f60dfc98bc65f012a09aa98ad2190c494c4e3268410a6230adc567530f846a453a986c7630f4607a2985c53f13c54c264178804a60f17dc90d884ea60b20c43d55295a52a42ac5df847112f94c0e1be837f2603184c036821ca5ff194c89d52fd87e20e9297dc01d016d4be604087ab0ef602b2979c44d01d94b8e2fe83b4a5c3152c89d520b80c60f426a5c0830c9a104a6a2c0810159349e35386b69a470ff41d24d1f89fa429266cc6530cc50fe61fc92ee993325bc1578adc98930dec1bf92f2934f0dec1bf920a8eeb269c3ba802f19b2312401a80311a4e32642818079074d336668f8d1b19b11dd63ba8d1f19b20dec6918d33851e0db2691cd1f19b2346c6248c99035206c4691818b02be26e41bd837d05ce4b8a68dc291008d345e03f80ac8eeb347c66c804b21a2269c1488c490eea34cc6a285010d7e1af42f486630c721ce43a3877786521bf23bacd1f19b2012c868829118920a1468b807f051e348c3ba826d134e1ce43a380ad02ca3514280823f04821bf435f47759a3e336402590d104da0df41bd92751a361dd43bb88690ece4b8469182850522345c624832f22d6175c2ed86491a960dec59d4d4b9a3e336402590d1052231244d3821f1a66351428086bf0cc61b7434386390c46352a97ac08b016d4b8668f8cd91a7f012c69cc28f21a11de63bc87a69a6710e440b8d269a3f4b7c68d92e11a3e269c12189a7043e352c2fb92f51a4e00ec42787ab0f1634cc1f38d3e9a670e7c1ce8d3f09b613b426f84e9193234e46a280f10d4e462c2a58d33085e312497bc18521454bd64d3807925dd4bce0448262a5df010c1d44d1f934e347c69392ef00f20e92978c03725c94bbe0db81a90a0604f2976c7390e8e1bf268fc1b70352347c09e4d2d87b617f48b94d1f934e087c01d85f903d21ea43ef87ab0f161e8c41492df1a36269c03780791a7e347c57f92ed0d7617943538d2d1a72137c1cf52ed89b613ec1cf8d390a524bae35080e9096d347e4d38d1f043e1b741904d2d9a7e06dc3a383d91a5a0f4428c92e98d4e1af2972d0f503d1269e1bd837d134e4b8e96d8d1a934f428466c92e106fa269c57352dd808628561fe83a8934f4b948508cd9134e34fc09c8c9925c628542fb92dca5c7136c2768d271433010c1d54a15934e04e464c8a152142336401b92e3021243dc3d481e9134e428466c92e50df608bc6a54a1586f60df406f80e105ae346a4d3cd1f2142336411692e725c64b9439c81a90e8e1bf44d38a1d21ba173c1ff850114260e9450c8d270726285250fc6a72315269e69f92e3036e1d1c4d38a190a56147c5098a1b07ee146a4d3d2e3022a14044d38a1f0b0e3512973c1b7035204f2972d2e306fa2bfc1958d1f06362842971d2e321423362971d2df1a364b8617082e91a3e04e464c52df86f60df496d52dd8df6352a96dc6a905b14b661be837f25af018410a5239893648e296acaef06b62ce2969d1fb216d4b460ed81d905494b3e0e38962a4431ac4910525d805a46ac92e52cd806e078a965c09f038605a2964d0e50552096c10485f28dcb1b1429486e4a58f1954331454990b21fbc2e181970a914b162b687010eaa0714907836522e14b0e0e380c724fa1712960c3e722e54afe0ab87110ac149c63aa9270a57b1d542b685c2a57715ac202846d211d4ae63af84a321b94ade0e3848d0b890bf6364811d05f91f9e3eb87e6a56b163c44b52b38f5a1e7a958c5f9073d455e8ab871e912f0d7c44b52af825a146a4d7c56d0b0e) (ReplayFast.packedGroup 6 0x4f269d18e51085610bc7328e17278f0fec97744f989f24ec29e2c3a123f61f2a9bfd37f0ff94f0e09c87370e8a1bf29e0c5b50b72025432f8424a77f1aa416e53998b6e16e49cc40c98192032c3b153bd8b6e16d49d753bb80764b4c1d053b988720e829dbc6a926594e5668d8d1498c71a1c252499b8b6e16e46319395181211ec4cd53b38a6a20e43fa4b778b7216dc5bb85b716d616dc2da93a31ca210145c5539b8b6616dc2dc939b1332260c236898ca73716dc2dc939b273b11ec2438bdea73716cc2db85b9180e11c45fa53958b6e16e423c84911319318e2d985b70b72301c611847d1331314e6488c8518a6318c371813918b9318e6428c532756318c648939d0bea1cdc3a2939b10da1e2c1cf83990076311c9d190a1272a08fc64586fd275b140435f53ab89b6137c9d88c7e98c7324410f914f2755314e6208c91190a13b49d986dd00724e742fa839f0fea1d9c9cd87fd0f5a16dc2dc93ad18c64ed4623822505e231343e591ad04da09d46368c530bfa195431086870cc94ed610f90a0a767310401c939d0bea3214276839f0fea1d9c9d9939b043e2bfc9da8c630d724ea43548c4705d2315a9d9cc4100724e742fa8c8509da0e7c3fe878d190a1b8c62e8c41276604249da8c630d721aa462b82e9188e0a3c9d353b598820b9c9348c56a76716dc2da80df01c6038463f8c570d6613629d8c5b70b6a4ec2268c6a709a14ec607884d2a75f0e3c8a553ad843e4ea49d5c22f188d4ea614781eea74f08fc0f753a598da46b462653a38b6a16e49d0c65308394e7e2d985b50b394e762db85b907aa0f6c9cb8c6ca73717d42db85b91a5a31b48d68c4d0bfe189c9ccc3d5272f018c1e65395885a10e463953938e22055c1a853918baa0e7a9c7c29301754e2e0ec81d70489475e03691d6a713159c2b68561139122362d5857f111a4e1e8ce86e8a70b13dc1d253838eba1bf29bac3230621492e9258624a6e70f9c2fa822b8dc608ac3135371865a09a29b2c05904014d7e3048c7aa6bb0894101531d810210c49ae4e018c0e0f3a3ccc2811c01016e02d8798a62b12dc986c00b07754ab61179314a1f7193403f8277082620643e0877d0f5a094c05482b3216d43d625585670aba14fc2188bec9c1b195414486689c0f19543334e0185e2057c87d81ea9bb7194c2104d9d8bc608626cac65f084535f690c90b6995716740a685a6994716742d38c9f829a15923dfc8310f7d31ee180821a98df4c2425a4c5586020b6a61ec1250a2d2c5636d92ac95db00742104ae980c60f4a3e5c03b03d51ef612e815306951eee07482e5059a2ba40f547b1806e0cbc07082550f7a21a43e687a3059a17640f540bd804602f20fecc5503fa0b8409c8c588493088485b41fd8bf200ec3ba81fd09f631ec35080e90272316417b822315d907f60fe8c5f049a321c3d88c6f049213a464047b1990e1d040d884030ac6287c63d84e3162909361bd818706dd07f62fc803b270a07ac3d187ab0f8e1e2c0fe824d1902137c9748c7a8f3f152c8c5424d807617e49c281eb0f461f1c3d5878b03fa0e04126803b0bf20e7c1d08c4f18de109c63a86550cc61a5464683e7190107f626d84fb0a020e8463d8c870d4203a421682cd065e31ba0fcd2e725be07f426d81f9007617e43cf87b118aa30f462f938505d203840f587a30f561eb43e381f50216058c9ba8c87059a13cc3508c7a8f631ec43dd82e505d232aa3ddc7b10bf200ec26d87cb0f7632aa3e5c7b10bf200ec26d93650f5607d43e580e102111f2e3ba837b06fe1f2a3d8c5f90076328c6be82f126ca1eac0fa84db0f62058c6ce84f322123652561c24302791f2e98e9383193d1eee07090f526c91ec626d810c8f3f4b9c0fc85f9007607f496f937118aa30f407082e9223a43e41bd81eb04da0db20fcc1fd25ce4b7c632937103f1092e1bd836c83f336043ba8caf0496038417480371b8e1e7c9b285d70bb24c746aa8275065e4b3416681f90f961eec128479f9b0232bc07082e9006e136c87a424b8eea088417480370496371c3cf938703c51e7e07084db0f461eac3e381f50596042c35081631c0213cc706424b806e0ba4070877515861ec20fed2e70f3e07f41258e069893008c05c4aed83d20b2c574c7c70f451ec657487a303d217642ea82cb0f6207fa574d0d30f8e4dca561ca8326bd092e63292df1b0232bc174837f04962b0c54182c99aaa0a643ba424b995e13ac6ed8e0c83fb1e7c9739371187a4e2496f8c550496313c07082e90bf200ec1c0877506f60df41bf8ae915da2b0c16481f903d21e8c3d681fc8497038417493890eea0dec1be837f15d22bb41258ac295070a1c624424b84964c32124d38b06f60dfc5768ac304922a0a986c5f900760e040e881f903f64c329c5c5f900760e04136938aa71b0a4c9c04d6381d2358a9c5c1eb049a1e8a6edc37b26f9358e35084b88f3f4b9c96f879f1b8e317c01d85f91afa32ac17493650f460e0498e8d53049a139c9748dda849b1dd40e8837b06fa0dfc5748aed15860b24126479fa5ce4b7c6b18c6518aa30f401d85f905ca4e140f587a30f5a1e7a9bac32f189e03841c0837d06fe0d7c5998adf059207f63ba81d106f60dfc0fe479f81c20e049ba8a8127160cbc3cf8c4ea7170e043ba81d106f60dfc55f81fb0ec601f49a3479f8eea))) (q (q (ReplayFast.packedGroup 6 0x79c1d98e10896301442db85b907ea0f321d9c42f006a0ec42fa84d11cde02041c285b70b6a16e44d78beb17da2f7448283a1095e12c420587f30ec61e8402883b30b2526be2688e6f09be39e20f3c82d0e7e26bc4e481e709a213a473541e78862079a4e4c4e321e926be21884d10e7e16cc2da8e050a7e43d45fb857f17f520b62688e3f1c9637e421c84e303cf16cc2da8bed17de15b45f8419189a202640d581b30b6a334465d818d198a14fc0c889f109ba332a0c8ccbb19a21344662853f08621cfc87a85b30b6a16045fb401181320ec40d581b309b600446688cbb031a10c40408191105a13dc65985f5006a4ee43f987fd0efa1eb40568165195a079c144828f1942211464b482d99a202640d581b3031a10c42da8cc50a7e26bc4168c970bee2724656816513c52726019828921f632824d7c5b30b6a2adc4d78ab8905b16d41478cad02ca27223e0c03303d506460088cbb076227f43f98cd1013206ac0d9818d076230dc136843109b60dc40c88cc50f82329419c827319411f0629f826d1ac620b4409931d0bae1f04868802f009e4ee465949fd93fa30de13f8cac93fb09b404c81ab0366063465d81e719a11f0613e8c9685e714fc6b141e790521ffc21884db06e20644662853f263a358c3268ca5067232820c8c4db0e7e16dc0d985b5071e452c27b86a706a632cc66586b903b619542fa803507420f9c36e85f30cca1fd42fd868701cb1d9c31040118762136c28184fb01ca064403f81d303ce39e47378e4b1c220e1c32685f5006a10bc1d087f30ffa21a441482f31376367c07486a1096e00443d0850900a2164e2fd91531c650bce39f81b3065a0d448b58d3f04ee343a0f3c3b109b6140c27d80e5032201fc0e98099036606f404b873f0e6e1d142c98e3f1c8a37e42fa803508720e843f987fd10521eb43e085df13fa363435489bb06a234fc35c8cfb0dfa079c18a822505e527f627d8e3f070e391426d80e9096e004428480511c3a454c1c585e725211f064148869070e01fc0e987c11376363407486a1096e00443d0850900a217ec8a98e1c8f831cfc0d9832d06a245ac69f827719f5164e39f81b30c9a164c702853f263a206440a87c1105e358c6c289bb065a0d448b58d3f04ee33c22c9c64d086217d401a83a10fe61ff443487ff0f5a4c742c989bb1b2e27f44228d0293fb487469f826d1bba0cbc8af49bb8d521f4607782dc8b271cfc0d9832d06a245ac69f82771a05064639f85b7036616e46ac8d611ace35b46b885f5006a14fc1f393cd0fe61fd43ff88290ece4c746b185db0bbe353c25986a901de0b7428483511aba34fc35c91ad19be1b7468c822522e5039627d850309b602641d881ab036616d407287cb19e2343c6818cfb0bea00d421c93b90a7e02043f987fd0ff220a43be884d1ac6338c35480ef05ba0ce40c88ceb02ca02b42c9836313751f2e142921c81cb0ec470684db0a0613ec74180990e7e16cc0d581b30b6a06440728e051bf238446e5853f02ca27ec9c489fc81cb00cc2fb80e5073e4ee43cdc3e71cf1039601985f70fe61ff43ff88290efa1eb43e590b70462089425c842f010202b43cd8de91bba14fc07244b99bae0b9417940e59ac60394179cd351b6e3634073c301217d03966b1842f0102103c05684130152177c0e180c70972039407382f30f37059409c8dc285e716a461b82f30fa21e6a741c0330bee16dc2dc82811c1a372c6f48de31bba375c29f93b90fe6434c3ff8829263a358c2ed85df1afe12e425990bf0016142417a8dd1235a4d746924e7d847e4282739c5f90f9539462da85b9228538e63b28829096e12d42ee84050769385e2d985b50b45368e02c8601077135de35084b69a2b46743764cd780c6454a648c4f709a12dde2db85b927910ec65bb83b1192235dc66b8e1721de13dc7398e7d0a124f2a66bccd7261639f266bce7d1aee136c1d88c91274639445bb85b70b6a345466b80391c720e3c8a584f31b463a0c070842d0fe21ff43c6810905d24e5271cc7490e6e16dc2dc8e730a1238e40319153079a178c1fa869b0cc534566bb84db076232449d18e5116ee06e42db87450b72140427d8e831a3639cc2168d150a7e142401d8e39073646b49eb530ba7320f6471c4e65885216f421f8be29aef35dc2688e729aef4e8c7288b770b6616d49cf8e830a7e39f426e8509182e38e42de85251cca2f0c1f68bed085a385a1d8d3a31ca216d46bb8e8308624c2c70b83b109a239cc29f84e317d90ec69858e17006a4e8c7288d771d0610c4040838516ee16dc2da84db27a239cc1c7914b09f6368c66b81d501c20584082878721ee1d8c3fc839b27320ec471c53d19aee136c9858e17006a4e8c7288e8308622ddc0dc85b70e8a16e429f93d11cfa142471c91ad27320e6c9ebc7f31052358c6d193d5a17e1aa418893d3864e1ae29e8c4ab0a094c2e5bb85b70b724c2c27b8e731cfa142471c93c980c60fc41e6530b9aee4e8c7288e83086202642db81ab036616d41d58817002e335c0c684d302c24c2c7394d778b6616d46bb8e171bdb13f42ce4d778b6616d42ce93cf19ae00c49e493a31ca22ddc26d84f31ce639f407185091c724e641cd87f30ffa21a43c6810502b6057c6f6837306de09b4144832d22be35da9e7c5b30b6a14042ce53cd885e0e829e5c3f11c71) (ReplayFast.packedGroup 6 0xb8c9b3532d8b6e16e499641918bfa17fc0c881e6a7630bd41808d8701c20b2a61dc5b70b7230ec8d68c32a6cf4d744824ca19a62272611c83b380c231ea0c8c1910bfa17fc2ea85b70b6a328498a8cbf09a213dc35389c9076613641f3936699434f0c0c893b10bfa17fc2ee85fb0c2e2ddc6988bd50472018463d82f503e6361c48280e905961f3c0fa8ca127a300dc08453c387660f9c0c893b10c2e2c742ea80e323354ede0c2859e832317f42ff84db09a2064498a84df0765064626d85fd0bfe185c268931509c2137400881911a3e4a229d8c5fd0bfe185c0f393a500224a249d89315276e137426f81911a3e0eca9dbc5ff0bfa348430b93a526ba2414118840900224a2402281e70dc61d1439b86fd0baa4c841d98503074e01e4531532180760f9c99053b18c2e4e9465f8408a74b06e40d580ff02794cb66c391ad1a394c562db85b91a7a46b47134d218b6e16e46d991ad1a414a262db85b92749493e14582a925352f5611c9186963b04e42044a4f8bd219a24fec03b264124162db85b913f912e60e98271053221e2179c40926ba00441d8873f036616d465f84b91a06311c97f8817279e33ec6788d0f0bea10b427183990fe620a41798ce3137620b44828a4f05264a22527c73f03664a6c9ca8350920b42fc1808749037a0aa2416c6a90e6e1d1499644b988120ec439b8745163a12e402693cf105a370c17093b71b3d20b640b93cf1c2200ec65f8e6f0bee39e426f839f0fe61ff486987ad105a21147068d70905b4f3c0c8873f036637a41728d9f137642fc1a882f506021954145808904ce2f546a4404d881200440268c8a89732c741d885f7081200442da8ca118a64bfc9278905105a37e401d84e3073e1fcc3fe87f521a61eb43b39315276212e46eb822505ca42dc6c6826d04ea42fc6b082f50caa02245278266a76316d497f88451c1a358298ac82d0bee08c417086271b1a1b74934524f997e1cdc3a281390dfa36f417092691b2d2f561128a4f852e07fa482cca1120a14fc1d885f70b6616e45ea83f5094a1a1c117924f0a7e0ec4527842d0766382c6f986250a12219c71cce39261b1d949864a4f8b6a01e45274bd58b6616d45e88baf0b062f52482c53f002232846298b1d076210242d985b70b6a4c545e88bc9275214fc48285090b7a388a482ce59120a38b29d4c5b70b724e5a98ac5b70b7210048d68ae926a64c5409c9332a62b178c3a4873705264c529a9c1b90e8a4f52927c4e3249d4cce99982e105d635fa999cda705ca35ea927c4dd1c152c7658e93c308112c7658783b10bee102465f80110b6a2bfc6508c5325fe2c741c0803b03d21e8c3d5878b073a0e7c26d93cf0d761a74927842d09c638fa927c5f7039e064472584070f412c762da92ff197e16cc2db8df91c0a4f3c708853f163a2c5c2938e0a997f13ec9d84c5398a631a2650c81708112c3e11783b088134d7400883b11882325c2fb8409161e32cc01d8cbf0fea1d9c3fe87ad266621146504cbf8b6a4bfc65d839d073e10b426d939f19a12c3e2da92ff1976012468f8cd127524d4c9e38cbe88130f5492790ef1965101e2da85b90812101c58753cb8bee08bc9ac53338bee272432a828b045e4ccc33353a9875613dc9d48cc4a79316d42dc808b08494ea629f85b30b6e16d41d48bf317ee332c2de8509197e0fb465b539987c20f6c705404d98a60134634539583060dca9c4c2db06a54d76008935d1a3631029aecd1b18a6205c634535399a210a465d53158d36199213cc27902ca02b2985c4f309a1493e9cc83db196d00469d18010a2d71eb488bc0330bee09f488b40a7887e368a008c011279e029a072c0e50fe943ee5bb8cf6a1eb16cc2dc84a49d0717dc85b45a1830e16cc2da85010b4137b632a8268986f0bdc6954c2f87ce0f9472c4bdd89ea4ec24fec5ff0bfa1e7666d91ad19ed1b0e35485418a021af2065d24f0739029e0088cbb014e032c65f843f197e0ec43a487370b724d4a065d39f1996032c6598035076217d421783db073a1fcc3b289c9185e16cc2db85a90b6a16e436186df0dc213cc662850917e60eec5ef8bf50a86150402a80570886218c0d081c713051b0e6598035076217d41ce87f50ece27242d985b918c61882065c0cb07f613c2325c5b30b6a37b2278c5b30b721282065ccbf085610fc2d985b70b722f7c5f18ccb0a12331428f84f117b9029e65b8c3700224e7c00880990b6606ac0d985b5014e062c2d140a7997610bc01a83b10bea136c1d087f50ece1ff43be87f30ffe1e2c65b93990022192c2dc85b7235a32740e88081070a272461785b30b5216d4741879d08221c144fe85a30c4e18940ad87570cde029c23e87f50ece1fcc86986270d86218c41284490196033410049fd843e08944fe4e838c9a3834650464b996e02042b38099076216cc0d581b30b6a16e470b815b03160d545bb8cb30bea00d42178e8309b60e845fb8be117f61fcc3fe87ff0efa104c053864b08f6071c8ef4e83996e018c8a98d678bca1af261bcb77196527f69d48c96939316dc2dc85ff0bfa32748d68cb6920b16d42dc83df087e2ef2416c5b70b7217fc2fe8d35235a38722c9c5df0bb64c521d9c5b70b7217fc2fe8d2b235a37ca0f3c5b70b72350c8d68e2c832316dc2dc85ff0bfa35248d68e32802300440c88817105a)) (q (ReplayFast.packedGroup 6 0x20ec2038d49105a4c2c69e8509096e12d44808bbb17960eec34f87050192015c0d0c3e1020a45b43708143038a06843b7886310a211042e1482d8b6e16d407180e11a7a4ebc68e440780b60f8400685b30b6e16d42038bc9179615ac5d644078c2e150c02d83e10bea07541cf87fd0f1a16dc2da85091a7a0e3c8a58d1d01c2241420381631a4a466c174915d19b5101e0708104801b016c1f085b70b6a185c2038d2b0bea20b426d800d071e452c68e8543073e1ff43c684fb08124c2c6a480e1130624164828c4c930716d400685b7071e452c68e882d09b6016c1f084071a5617d430b8543073e13ec20486a709b203849858023002e35243fe878d020a466c0ad816305d202d4692828d19b524160b081048a8700e401d935d19b5003641684db080e34ac2fa805b07c2064469e8509001a20ac41788010ff20eec221c001073d003669e805b0a1220b426d84071a5617d430b93a31a6a0f840c8800d1c721fcc1cf803905e5003602d83ad0c2e101c2008509105a136c69585f5274634d41f08c33070606442d985b70b5216e41cc87f30fea1d943ff876707760ed42c9800d0012015c02a84430f42104c34f87050a8612944c18bf50d0e071c31081a10dc2218a416c4071a564e8c69a805b0b6e16d44828c4d105a352427484d11a7a142429f8c10920b101c695805b0c2e4e8c69a85b7002210bc0ea890509a234f2482c50917d520b62038d2b0bea016c30b83e10b6616d42cf815b030a10240ea8039073e1ff43c6930b020a038c69e4407a74634d402d864b080e35223cec5bd086e2792205c043081613f41d3440b80b60f8407f85b7035606cc6a4840b270a31340c68d3d02c214244ec440b9ca234d42db85b51a3e352420393851a7a142429f8bc8880f16cc2dc83fb1cca34da17cc23906020caa143c2e905de0bc417c84071a56372c6d68d8504721aa4143440781fe06e40d5813d00860eac02d83e105d20bc42db85b50b7213dc27e840b0d52101c6928de91bba018411c830118f6142416d85e3004610946eb822f0a7e2992143c749037a018414344078d52101c257c3290d71102e07f85b30b6e06ac0d98d9f1b2e14242058d8d1ca2063462b816113b227e41fd85bd1b25102e2db85b50b7214fc6028bc9087e0fec6c944078d524f4c35485b50b720b6c011841f09fa13dc02d83e10b6e16d42dc84071a7a352469a85090a7e30145e4843f07f634da203c6a905b20ce416d801f0e9a06f415342f985d20bbc1788749037a37046a18de31b3608e403086a9050f0c0410a82d9067243920f3c46f14b107560f381d509b6134470284ed1cd5079e0ea84e709c2382a0eac4db143105762db85b90f39039e077811880b70be41ea861705e607540ae8cf7045e039c71182f907f637cc01d81e707aa0a1c6e885f71a62016c2f284ed073e4c843fe82ef05d21eb4690932d108a0c0416c83391ab90be60ea80e709e2388a143c1d501ce388c2d985b9094207540ae8cf70bee09ec1178d31050e08e469082eb03ca1e943b3819107aa189c37181e6850f07540ae8cf704f608bc0738e23050e4a2401e85f71a6201840c885b30b6e01ec1ea83fb1be6079c01d90b70f561e943c58767073e468c8b9415d83aa0572073c1d5080e3744344873708d2185c3a4869b1a62016c2f1819127aa33dc2fb8287045e09ec94493c91c3a039c204803705e20be2073c385039e16dc2da85b9197e4c540738b1116362c7c0f2840b095e4aca073c2e505d64cb40738d20880f0754344873708d2185c3a4869b1a62016c2f185b527aa33dc1178407002210249448cbf0b424f2498a8e331c3a14fc5368b1f041a08e485f8d2105c24cb2203c1d51a624f5467b873708d2185c3a4869b00c2016c2f2874d037a00dc17c82e905de4cb4690830104720b6419c82a685f31a240c885b30b722c44590847316390a1e02d85e50c2e17dc0088287006e1e6426d84d1262a13840f342878b6e16d406f80e309b24c520eac5b70b7246b49d483f51a6e1a242dc85b7235a0a1c66d8b771a56079c30b81d5081213b49d483d50bea00e41cf87f50ece06449da8624850f16e42db91ad16ee34ac0f3861703aa102427693a907aa17d401c839f0fea1d9c1fa8d3703224f2a0ead3a907aa185c07f82f282bb4f54698405b80b64cb448286171059030e27393cc80b7335c6988061187606443a481bd037216a43a281d505862724690830f0436087410f823719ee43942fb82e1278238741c2936701c200dc0f487a30f561f1c0fa877b19424c5435087a105960b3414382f9251209f40408763080e02b4054814102ba030c02d4287a78238741c282c303aa022488e82870f8e07543d082cd0c924dc29b3cd31046e33dc2fb821f058607540c88617002210249448cbf01124c54350911d03060a1c947511d81124f0470e83850e7e06cc6e8834f04f607943d187a10c920a2c13449c999ae34c45ea89c927aa33da4e4c9c901c234c42fb82e9006e08bc0f487a30f561f1c0fa93b10d424c54650d11d09a12c762fb822f279648640f449c98c2e2c720c8c6170bf617fc2fe8cd7032210244e4932d26ce04e469049c98c2e17ec2ff85fd105a241666b8ca0832317fc2fe81910bf634c44e493d51209272617482ef265a272469053d5846e42829e1c35306d94d9e0c8861705c2) (q (ReplayFast.packedGroup 6 0x30ee3698c3a83fb4b7c0fe427980fe09e2061c03901851e660198798911b1d444464e6588f64b0a71cc35b2381223e96c888e9baf180c535479d81ee1e722c9c5f90b250be62b782f88a8700dc2a14dd1806a4f320f0c5f503c137062ff93729b2700d49dc4d77819a48926b6c14523f111d623a91c89a5b17e4696490f89e64ba2095c12b121d101e26d84069abb048c9ba4a15809228526a6c1c5241d21e60e98878963b010458e4d4385164a6a69bc0ff26b9287e27d8a1e878712641e1400d801a3532696c03b0739349613d826f1fb9348613d826f1fad34761f483df1f1532fe1b6837302960d4a650c5f909de164a631ca4b08f62942626c54b084530ee2f885ef025a00b41e3851a986b03ac08c4c33807e140c1f883a698631b6c939431f8c0618143a7422384460b8418f488d8a5a2232590c59916410bee36382fa9813022404290e497d7170c93d8448964312f45884b1f8046005c0bf80b6963b090405f4b11829a1582536c1ad034a0632535c64f0be5299630583ce93df019c0df4981a15626044c3847717c526062468473130127264e4848d091611fc4c449c99392268c24089869393123c2418bfc921f082c188444b819a19c42254905920a3c1c1728ef4920b0bc41738f6090c70af4544482d848242820fec1fd18c91e760d981b124420b72382c5ab0b5e3092370c67b0be51b7e39e90e08d3f024c2a984228b2700ec9e24269811209a229cc0cf24bd12de2da9266884b04fc0d791cc880f138427684d11c090be60a181c502d107861ed91b680ab06ac0d985b50c2e015464881e105f23214735801101fe192c0c68e7902c20c049d18e44860314fc21889e285f3015464882f90602192c737430185f2016c02a85090c964f1c9cd8e5e85f3016c0f080550b6616dc0d581b30b6a159c17c8509102e0634180840717ea15e460e44078b6e16d42c2856f17e50c062d985b70b6a27844fb856b13f10be62b381e100aa32440d581b30c2e31fc00880ff031a05842d993c70f3a39520f0c0551922016c2d985b90c2e394468f81e105f20c0471f93c71cca3952180cc911a3e0be472885b30b6e16d428493c7060238f429f8c1d17e6160c61043018e921cdc2d985b70b7216f45fa8c0708de1a6c61142f99ca239bc7258509278e1d2439b85b30b6e16e472f843f180e2f7c242869b1811078602a805b1a3e39e46488e6b1ca2391429f81e10b6a16e421f8406850f0a2c05c41e1a78e396202ac05b0c2e4e6402a82f283ab450c72241a18a124baa02ac28700b64e6400681e100aa4f549de81d50bea00e41cf87f50ece1fe441d80ff001a016c25b81b9035614e202ac05b03c2015414381d5273217d401c839f0fea1d9c00682f923360c049ea81a08603064417493cb1b250be606f89050191068602d83ad0c2e078402a8401001a018414381d5273217d401c839f0fe620a467180e105c606820f0c1d5050e17d402d9399001a07846cd80e123360ba49ea8d0883c30034030828703aa016c9cc85f500720e7c3fa87670fe621a42da85b9277a1aa49ea8e6b1a12038c0e7919b05de0bc46e08de304720be41808c7b0dba085416d82d90bc634b414b8023067210940f08d6d10f2391202ac05509e114e636e82f9027912de696916d0b2506860d08ce7120a08e400b807a83430ba468185091aed032607180e11b2d015e07082e923350156234828703aa016c9cc85f500720e7c3fc883b0ffa1e343f988290eca00340c885a90192159c98581a1077614e429a800b00ae01543708105038a4f542e18851096e164c25a81430ede08bc61844b7850e075402d93990bea00e41cf87f9107614d43fe878d03221fcc3b283bb001604148cd80ff001a06e40d5813d0b6e16d411c8a65258a29aa0d0c0c926160a1c0ea805b273217d401c839f0fea1d9c00681910b6616e4284886318c61892064c28703aa016c9cc85f500720e7c3fe878d01fe00340dc81ab027a01e49ea882d01921a9c48280df020a068411793610d3d068602d81d5050e17d49cc8039073e1fd43b38191264a4b02064c00d03aa0a1c01c805b273217d41cf87fd0f1a20b49ea87f50ece1fe441d87f310521d9407f8383032216dc2d485051392164c28480e322da0ed41dd8535096a12dc4f7890f01921b7436f80570e0a1a842b782f9186a06824e4c1910b6616dc960898394ba149c530482d82b6041406f80e301c224144168d96920b16dc2da89018d4e1362431d3d50b2520b63548c54850f20b400685b70b6a240470286a709b20a1c9ea8cf0850f037c0ea85f7006e0a1c4314901905a075400693d519e20a1c2fb80e3006e218e11792e4905b382c02d861726ba10246788cbf1c0a142402d93991c161cdc2db87450c2e04e437e8dad0dc608c4534807917991e868ad810a8d3f311c0b08d0e8b2708bc681454385de07a2220c44119c60bc46bf444185d20b9c675440b846e01ea006c00d1a85101e2148be0801b016c30b83e1001a101c695840b0b6e16d42dc80110812313427c8e511a7a34d42848bbb179210145d6440780b60f840c886170bea150c203935d0812336c0e78441197e34f2220c3830a12137c1cf87f30eca20a42c987a10d424d4c68e44078c2e150c2fa800d00b60f846198383032216cc2db85a90b7207541cf87f30ffa1fe43b288290f1a) (ReplayFast.packedGroup 6 0x19c1e753f7858a480a92fca710a4a29a2376c091037d0af6394925f05621d0c05793f7057a29bc4ad8079057a254c18c86c70eae0ac43418963236e505430d89670a521bb29fbc72924be0ac43a180af17462cbc03c896d05621a0c5be80c70cda46dca0a847727ee2e3aa0ac74327da48b2a06cb630a422e1a5c0cb9116b614bc5c053ed8c16452a9f2d18504394a6e264851ca4bf19cc3344b218e7a19b4298847311924fb45908966a4bb0b74189511f8a0a1a9c35c511b898e03f2863c8f111ca11b44734d219a423dcc1388f58952f431c27f4a87875a14723bbc59928191ca63948a87282a18e43bb48cb95d21002462c58317d5180e30186428e532a64462925d0cfa1cd43368729039a43742348a970cee174c4678a89152214a488f867d0e52073446287350b9e0ab409183231067140409e4729918a1d0c54386730cea232c41988cf0cee19f43368a9515122a443ac872922351bb6376925ea23729e4546893f075e505c93d91f68e53123439448cf8cea19dc3a18723024a501c28d919f00420f3a465c07928292326066847308fd20ce464853110661c8c46748c99546232c46485270be61c8c55048c5953223140e68a870ba6446c547852f1511446e33e88c5039a2a1c2e98a890cee19b488d929b0cda19f45438677282a23140e685d31512446c9f28743252647b29f2c3232535446e0e685d30cea19dc88d529b951a24fc23b911f94f22a345488a9d15092a1e92e8a96918b2a6454788c50a5a2a52462ca951502199c54786750ce61d0c462831525360c348f688c7058617cc1688a87153645cc2bf870322ea447c93848c5a82a199c5478677151a231454286c7151611b49f25417838e11ec2e248c5918a19d433988c70be61d0c09183230d520c3aa0ac67d0559504e14c8a7ca33b17942f486848f2f069428c44bf897e1462375c58d0f2d0c360ec81dd06191ba68ce86ea8b830d942c386e90b815046301863e8ccf193c333525d8d0e19f492e46e18cfe1b82a05c5270b8a502c42a540f86ca26b2a06c4c31621497e08e925ea81722049555409a80e17ca33ec6790cfa199aa03c38f07161452468c1dd071e1acc2f948cf919e23442f9511b8e864fba7e3c743157b04943538518956b446c81f41458e0e05142a34a0190662af42928ab4906714c42948ab28ddb20cc43e86ec8f0b280411782211f8d1c8e25f91648ddf1e1406e46eb8dde1c8c3755405897e1452a01c1cd0ba5500656682af12bd4ffe2978b82a7fb25ac1578ad8a7f70ca49c153f98d1e43729fbc52908fd1dde39a87430eed4fd62c18a8a9273049449c53f381b206fa9f6c75927d94fc60e2891ea7cb1d642be93e4a23f222c0cb911ea7df04948a5851aa4e71d6493953ed8dd216fa394c94508e62502374c85510a6220443886e90e5245d29f5c4ab0ac94fa60468266a107427483b83db21054f9e2b281ad0a392a76066847f823a11fa3cbc7190f2e059a410c26f1f2d11fe1d786c9104111ae54e847f156211ac555447f88fe4f9a54ecaa3153e11b454e53e5a70e16fa7e1d3e51f854f9e2398aa89f873e6c1108fc2a7cb08bc1148f469643161c2bf856d123e25945908968a19f433c2e153e385320cca156d3e327ca24fc156894aa7cb24ac9f1d3e305720acc53c53e394060abc50453e1825e0c4a9efc5bb090e318a9eec75922ad4f6e2c2809f1dc5455e2c38d4d06ca455a43ac48b0a6221d29ecc20504894f5e1398e9690eb186c43a51c1891647029e9c7550afe17029e6c1a30ac14f2e39a92e49043208422453c984f609fc74e525d856249729e2c75b0b89470630d91c0a7730ac492e8a96a38314c48e053b180760e828e0c75b238217129cdc0f7037d4e1630083bca6eb219c8699356a6e704bc1885371807607a29b6d36d0f454d9e246875926c94d4e01d9352a6cb071c29885c5219f433c06e53578c024d923e1c7c30f4a42da9a9d2d31a5949860a1926125014cf6044928e82d705ac0cb816c940b11a486e4939875a146a38bc88b0e2d249649c8925140a25241598a7ea393469c8e48a969c731d5471c532d941a01b43418a64a64b256c18c895294df0af44b74a5b8466089c7a742b1a64a0af4158894a94a7296c5298a6ea4cf01a410d51cd826606fa68ecf971a3a3e828dbcb61057a257a49cc939057a0ac415d8926a34f47348d391b694a711b45294a0d80da08624d1c0b9019e499a4c9c993134611b44c44951a70e1712446c6c7111924e65068939055a2542506c2af05722832992d35712d947368e691a712714c8639a87430df943563a886e894033e841148f4a927b0bf408e933c924b249415a82bf1279080686a8200924b249415b8a009f130f647c44173810e05ca98ac7d705f94b9625192c9839a4372961d22d1521203640685c4a5671d941dd48758eae21d294dc31915094a2607981bea4e70714907526781120a8a92fc3af0a19497653c82b7127d48960c480baa41f14c468acd150b8902be1028d5c81571b1c3764003815e000c05551f987ee018c70051cd857228d28e4c93f057e280a43ac6c70d161bb44408874a383215c43b868aa36f0af44955173950e0d6c54d515b811202e2227c44f227d452e03183cea23b492c1ce4463a292118a3ddc6a10f751ec617387b0a1574b4492e4f61a2de4b22451c5ef1145))))) (q (q (q (ReplayFast.packedGroup 6 0x19d4339866d0e8623745758ae715e62b04285919f06ea1b1c23d8125150e2bd429685c510a2207442f91f70e0e0eb494d8af8952f132454b4a878e4650224a8c95116462ca41ad8703213925463ac85ab111a0cd459e48a38eb2071c33b87431666228ca2e88fb0d8e467c8e0852d12a124e659f833516551c163828b91023a2cc2439c1c70eb219b43a18af3018e24e443989b892731cf4336874303920dac8bc814b069e159c8968a8717d51dbe3ac89508a17071c3ac85ab0cee1cf43368af715ce2bcc73285270d8a04741bb80c70806505c578885510a2101441a876f15f2142c09f93ea90e7161c49c8bea90cb2b745cf8ba70eaa16ac33b8be70e7a19b44e792011a9a100c428856524fe511219ac35b066921863ac940a8e0b2e7c5d38aff10e61c143aa8b4715ba2e4459883750e060b14364886110ca1f5c3f293e305fd0cd6381833490ff21fc4b84e6595f62bcc57b85271cc948065cf8be7173e273c5d38b7f15c249f46a64899835a06d404b90ca8fb72e941b29448866b0dd43638319058a22643ed87eb033b0bec0ce83348f23071c3c8509d8a5a15fc938500f8b2e471a5f4c35b16751e4604f85850f212cbe04f84711d7d2b5e4b8836512a52a5e3a185189147121c23d8be884070164101487f923e0d7c4ae45d1952e0cda0b6cb2f12b502ae15e87490e8650440b6867710fe02cc05881c901560c8c091938b0256036495188a2815702ac43f81c9057a02c40b694110d1e0a442e8945728a502ae43f81c9057a02c4059816d0cee02aca0888f111de2b5c148945327e2051c900487f90fe303e3a18b7d864649a48f64ad782460c8ca0e900e90ff504415e829110fd2b461ac835b13a121fe84e945290e70d6c5a34859893a172a42bcb6f0b1e2e8240dc74b0e9250749f9416d81561cd40b6846925922e3a3abc471181d10ee15b8489159d05b60b6873501562e3c89986be82db02ac5c781cd10ae50f48c080990e961cf40b68075016e021c042941d0fc2048ca188b2f063210ec2948079284d10ee8c080ab171e2e945be86bf00f21d440e687350e86173c86e85670b2a128c229922d28624aac43f887122ea1c045cb416d8eae0adc5d29449159e070c1b2858f256a498438f8ad7112a1e5440d816d0876040420193350b2a479a42bc96d2302254c4b8943f0cda2584a2a861b0d1621cc48f887106ca163c38f47818c9e198a055c0ab289e50dc055867710b251640e3944f0eb202642e288570f022b4406e545d96020c64599545b8e022d02568c677018e03145685459890e11ec5b3543780f250daa2bc17527e319dc3a5874900de04cc9f951c197121c8c5c9509d807a04ec099909c95bf2b7c560835b15914276a0e80b690b302ac33b85bb10b201e4a2548598156513c42c85310a4e01e433b86750e864fbc4bc48598156504442c4c3b824a30ea42cc6770cea01e42dd84a121de257c8a590828b834fc43ac8971123e17044a940ab815650ec05591c1213a071ca2787590b8a215c3c0809910b147062dd9458a13b01e405585bb289e509c30d941109524272055d41101564e2c85782bd238202cc05881c9219601bc904813ca38325b403c866d27e2513c8e0895e8157513c2dd8315064602ac59794590d8e071c3ac943b12a1216656d80c501b902ae05585bb13925152055d44f0b760af4a2b945912da0c8c4ad8953062a1d6439e80ab110a21f442c87d3278a066417d82c3058a25740a5836b069d02ae191895b062a02aaa2bd44f0b76515ca2cc0792865515e9f8832312b60c543ac85c512da215444080ab8156186ca2ac07912bd514e122806127c951464388714a01f1d0c09591ed01b2403c016544fa30219dc04c896f038e2b845f38ba716e61d542c190cea89b0914037821c97cf121c23d8be6a88b0de442f8b310d922e423c9c79301b934563ac86c50a4e3452a08c07928212cbea228b2ea8231a34a085325a64a25baa25d295130225caa24c9cd288f0adc4da52b5856e2b3c95a8ac8974b2e9415b8adea70b01649c25445856e2b1aa21c75517d5483e0e38759091a483aa20cb0115f6223457a543f8eae25b2a1ecafd056e2b02a1dc48709222dc2a1cc4972591509ea138b60a8632b544b34b8fa86225aa56acad5056e2e3aa18d431173950de298852d2842233c5ac5435a86a25f42978529132a233c4cc54358a4e14c42968979119e25daa19d181286650d45ce853116c150d615b8ad90a622b32a19c96b0a62257a8c0c96f23022e8aa18c2b715b1509e15b8acc91471d0c451830f284e467a97dc01325f54f9e39e874327cd4d561ed9354a85f1d445d0542da04a40fc1ed9020a8570f6c786539b86b22ce2807c74b0e9203cc9cd4f379e6e3e8c174900e901b0c3c11c831287d720341f54c3b8e86501c28c919f099a30eaa14c9cb16860d7c5d0542780560b72a12c60b07a513162628564a8471aa416d4b7d96fa2bf2262c563098a169a5becba506ca273223fcb7d15b6033423f48a38256228a957d407255d503690182c516852e065c0940d0a52148c5ac54218a62149c5ad541f8b1e15ec5fb53e58e961cf43a4873527c919f632b842088ff2df45c78b2f08fe2d8215ec67d057950763a587492837021c04281be857b0af415653dfa7be24c4236892ea833004c00a80d888e724dc2398930a82b) (ReplayFast.packedGroup 6 0x51ac5e84bf98a2e14540da874308c9267e2d685ab0b5e30743a19164930b267c2d685af130a265c5e4848317e51e5e57c86cf0f2d2f4e73285f2933f16bc2d68761183e2fcc2448996930b16bc2d685b128723012240c7610b5a267c2408baf091225ea240c5ad0902123c4c2499f8b5a2f4c5fc8483133d51be2d585ad28d551b63298422a8d72674a34c48317ed519e22f84610e8651960da851ca8c716bc2d5899909122fd292bc45f08c21cf492b52638aba157c39e9262a3eb055c8fa48ad920622b42418906a8c34f9c22f47098e121c342f9545f93321224611545d8126108aa2cc74308ae1472a2bc6050da617caa2ac3d525dd514e32985f2a89f00d4207880f0739512e2d885ad0106193420a5449827232c2a0ac459282951160c292f4881f16c42d6840ea31713d48c5479f89ea1e7a8c1d183073d51061f283e31cf550fe70a83e91c114bd601e92f4a87b022c016543b8b5e16ac2708535285e20a441b5437810a022c87052e38b6216bc97154358462150a207c081081d50ce0b08590a85f16b42d780e30969212620787ff1091509e078802ca83b1d842e554178d9e4592a08c2911639502e35082caa813138c2c942498bf20922a02c04f21a14906920850ca7f31d7c8c7440b8082018420553f1a8964a545d8847b17514fae1be86d10e9d4f8e33085f2a70f19e457b4d95812a3652996c06d26594dce0e685cca66b18b42f94c49802e3122853d0a704394cbe7668ed507b63b9a180c16106014cb630983cea6271b5c28d5307871e13048d5528586824a1295ac5e30c891fa691082d8866f050419b87e925954aae069821aa53703b492d8420a4ff1abc355874ea4fb1b4c3a786af0a3948961499224a4bf376c076925b819e4392160c27d222e08bc3d387c505811f0e3e182c0a47719e4900cc09247947de304821aa3cf1a94351874ea2e31bec35f45bf8eaa15fc38191710b7d470636686cb0be546fe1029255050a09128dbc327113945e61df913d036a119287cc637270542be1948244815f1b44057509d893619dc3b0869aa10f11a434d4fb38eb63eca815c3f523293ece0e384910b8939960128422981f063404c81f897d713dc1d54be78d9e146a267c4cf0ac92df65be8a3497b3183c3a74bcd847e07ca5e3c1cb0b66063488087390b9d2e6696a8b649723509c4af4b7fa87a254a5beca09056e24aa59fc113021e0dfc8d581bf0292482259ed2d1005a46ac03082a8804308841168fb280330064010807a9203240428247798ef2345a598c6c11ab9040e87c8102965f179431f4863a36e25044318aa494df2a645378ba296571794a0a4b298cb61072591c1230625015602a83b09643073457cc75f21b92bde31c8af58eba1a6a579c5f909ce038c9784ae180c20ff4086c04300f5041e0868005020d2b5630383f70c85271e1c589c6952f26a451c835f14450a7e14f88f494d71d64a1744bf8da612fa529c6d32809292e33891f68eef1c243bb47238da61c8a506c6db26e527163098a0c889f195c2274523938a148c5ec851f17991c165138b6306362c92306c60d265919b63368704948f114c5324a458d1a180a4e3c60b0be5148e4e2852d0a4527165e28bc70a4e2f024b1c657083925465228a43090a28ea4a5c94b20ca0f8483d494b87ce0f648434939a0be0f9482448f987b20f9c1f1908691ef3b84846842f20ed23d6030885e909706b42b047f790961fda46dc42d1db1233e2bc8585182d22be2fc803b265d11e674d84271d31079e5298479090a079a23cca5108f2292a451c083262522368fd8e7290eb39cc2fc803b247521ce18d8a8490cb038c273919a90bf183410c485d844a4c1a05ec0170179215e51e846d1485148e2918bca8e0b291c5218527148119b692f85290a62299a2e0c56f17d9134e07a84d2898b17e49a944c384ae052c1b5835088ff353442e833686eb4a342d1433582a21312055c0ab039a1cd49fc87808157303c2e0847f01560af4261833506ea2bec285c31916590dd6346833528ba1d4418a938b0cee071ca2c837506324f7459389bd0b06217c2e18b2310a60d6c8df43758cee142c1ba812510e50cd633b866d0e0a23c4477942f17422bec596919f16f616c442b83351685215e33b8b7b16de1a3c42f89cb0386215c1b2809f165e49841448b9502ae458a382c6770cea193c33687430b561d640e394590e0a21949ee886110ea217c4a8893900f2233a43ac8af137a271c4468a87138921960e388f910c2228a382c1c70cea1d0c2858ae72882236c54344c388fe19dc5bf85c1057a2dcc570866d173e2f9c5d387550b06071c2e18851103a111c202840311ea23dc8cf873d173221d4382885f02ae479c43284c30b4d21d60928a968b8301e43a18b7d12de0af423f932512d650d433b85c112be254c42f894b12ba256c4b8896306b62c8242fc1c90d1a1cf41b5814b25420a1412e93f128a51a16217902a88ff11fc3a18d5d041a0c8c18691ed215e1aa4535447fa3022e3c327816d10be50f457986850c1650ec03c83190e862b54336942710ea48b423f4ad58a4e48b456a4af3971e05b48c0885f287a0c640e3874315e650ec430925b15a92bce0b6918110be2e3ca1e83190d8e1d64a199427270e4ada42fc16d264a01e45c791810cda257c43a896c86eb1d640e385ab0cee)) (q (ReplayFast.packedGroup 6 0x2382485c15101f9238647085d70baa0806100825291c342dc38b87a30bb621a41294717a6da42da2acc5590aaa14120cec319058a1c0c3a887170fa61f8c0ce48d9938a035c99648ad8aea4962455c6cf0a291fde35a85f28b530dfc340874e878f467c34d416782ce16c42d683c716f1120604f8be0878f11a41e384810d4a1a9c38c85950b511c6659086be890311a41e381cd0b9a2be42ca86b6878f059c2d885ad0b5630342d78c07078e1b3c8ff85af0b5616c40b38c07078e1b3c55e86bc883700fc08c43c7878e349c2d785ab0b62059c603921122c90f1e0b385b10b5a16ac606890d121616bc603841b09020f1438483c7097a1c8c03b8155091e15920aac155254d1b7e01e943c890316ac2d88167177e4bbc240441b8b6216ac0b3841b28ee2efa20dc5ab02ce16c42d78c0708361a9c3518514883716ac0b385b1121a242c2d78c070b5a3034092807717ce106c35b45cb8bd21af2240c16728e6236222ec14d0392063222bc7f70b210aae3b283b482cf0aac240846922f211742d5816713922f4a0b3c2ab0e66120422b816723fe1d7435b4481855611742d785ab02ce518c611875d0d71117622b82ab0ec211a422e859524ca105c331445d8556116e3af86be88af115c2d685ab1729115e4c28469055645e4240416782ce16b42d784571715059e35382ab0e6a1cc439985af0b5611a422d8167257e158458881a3035a11742e586df0a322f5c60989f90b1639b427084df199e205c70746df8b960aac39886a702ce15840d687330b5e16ac28c8bf48b970aac23487310d4e059c2d4c5610346173222ec4690b9a16bc2d584bf184e2fd44fc8b190b1e0d941b78de682cf1aa42b3845d0b2a13f42cc86b50e461cac0cf819b0b5e16ac6138bf513f22c64612836522ea22543ca816902ce10d40518d831b922acc174828f19dd117615593370eba1afa22dc45f1cca438222bc2ab0d4e1ccc8b242ab88d2117438c82ab0d4e1a8c22b845b0dbe146222dc6a70b52267c47e445785561a9c38c85a908d223f422b8bf8855711a438c845b1156117415585a90b56172c48884bd17f20efc45648ab871e0e341c594608b971b84a3c94750e1217cc20b90e1037623843a7445b88b61c6422e82ab0b5a16ac2348c1709e6172c5fc445b8e3211742d685a90b56116c48b88ab12260f2422b88fd091d244e38c846912261a9c5fc491388d216b422e85ab08b6246448b87190dc211940da88ab2626123a455c45d0b5616b422d891712321c6423488ab28ce117c35386e0915716ac22d845d0b5a1c642e5c3bf183d116e38c845d055616ac234845b24c6495c35384bd0a1e24442e588ab21c1172e33d89c688b71c6422e82ab0b5216ac2e581af0376116c8f388ab0e761b5c2b084bd1222123a2e5c71908ba16ac23485cb12261cf43528465077e22b424749138b521c6448a84690b96117415585ab091e244c48849158d4e15840d681b128b2479a489c7190b5212f42b081ad036251648f3871908d211941df85cb082e0e3422e85ab115a17ca38cc45d0b5e16ac613845d0b5e16ac6158719055611742d585af182616b460e8469187227e448a89130cee1ddc0a6913d0d7218b434d513d8e1217cc20b8562987311a433b871908ba16ac2d78913122a056c61c913d237a4b2c35c83710d3618b49f152cb8b5e16ac6f3858f17e946f62d585af08ba16b460e867702b630e438c8913122a4744898841723821ae238cc2ab08ba16ac2d78c130b5a30742cc8c2713f21c6489ec36516311c6622e82ab0b5616bc60985ad183a16644fc8bf5184e159c395819f0e4e1c6444a87952596266261cc5af0b5627e461385ad183a16a435191e7163244c41b2836f187130aea2f8bf4940b136c35f42ab88ba16bc15585ab1719055e0ab8711069d117623492c8855711a415581a7036a117450290dd0b5a16ac4ce8c2b227a51a45e8513d8d9e44f2502c45d055606d426d85ad0b561b7450291bd17a2484489e4a19943210028dec45d28de281615581a71409117615581a708d24374155845d11561b3c0dd85a923ce464626d86ba97af39dc21984371c1246f46414bd3976225f42448bd691c31cec2878e64915706ec0da85a908d21d3c455838b07920efc2d588ad0e1122ae28e855708bd117615581b50e86117428d45cb8cfe0f2423242ab8556172c3a18abd0e86501c45586e08b970aac2d4846921c2119447e83c90b952366a20943e915716b42d584692592245a2e5c38d0ca62f4a247c38d28a50aae26d85a90b5611a445590e108ca0e3420b83bf07920e9424788fd0be646440ec82ab11c2355c69485cb053223622e5c5cb0a961e5c35b48e18726238247ed1e70d4e51fa247c46908ca0f241df90e1082e0e342d485ab11fa123c2f9947b28ff1a8c0db8518891f16ac24789071213073491c48fd871a1a9c2a585f30b96241a455c6770f01123e48488fd091e22aaa3ec4c90a3151ee384874f21c21b4c20b85f2a8e747e4a3951798e6a1ccc8bc54798bca179c1e49474a54f05440164a538e4617ca20dc4bd14a64a9c28b873b0dae06b409685f308361592a3bd2ef28e551d6370845f08ca105c0da93130be551cea398e0907ae38aaa39c3dd07c637c2a38c75d0c721d3c00c8708a8d7181c90546df835a06d436f85649ccb06bc22c8564983f) (q (ReplayFast.packedGroup 6 0x1fc96f8d9907021dd40e8824d198e03843b1805900a60b343268dd1085e457c43c88a30186104c98d839d1a2e0cc414d8477089248ac45642cd8f3635a413b87751c82194c331868704424d8a13ccd0525be366401d85f906f60dfc6ef82e5158e0a0413c81eb0f561dec3c582cd1ad24c5c32a826b1c82005403e80231ba210bc26d81fb015a331c0ad8118859b0b9414081eb0f461f1c434807f065e09543dd915f0bbe399c72082cd0d4e13cc2a580df09ad2b1e68292df1b32377c01d85f907220dfc64081f91a8635a419782750f76399c562c6a709f61af213cce751a0a4b7c6cc82e5007617e43a081b1050210e40f5940919421eac7338cc70ef6287c13c8563263235a255ec6950cc52ace1bd9378953b152c50f4a7fa6de07e253cc37b06dd29d62f2864494e701548f34a158b6e489a4e3c4fd075526f601f94268f23008c00e82dd05ae44642f290fd07a20f4c1fa90e88ddb121c3c8419d86b60672131c263011a1bb24dbc6d10df926ce074940a935f17dc0f2499f933e45f47c7499f885610d47be49238c6a17ca0fec1fd188524662f68668922b1cec28e46858d0a3acc75b84271d691a16342901d0856406a342c4350d09244e195813c9223408481b84e71e2d23862f686628bd717ac33147b9a1fa43223b5c37f0ec219e43a743258c721d7419286fc89f31b4418742c9a462062a129c37d06fe29cc1628a7484970b9c0af89b683ff11348fc41fb8062057c05640a586fe02940fd89a71aaa0b241388a7883f702940fd828505223554164931f18ca0d543ba837b035206c41be837f065e2b1417b8da9047e453c657818b02be26ca0fdc0a506f60dfc67681ff05921954145826b18ca092c0fd82e5263d07ee676803300461dd4110826d03c61e8c9a78d8102720dfc1bd82c9262e37d4040838506aa1dd40e881a906fa32bc8cc815f01c21d8c0fd89bc849707fc67680a51b520bac1bd837f059219541358023269e4ddc6c041ff99da02941bd837f03fe355432a828b04d6319412581391b520bac560424b86aa06a41bf8caf2332057c4da41ff99da0dec1bf92df1b020cbc1728abe814b371c3cd82c91aaa0dfc05281ff163a33b41378a7883ff1e6c1648d550eea1d2c0dd826d05260a3c6328ced09f24d3401982211bea1dac43c80590f7221a46f790d90f4647e430383f7216e43842ea934503fe4c7c37d82f71b5102966e3879b059235543ba8e13049609b4149828f18ca33b49a68033222e1dac3d187ab00b221a43bd8def10f2094c6fa864918ca4d341bd81bb03620dbc0ad80a501b637ec1fa844d094210742cb8bc68f3b1134210424b8496371a3cdc289134d13e698c809919da4d6c019934d0eea0dfc16482210ed601646f791f909f211346d48dfb0486036c493476b9aaa1dd4164822111c113e698c82c90eea0df41bf8ac705ee4c7a268c03f186a05c4880434782460df43a78313068e1e72258c67115390e0e4ef8bf10b0e2fba0e9c1d309f20ec434487490e6e11a434d84b10706343c02081bd017e08dc6a482a909a2350c6b88299056229fa268c7370706343c0de8749046e0aa40e984f907621a24234869b0962322c06d82b1129112c61c18d0f09f234dc9ae83b103a611a43a48737035606cc34d868905220a3c645818d1bd2036c0af89228507013c1d441d39cbe4f1c70884f907621e6c72f8283278e38441c18d0f09f24d7401c83b10bea0e7c0e987f300aa4f1c7088749037a16d42dc81f7096201f420f8e4b085e020c645924f1ae10a0e1c18d0f09f24d749e38e1109b6139c26841d39cbe4f1c70884f9076217d41c18d0f26ba00e41ce87f32746392c3b58c8b050635c404181d285070e0c6878283008d1dae9e38e1109f20ec42fa83831a1e4d7401c839d0fe64e8c72580410102074c6b884b11a9208dc14280be89634f1c70883831a1e13e49ae803912220e040e887630962016471941d3a78e38441c18d0f09f24d7401c89110702074c3b184b11c66016402a44f9870620b468744d189a239ba1ddc6950cd50e0e48a83b10bee2c3c1c183d5077613e43448e5e89f31dac1fd8e1087070e0c3b590ef1c210eee3b58e1112260644312886710de1d943d690b7000200dc6688b7709f238cc73783bb0a1239e248ac76b1c2228541c1476b8bf200ec1c189130b6a16e43b583b1161e064485b87ab0f4a1e2c3b3879b073a189434390f52286397c2138e4a8ed716cc2dc876b07fe12823b5c5b9070616d43b591431c951dae48c8e5f0b7247e471985f90076244c213843f073a4d4c3f987fd043e1d943d68da31ce635240308609045a370c09c8c7b122a33421c1cc8b0066244c1c18b0f135e0ffc72f876b1c2210d42fc899f07aa0e7c3fe877d01b602a498d80811ae24f0472549af8ed613c470885b30b72397c48c93f08ed70e0c96e8b0e870726bc4e38e1116ee38cc2db85b9070617dc1d883f919220ff472f8e6f1cf210fc1ee850917750e0e6458081138e38440198913039e42dc3d58b771c660e0c55989110ed6016402a8d49047a2b82559ccd10022140c69149c7991600cc48985f9216e1eac3c5899f1ba226be9d18e4a933f136c4d7498585322432489c91304f638346f449198b72397c61783d7076247e4719491585d2367a489c26f1ae1244607180e11b3e4ef4737490d80fe) (ReplayFast.packedGroup 6 0x2a67068f5c8007036c01a8063071609fc05482bb000601f40408f5d02ca057c69181db0caa3e8c77b8c4d007e36547cf802d0a7a03bc6b18f62801b0ad468783f707e235241ea8f4f0bea0e643f987fd0fea21a43ff877d104e0dc479f800d04da09c479c84138caa19a2006cf3f07ee3d3c1fa8fc30d120fc46a483d5001a3ce414d8e8f006a036c0548493010210f40768d228537076c031838b007a02241458c49005900361fb8f4f046630e4006877507e235241fa8fc30f0a0f54031838b048e0aec747803d05360acc43c813b0266348c998845925fe46c40df88d702a90a6e7a78689001a124c24a843d0b7616f49988f4d1a46020c43c864d22be104c14b832d065e14f479d85a30d5205d40bf82dd0536008c06c437187aa0fdc1f88d491a1e0ad47a785f507321fd441387fd0efa1fcc43483f51f861a243c28e0d1e72309c4668f4f0d120a4c9c68d2310f2457c159832d092a0dc42de81891e99309e031826d057209cc24984951d1e10f42dd85bd007a4e347a68189268619a40b985a307a619448f948cd9d1e0aee01a8d98856b343c1fb83f11a920fd47e1878507aa018c1c5822f0442008469687f5104e233415a8fa503b6309c13682bb057209f413d84951d463ed42de803d01123f2401681890179309e1fb83d510ea309c7068fb4984f0bc409c8efa929b195461342b59a5a1fd441387fd0efa1fcc4348221045e00ec13788751b323a8c9988d2310f2457c15a82b3065a12542de8fc9129a4df47da494d85e20cbc77d86c31f51233668783d507ee0fc46a48d2d0ffa1df43f987ff044208bc01d83f51f86018c1c5843d129a35548738d331a4636047d2826f10ea366475186df03ba23347d4829305ca3ed26ccc0db263536061fb83d500c60e2c0ed8d43012a3a8c94b802d04fa0a2401f88751f6a0bc477d4d3391463e946a18ea304fa34ca6aac43d01ae11640688d54929b10f468783d507ee0fc46a48d2d0ffa1e343f987ff044208bc010803b07ea3f0c06f8023129a035c22c81391a463bec451810905e23e947da8289252d2536011843d1a5a1ff43be87f30ffe0884117803b21ce25346aacd2311463e946a192971d4609b4699c0db010202a24a6cd2d0fea209c0108221045e34cc75180db09260ad44a64d339a8604e47d28efb04de21d4178938d1f69343e1fb83f11a920fd47e183d500c60e2c21a8433084e34cc69185b908b2194c68785f9007608bc1108021073e3f243ba8ea30fe64b8401e808b227620a47e2853d0aa6358c7d481dd005a03cc09d81be9a1f0fdc1fa8fc307e235242138d230ca634cc22c8433086a343c973808b227636047a78f4d0466154c61c803d1aaa02da6c0c3f707ea3f0c1f88d49084e348c3298d0f227634cc22c843525ce10cc113822918723e8c2a98d5525e935c677b8d6985ce3d8a6aac5b902fe47326a4cd491e8208a47c34d49845e08847dd4d339f8610d42138d232662343c11782211d45348e691822f04423efa691cf9504523d12587c5e9161d343e7e184351d1e34161148ea092db25ac293896690f721ec4b68ada94a70e2c1e28a5299db0afc5b8496d856625b2668c47114b1331e21a80db125d32be8858fae99030e2c1e281291901328604290e0817f08dc05f4c8b8cf20e2c87682a5036a452432a8c818a3213342f94c3980423cf41148f6c804308bc0104c33987230ca632c679015530e6213842f1dc130ce84684351db507ee13f81fa98571ccc3a1869a984f37b4132808d0551106620c90e0911b22bc69682bb111927f62fc89fc983f271486491b1221e46b25fcc233045a3e825ebcbd714212f8633b942495cf1d7c36786fc90171b3c28c4475818e149423a927b1f6509a632a828b04d1187618d8ae68917122c9e288551016122c30e4bd7857e254a5e9c37f039a1f842e68553012622b25e3c12324cd2de68da810696531b6c9f04b118e1e0d4a587c25b11351f9e1ad82c524ee1f9c9014af98bfe08aa3dcc7b923591de6279877895c3486c88b4ac7837e04ec1874ab3884622b46ce49bf8cb615442114985889a4cb2456cd952362107a3fdc08f08a2107a3e2c55116511eee10d917b00ca43923d3d16b10dd1de6353854b09ad112636891b687034cd49c1433186ca1c7a0b4c14106be05a2166c57b24c10a6e9df92df2511058e3fd86b8818713f435f405382c6377c02980a50186341414794048187014c05281631bbe1dd41bd81a903620db41b782930442320401980c300b238a461992fd09fa06320e8c18f1a3e062a0b1c1d1198e0d5402980a506f606a40d881631a3e32040c5827982be092a0b1c1d1198e0d541bd81a9036239d40c78163049726e456889be83a3014c40b80a4815b02040b284310159030e13687750f3626146b4405380a64b7c6cc405380a607446ef93411ad20cbc06141d186f634ca061c1d1198e030c04c837b035206c46ef818b0495074602993411ad21dd41bd837f1a7e49d46ef8d99065e0a6456440c380a6346c6404053872209e40298c81156607e2029c2790f3635a468292df1b3200ec3ba837b04ee014c174836f198e056c0c38e75049210e43bc405384f21e6c6b48d0504ee00ec2fc81eb0f561dec0298e750872345c0ad8a7880a7341413c879b1ad209dc2fc803b03d61e9c3e287ab0f161dec3d187ff10d2)))) (q (q (ReplayFast.packedGroup 6 0x1a6a1a3c8c300062df4012806300f60104021803f007a00544e293a9075a07343b089190c0e183c34d849b14724e5ca0c8751024a173c09e8567068e1f841bd8775014a07e49a383550896249c48d892905321742225ca23145228ac27f809f085e22544d2882508950d1e1a3832a91872df4031800300f6010401f803d002a0724460934b06aa28e4497818d029a230c462c761238d230e4618937126a15b446248c39466230c2b68a30925f2df4031800300f6005c2b388c5146624960e480250b36165c3b089190bca181c26b869b09364e5c3079164923348e48a548c59256230e0e38a230e06289c298927091830dac8d748bf88aa506245ec6070c8922ee30786db241522de880818c87d71d6c30d853107d5206e4d58e3914491ee6298861f07d5193e8b2920a8a1b15ac2c2857d13e112de3af8e7d0df9118e2c381c523bd11163af86fc8807183c367920a878b014c1f380a48043008452d8c38853f0a7c1108d04853f3a8c1178e8e853710e42178e46804b19dc9f6400385360fd414f8003004a0fdc3ae869b00c62f8433a864f071622e47e385f285370a7c0018d0f117247240318077258e0a6a1e0c38b078a4d4440542d38ab206fa08dc64f0ca21d3a012c07705a60a7c0018a35004a0a7c0018a37078224ac14f800307ea0fc4231811b24d619e4968925f27be12dc51488f7077f149c517411b8cc20a7c00183f507e20fdc03183ad077e2f8434d87370e7228e451484870b06100c5158a090eb2071c24385c310aa20d41d680c5145e433c3628527013e23dc28689a9217a116408d91108807071c06387590b06170ca2188510ce2207450584450a4e100c47b43bf8eb2071c1d683bf27be12dc45e88bb116e230c0638671118912de1df83c50cc2500c1c58a5327c61b4c8b284c92742167425b8a4d14ae4aec52f44b78a5a23dc84d857f14a9118ea018a3287830a7c1fa83f707160af434d8733055a4d0c48c8c8b24dd058e49b893108c624ba012c29f007a000c031838b117200949188087016d009614f8003096e1ee41fb83f5103622e445f869b0e721cdc1498063007a0fc41c58025078202148808162878302dc904818e804b0a7c001828b22560fdc1fa88b90d361ce439b873100c600f4a01838b11820f0401280b7030a00b486593e3037e1164267859d11df1aa488d4025807a008c0128ca09183018c01e838b2662230408f8125121e0f4c2b285e70b4602c401648c1a8364fca45fc4b707ee0fd440d869b0e6200f4a0183f1034604d40e480b70116058c2d185a709e6159240dc29f096e1ee4145912b00c600f4a01800307ea0fc439e8be10cee4cc440d81a3026a07248f985a302c5206e09286770e961d24a01881b283602dc61d8175029a23bc45e88bb257622fa3dcc03d053e268c15644b7807a0b4c14f80030716230425b82bd124a312493744b7853e000c1698063007a0a2c5be88c105350b4e343829f0006018c1c587b924d6472445c82d3096e096403b802d1b3246cc1e944b780c649ac1c582a3054a033ca128d9900ee00b2169c32b05a5118e95d893485a71a1c14f87b9239209b4935800307e20fdc1ea846321420b4c34484b72182408c2628f6c8f731a1c68747918bf2309a231c687053e000c1fa83f107ee0f5485082d32182118a25bc48908de24c2231cf67203a40d42fb8a05184d0b4e5eb8afc853f1e44031861322a6271498181d907ea0e2c03b8bc7005a0a7c09d82d3053a12da169c2d321920a7c193813b0716018c3c881d900ee00b43099153138a4c0c8d887b9235a03d498384cd27c64ce2169d0c9053e0c9c09d838b00c61e440ec8077005a184c5e39153138a4c0c8e482d32362470c3dc91ad260e1afa169c29d245e37b214fc613178e018c8a990c9138a07641fa82d3183e443c187829f08c61b5424742d38716018c0ec8613138a2f1c3c88077005a432407782d3027a069c6cf47918c26018c5e389c5019e008c8a990c926060fd46d190e504c20254048879105ba118c0df813b221d368e1c581d9138a45bc4e286830d4e1ee23c8c6d5019e098404a80910f222b1a6cfd16f0be619548724d9d9eea09f476044b7896e03d45598d63a1d21ee233ed26b0cfa358a676c96119da28a26cccb2901f703ec87e4d81898214126b1c0ed05493286031838b005a1b7c6504d558ebe476a699cf831f3a139c77a4d0f938a000c5be4c818d4e135a20cc0d10831309e01d92d3073d2e8e2488e3894d329a451b4ad383922cfc09e4a6997460afc4b7494f834e04f246bc2bf145923361b28b488f6f14b428f8a68892b1cf41524371886a00d41ce42bb90821f52001c3f107ee000c9da87851a92137c27482bb045208847cf890f1f450aee15a822f1f8a243c7e442b59e92243c7a64003843e4284001429b87160a948d882a3161e1d0ca128c81235502a63ae83c6801b2b4c15989648007087c1fa83f70f0a3f0c68782b5001a08a4001829b1eba0a6415d829301520ae41b8803d22423e8c9b985bd129d0dc6152867923910aee00682b504520fdc3c282271872000c14d8f5d0532343c1f88d4907aa3de456791b102724cc477b8d230fe21edc25c40a98e520a9453e4003801a08a41fb82b507ea3f0c1f88d491a1e3a841ea803507361fcc41487fd0efa000c7bc8371057602a21b8c22904e6) (ReplayFast.packedGroup 6 0x111c3c78ed9093a1094471478f804e006c46280b6888f026404f80a11162231c0e5927882d305a447d442587120e2c1c68ed31d921a541ed8ede82d3111c2c688f11152216447388e50bd6009c00d838d0e06231445880b70386027c2c7835f02d23b743c784050fc6109493688ec888f163447888a910b2239c47285eb07120e2c1c6838f11f6111c0e188b111b2166ca0188ed11d2238c20287258726418c1d78c3d11d5111e2b3885911ce11c406384471162027c38dc79302d1111e381856710b2239c23880c711b223b42028d6d108620fc411888b088e1c9438a4169813e05a22c6c58d0ace22a442c88e711ca11c40e388fb0eaa170c4298871071e0e3449488ed23ea237c381871b06b62372494c58d0ace22a40e3885911ce239423888fb0eaa4af43808925a8a2214a2c6c8a910b2239c47285eb052e009c1c4801b071a249449480b9016e1634476856b080a41c413686870d2a0a4484b8f930bea08bc01d87c29253216447384710d0e0a5c1c68695125223b42b584051dba425c04f80a1058222c44638f93051e0a1485d91c292530e341c791f50b1a49b446f88b1035e470c47d824708fd249645488e508e2009c00d838d257623b42c688b1016e4f6a48dc1010dd50be647688dd06ca0be248cc2570529244e04f90ce91b3165c2c648598d06216245ec8df0e0247d4476485987160e3406b84668f3b09048a7460d8cee117a2e8c76110b116360a6926c87d7035c87141c1864e472a0acd0c924d500660e492a2800705649a180190006070401292d107d5122e934910e87d722fc8a5926b219204bc45d80d70716122c28c416382c63e7c1198f6882c708bc116903a82b30704001801902c623648e18613004a4b441c593e3117e096c86488bb07d604bc8f4932d06fe018c0ac90e128fa2aca0acc06300f600fc00b828b09361a5c0ac444b8b1a27920acc8bb27520a242e88a870b3a18340c9815882c7070400193a90032009445f88bd24d647e403183cf0f3a069c0da912b04ae112c03d8041008600fc01e860f019e06bc0b148c38a6214ac5c3429fa7fe2e7a0b1c7610e6244ac9358697051219f40c591f306ea0a7c51b8163118628a45138a330a6223da461d29518c50a7e6a4829f12361e12225c60f06fe112c3a784a122b2173c2a68518917f475c9359396917b018c012837f2752100c3ae874f282e049445e88d901ae44ac1e7825725d24a348ac48bda1da47a446190c88383006400181c10c8e181c8fc920b24d6035c3419189239247a446143eb802a46520e0c00300320dfc9d48063038249ac3ce9397079e29940d781a7036a178c2f2860f054a471400b803f2392095c16e8b2907d616a44898919251a1af21f5c9130df204f20e0c003117a07041f5460d825e2b1c88c851887d7018c001807b007e00f400b801523ae432409788bb00324cb48d8860d11b20dfc9d483ad07d607343f0813d0a320c9c8e491e9117e43a449281591252171c2cd882492530a240c94925a4a61afa45fc44d17a50fae8e491e9117e0fac461d417223246a245fc9c912a10fae5198a69146a24ac0e383eb144d22f602091948f3b49ac53282a886eb0dd42d3448b8d4e367a1c0c55502b1070624581c100060e048eb90c91176006499691b10c2607648e4879d1709122e001838123ae432409788bb0a32006499691b111b207641bf93a900c60e2c24581bf012226f409e83271409122e09d91c923da095c88c41c180060eb415f88bd117e07040e6896b12be14ac24548bf917a136c001838123ae432409788bb0a32006499691b111b207641bf93a900c60e2c0df8091137a04f419386be917b0afc001838123ae432445d8019265a46c430981d9239225943cec25b150d0e0600c837f00064ea4031926b14ca0aa40d781a7238a00f40218785053e3524251891a868f3de41148f3e80330d1c00c887a85a711346ed4019800627141a3806300f601044618021026604ec3c280431a9200941c0803f007a00649d482ad12521e74201875d0e9e1a6c32888bd117e479c35e82d312311e7600189c500c601ec01e8041068e230c0218d490f0a0ab414f8017002a1e7448dc91b1f851e76010813b0f0a198434b89250f3a348c2178960924b0acc56e8acf159a14c404f8ad9136a24942e74929853e0a5448d8fc325e6348c2178927959e0acc4b0491b87c6036c21a897291870e040018607004a00649d4838b0c8a1a4c20190ff28e2046c94f891887030d1c031800300f60104021803f00320e2c3ba80a5055a21ec11482211a22324c3038053241613b4006872327c50d1e001834716fa00943ae82ad0806018c03d8041007a005400c93a907161984461934726960a543a7870b06920e02461c0031472018c03d8041008600fc01e8355123606c40d4837b014a07e45118cc70e060dbc461818c9237000c1a38b7d004a1d749d484030e9e1bfc1aa82ad0cc2018c03d803f007a006445e836f039224640a685d1031a181c84388c292334564389920b0d5e505a461c00316fa28e4031807b002e159c4928a3323be071c49548bd8eba1d3c330838b0e160d0c1c0d33507021a6c09d8133117e06fa1a3ca37068e0ab2412d27f09ad0d1e00188c3068e28cc4958a29144e121c3ac8a091352031404f93648ba300941c5920b27c61c2450a444b917a)) (q (ReplayFast.packedGroup 6 0xabc4d048458b6e16e41e984e580264daa26cc567035606cc6a6818f0d2a10242f185ed0bd2307c3298ae30caa358461083b10b6e16d462484d91c7e13944228d6da78e37e2422c03903c21ff43d6884522ba33ea5edc5b30b6a43bc6fc83db17a215dc5ed4d4d8bc617b42f48c1f0ca61a5457186551ac202ec610c5670b6606ac0d985b518e6004413980ff02c2063495489b095c71a542d985b908622b8c62984a107da31b46428c21192231fa610c5b30b6e16d46104ae3a78e2b8a610c53f0a1230842c18c1c95c710b432a8d59037a470c34a85e30bd217b460f85b30b6e16d462484d91c0a14fc02a829915c6160c57246cb8d9a1b2c60f4d23828616b406390f30e35345e048813b2399343e06880d516f9341637d926899fb12f428b4c0f87b23b5a584c1b10352303a582cb071612147c58249ef80d627ba32fc6330be5099e61d818c812b025432f8266998f07dc8c2860900a932f606a802c99430d4c0df829d2371246e381891a9277166449d428781120a1a1f7c6530c0e0fbc1d48013002a0f442118c630e1243fc66c4c93809202e21a1c34306dd2f663a992808f6b16542e781a5251918ae304823d07fe190a314c62b0baa18a2305c60b17b102a6300805905320ef43da93568037006c0544ad380362b4a645c01b1b3d31de00d926e961f006c58749bd803626f2491c01b12451fde00d87f68dbf006c36f470980361c22631c01b28ad055600d81548593006c16443c780360f1a59ec01b167930ee00d92309873006c8e04b3f80362cfa619c01b2199309e00d9334983f006c9f14899803622625ebc01b24651b8600d86e097a7006c6eb4bc7803642aa5c3c01b1ec12e1600d920896fb006c9484b29803645ba56ec01b253d2b1e00d924694e7006c8a84a698036467a44dc01b1135065600d819494cb006c865412d803604b2016c01b005917ce00d85f292c7258c1378ea892c73d641398e9a915b03b4456896324b51abe357854d09b1297e00d86f10cba1fda52dc73321b9295e01a839a94ab1b3c9c14a538e7a1a6a2e9c1b10ba51c6e2bb871a912f1b1c44b49818eea29ca486c42f289d23f62db88fc849300ec12448bd93024fc23b5c525117919ee0a7890c85f300ec17c44cf8bee50d220cc5b30ed505460a884ce874f19ec20c404f809e0e9a526c167197928d60b38dfc9463059c7314a0b82ce3972504c1671b2128160b38cfc93e3059c63b49b582ce38ea4d4c1671ca526960b38e209347059c72b498380360a5c46991aa8f631d548ab427584ea1ec2467c58b119d25ce31c93fa92cb1d8496449518ec244ca453c8a712a20ca44b2495192a225962f886b892a317b49c586390cc522e60a6859923a5229e46988a7117124ee0a681c9250524d601a8d16914f0acc453491b8282246a499c12517cd24c629693d285c73d7c7b382e31de124be1fa851a91a7234c0ec81db22562382494ce9504e63d4a489c26f04fa3a92390c72109be13847864721a06e3c54276901e8e3f13cc9fc471d8e3e1c8438e490d859e0d4a47dc93b1266149c49b48f78c1208f48c348f38116444a478c68f0d2e479a476d1a3130523ae2ff85f7044a189a474c491090a250a473c6cd0c291da601c80e30ed20e7a472c01b0e161c3c99a48e38cee2bd246fc35f160107160e281c312d523760e28585090e244a46cc87b16f9235e2d3855e91ab006c0da80d101aa26f409e48c9970a235c4b248c780361ad47b048bd8ce223223eec7dd0f4922c6368831091531b1c18c90d4912f187c18d920e90b706d4233440d881a1d8a42cc1c90316210e0d6813c8f930a3c33443e987d241a23c9c3af14951e3e0e481c08e4b138427690468e37101442d45ef810209dc32682548bd709bc13e8eaa8ba706cc3a7458d845a089c7a5451d8bf24dc20f8c2f713661f2486c81f08977052c1a544ada09e0f6c82f4447a1060f5c1f29088884b16bc2d684ba871f17e49dd438d986623dc837842b1d990e2e2178ee6871300cc48643258da20c9217cc5f9216d080e891839e83e31804101401b803623ea066c1c7219d006e21288f30036033423490c707160e3430640cd91ca033400d88f10b061d540f885c2819b006c47885830eaa033449241f1838e22a200dc01b1162236447681cb11ca07c42cd88e90bd6111c47384050ba60e220f8c01b116223142f540cd871a0e3c38188bc803722a41c7838d03e217ac22388e7095a47d446f801b11aa0334472858f0386027c238871a83e323942c7838d071e23c43aa81c51152027c24388970b86237c42991f503e20be2256c8ed11ca163c00d88d5080a216c42188231aee11c4454444787160e3433b849b08bd109600d90ac87132394473838907160e341c7872511c50c1e1ff84a682d30c1c10d402b8e621572013d1ef1a99006e00d86790bd5006e42c88e7115217bc015801b071a0e3c2f588e508e21634478816911be47d44768405004e111c04f80a11162231c0e584c306d6052c12b88c10e760d2c1528295261e437c90382da804f216447385eb0b1a23c40b488df084a23941c7838d23ea23b420288a908e2009c1c4801b071602e405b91e90b36130c0da88e90e76147447584ad20da422c1c9849d11c5111e1c4838b071a3b647698ec9093a238c1ec8eda884b23941c7838d23ea23b420288a908e2) (q (ReplayFast.packedGroup 6 0x15411285f7032216849858255018613f45bb86dd0d7a189c35488671b2e366c42287650e7d0bce04181d307aa1e2c27e83a4836703241d8839103660f549cc83e70add06ce0648055076208940c481df0882020c0e9930b036639ac27382f30f2106ce1c880c900aa0ec411285f70322110401b8407073e1e443fa876711d6189436e868724d2062411d825518ae09dc3328d4e8193110401b823b0106074c2d08541261609542dc86fb22e2341406186b909b6365c6cd886d01921a742fc824323f229d40d983d526d106260c4823a888308ec04181d30b42150412a84091a0a329211dca57047620cc04181d317e2110417886a914e21af427e8dca97e3020c0e993cf081129c652b803b047601541d882250bee064457182551afe37745388de324d2139c1f386dd249a0e7a52bc23b0762064402a883315c6095404181d319c6340c52b8d0909c22fc427e8cf100720f9c3a6c5f5073e1fd43b392690dba1d325f8c83304aa2fb667186a90d7908ee2a0883304763414220423b8106074c5f684fd0a02136c2dc91f90a8220cc5718255192e332c65b8cc5194a32cc1ec803b0bf20e7c3f987650e7e08ec64e4bed8a821bec41982552526110409c8ca48767020c0e984fd1c1508ee11d860907652f6e11d935e95c7020c98581d2906739f42a0c1b9035604f441982551af61aa4041854103a50956419825505ce0b945718ce715cb20b49ae4ae39cfa04e464b4a578106074c2d985b526ba10240088501276e311a12ac2c310662b8c12a8da71cfa110212acae3274a2b8c17482c30106074c52b83b11cfa4c2c02a82551a0613844378cf70106074c9858d0309c206442db85b921f6335c9cb8cf10bca0f5401c85f5073e1ae43fa86dd0ece189c10f800290df0f84437464b8106192c0e94a57905a0ba4161808303a616e498591710df6095468184db09fa1ae46788189188e090c8fc8a7519ee0f541ff81a119fe20bc21a87f914ad062604181d30b6616d40c485a295c720cc04181d314e22b8c654840917b6325c98591710df6332c66284db09fa1ae4659803b0bf20b0c2dc824323f229d442283d515c92f6e416840895cb460c0d04ae3810616840e94a71995a20cc09c8da68adb16cc2db856d11da1ede3db8a70906720cc4168315037220cc69b8ae482bb340c284815c90670c543a281b915c60c3c354808303a606ac41986bc95c70c540dc81ab15c604f2572c1ab02792b8e18a808303a642fc2d0933319c60b7c6754ab99b5a06e43a2830f1b0a23dc61b89b29343340c8848c9692030bdc17089b290df142439f930925d521b66c282e919652176604802c908b32dc1748d868f174e642db85b9272e37ca3a6c2290c4d1cfe28491288ccb195414486648bdb37e49e08d588bc316dc2da8d8d275e38fa2e0c7ad05f1161e9d891fb0a3915ee36e92c0874317d401c83a08adf4ea4716456d8b6616dc4768a6289b3004463f4385806e2172183c52918250bce642827d1a1106ce6cb85091b0d020e17984d90106159c0d581b30b6a0b1c941838485e70bcc18383850ace06cc94344d98b66020c5b7430781060c1c2d98b6e860f16d4041830705e61364335856d00f21d2439b85b30b7222f425091e51b7515b617985670366474c2b6803d26d601ea2b6c5670366474c08a85b50cd61d2439b85b71892240496e83fb0d3515ae00e807a89b3020c26c856b0ad22da22b5c5b516d9136618a81b9035648a224fd3a702790e1604185b30b6a0c1c5fb8bff0ae62fba183c3070afe15a45fd430797e215b45f642f3810616cc2da82c717fe2fdc2bd89e4858f0abc4f3856d13c50abe2b7858717f509566cd82e91a1107960f285810b8107964f1856913bd020e2d985b901064e8c12a81e5055e37e421983071c790abe96e825483cb020c2d985b9085210c421682af093e0792157c42d0852095496e83ff1bfd09569d1808304aa10a421682af21ea37fa157d3a304aa10a404182af058e2ddc71142c78b6616e416342afa746095404185b30b720abc163c3fb093d0abe218842918f243bc85283d509b6396402a82f31922395429f80e30a1231bc8944255810609546fc843321ea38f212ac0830b6616e412a849f1c7a43bc21b8c7284ab0ec412a83fb0d1238f212ac0830b6616dc1fd83f1008638f470e8e450b7a0eac611850909ee38fa041c2550e921cdc34d80830b7216d4157841d1ada020c2dc85b5055e107412a85b3087231cc25083b10bea16e42da841d03221a1c1ea8d1b19f608bc01d862510da1e2c1cf84ef05e5095604185b90b6a0abc20e92dd1bf210cc34a8e3c83cb07946ff4083810610b421884290b6616e40f284a11bfd07962d985b921de128463c40838e9a1d2439f87370e8a136434a808307ea331c30a408389b21a542188083278e314a041c4d90d2a0ec40c888a707aa10b41c286871a360fec01e8cf1050e073c2fb822f1ab21894326808304de219c43787670bc221a43d6869d04aa079460f832d058e312416e8d8489b310b421487490e6e13646ff42af8e921cdc157856b085210c42168dff18f21364877456b8ca60abc71e843718e610cc6fc90ef0e921cdc26cc3fd0d350abe32a86530bc617a42f68c1f037a1a548e183b115c6358461088451c3a0abc26c8bdb01fe0f5417942af8b6a160c2b58ae51572) (ReplayFast.packedGroup 6 0x1fc04181d303660ec4204935d032230bc5ee83b319f60e643f98765039e016c21f83b502ba34220e7c07f031211a40d983b1185e00249ae83b307321fd43b3819108123424115813919cd06ce0c4807f0b7247e40d983d703a906ce2dc91f91ca200f4004818900fe013c3a481b311ee0e1417a81cf076633dc67d8c9704aa0e6421f87f30f8e1ffc4d988a319c6337c07780891679073e1c2823d0e9206f48a290e4836716e48fc81cf03660756a088cf6839f504466d41b39ca220b40c4807f076633ec1cc9123014d01360048c41009a311c4168d36809b00240c4807f009e020c2da85b90bf24e840268c7323f2109c63681ab8b0e164c9d883d7087e1fd441382f280134e8c00480e300fe139c0e781b900720624027808303a606ac21a842718e6504470b83b302b61e8495841ab809e01fc01c800901c6139c0dc937f0735002600493a303a900260f385b9039e47e40dc81890106074c9858e27087e06cc3f987650ffe00240d5823b1b2d00262ef85dd001106ce0f381b900fe00e41cd84db036508ee07085b9039e47e471381b90312013c3b287c7014e0b2c69e82f511ed075604181d503a5079e0c4807f0106074c21393a303ab4c2c71f41ab8eca16e40e791f9035606e40c485b70b6a0b0c9d78e27274217840538d3d00c22f6c6de822d105a340a004c41100120ee20e7c3b1070e06ae0dc807f0072020c0e985b30b6a073c0d583b10bea0e7c26d859c8357073c0d581b900fe00e40ea839b0fe2139c04181d3261639aa0eac1890b6616e41d9824103ce08ec31b81d48767062403f84270b6a16e49d08cfa83ab07540c485b30b6e16e447d93df19a108ee0c485b30b72215a0eac07f031210d40ea41cf847620b40e7423b8fea1d9c0dc818900fe0ec40c885f526b1073e3fe878d035601fc01c80ff009e020c0e9930b1a06139c4d041b980fe06242db85b9037106ae0c4807f0b6e16e40d581b987aa0f5c1f193971c5906ae04181d3009e01fc4fe84db273d06260c481b907aa06aa0dcc18900fe013c0dc8e5907fe0ec42fa8ae31cd6219404181d3199600449ae8c851a12061420641b9831206ae2788e58831306e411d81ab031214245718e54837306ac03f83d90106074c1d881b917ba073c20441b983720ecc03f83b10bea06ac0c4850907b20e44027808303a6340c01d840d02b60614204840716f1103603f804f0106074c2d985b50b3e02ec26d826d10e906e603f81ab07b2062428483b303720ec404181d3261601541128d0287670ec40d581890a1201fc1c8808303a64d7420381e10fea1d9c98580551cfa37046de41cf80fe0e4420380390bea013c04181d30b6616d42d1815b16f106ae03f83b307620f9c2fa805b0356073c1128cf726ba00e41cf87f50ece370473e8db283570ecc1d8805b00fe17d41f393a907ea06ac1128cff09264d72112c07f009e08944fe43b38b7247e4711823b8b720ffc2d984a0839f01fc04181d309be15020c4c3b3039e062411d840d07fe4e8c71e440d80fe0f6402785b7160d08ee1d8840d0812004409c84410dc608ea220cdb71ca23172206c07f0bea06441ec8391009e101c0f0919b261a1fca1d9c07f07b2013c2db8b0700f2255450d82bf163618dc1d88387845201521c2c061047a47720e7c04f0b6e16e458641b980fe0e4404181d309be101c98584d8835701fc04181d309be11020c4c189009e16dc5854189809e16dc2da8405162d04262f286428187149460a407f8106074c0dc85b3035616d4325807f18d2030c09e8501276d030e04181d32616192c702804f1cfa04e46788e0b1966038c203803727a243dc3d483850c96382c09c8cb3080e39f4678804f0106074c9858e0501c64f443c38829006e073c03f8c691ca237e41c385b70b7247e437d8df30a12068425a8d8525262c34061840c80ff020c0e9930b0c9638140c485011966038c01884db00fe0e1c02781b9035604f40848e7d0f0e43dc67888290f52073c3b180c3070b0ec402a8225109d030e02883b309b6020c0e9930b0c9638142dc91f91be6068402c80c28313020c0e9930b0c96381402781b90b6616dc3a285b91c160624659801123f237cc2848385252604e455c830f1b0a36b43e788f7100e20c469581a10e7e0bdc2958b36870b192c705808303a64c2c70285b923f237cc284804f0b6616dc37d8b19070a2c4c2958b04870b1d1487c83ff133637fa0c4c04f0c96382c20385b70106074c9858e050b7206248fc8df30a122c4a0c4c0ff0c96382c0dc85b30b6e06ac1d8805503120e14291813d00f239f42b6822519e10e163258e0b076206240c88055009e1cdc3a286dd0dfa0e1473e8cf080ff020403f85ec8a834c2c7134493809e020c0e9886508834c2c72a42f3911a0ae424941d5990a16d42dc842703a9095604181d31a062f7464b423b809e2bfa0d9c083273e074a064c5e50d75030e6c28bdb1a55013e2a0808303a64c2c22080c3009e192c0648d05076201540c888331a0633c427380390e99032612a80c303661502027c0c30106074c12a83d5019213f40278bec8193030c2a08255019206241d88d05036739f4671418987aa0f9c3c540c98186150473e8d08818706cc12a80c31b0a062463480c907620bcc02a82250bee064493486dd15c1030e11d808303a603241d881b305e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac615889c084f709ec15c8a33077e28da13dc96d12dd05fe0bf8175010509c613d87b704e120c651382b912bd209e0e487e084f71edc13d42d585aa17ca21fca65003109fe23384a484f709bc13d807306fe09b48d8891326623f5441390ef1fa220c4895932d1fa609fc69286951a420f5c21f8b5684ff1a1c8778fd100764cc47ea822f0bfa0f6c13f8427085a02ec7eb8fdb0942166c419c40d0d7920c613d826f1226209c8778fd100e646c413684a31a4220c4692886307ae47e47e9483187ca218a413c27b122601cc136923b04da01e48e44825855a18ec9dc44118472478a158c36716c909fe2fa911c84e324a4138827f1d2101ce158807304da104404c92e7100f48f43fac13b02660b1a208c2b100e609b43fa827104fe3a4462184108feb0ac4039826d19d23a5413984111ea51e2e09d813301051d8e03c82ac86e317d4925837085630ac43b1807285630ac43c5826f04f6350c4188fdc856309ec13e878b04da244c94b801507523af476282b12801104694b808d08211e2e03c87a08ec709b412182ac85630f9c3c540738f6e01cc41387f51ea609cc74a82b121de3dbc13693b928021a3434a8f73100e0f5c7b842b1904e1fd43d08f79048a01843b140738f420ac441387f50f423de412280730ec709b49dc87f5104e33a43d08763064a20947ba48279066209c3fa826f122643bc7e8826d2772500434686951a42201c1eb8fd29067209c3d082b18c760ac2418c26f122643bc7e8940107ce3f62413c26d0f424ee413787f5048a01847ee8d530ec60c941378fd9104b1b8c64c480d8eba4c8434d47f584e209ec3db8cdd0f420ac43fa8639048a0184192c6390eba459c1928cc704391fd63d082b104fe09c413d87b71d2209b415e87f50d2a18ec7ac90ef1eaa50041eb8f57100f00f48fc943701711fd63b18c9904e209ec3db8f5d0dc63d6a3f4c2c701711f3e136866a8f8f30e49c147b784da104a3d0c26d05591d8e3b1827b04e209fc7a88d431d251e2e9e48d9c8f1330ec041478781de00b23b1cf6504de09f47e68d431d611d3e27b92e8809f013c3fb40b5914e02d43a6ca650f1118160aa85608623048c45883110c0a18fa3a4c2b31581158e3a085628e8b14fc2eb85d9263a436c259473f825a145a39bc093011e0752378cf6b04423eba355c1cf05b51a8e496847b14791a761bd88e5014d192e0a9802c8c4b189417782e11e05189678982e91fd1182e17482ef1fd517b65008aa71542149c55145e182a6177e0a7802c88e711cc23b848d14b1144e28992448b6701140988135058e16cc05b816f0365176e4a59082824f049c07e45b986fa048c04145b798c64aba2dac69515a916ce45382c7008a2e1405b45a989d214d22d0c50f0a9a153c0538493148d164e0e68587824a04f22b7c5f9276101a60348065010515b6136923c80af17e402b454182de020a278c50125ed1366048808289a71adc26986a30d4a1a4434c80a689a72cbc35b44d1a1822842004c0091941124e00489ee8883002430544118012345a1f7c00907dd103600488f0881300243f44407801222da08dc00902350ee600488248033002400c43b380122b4a131c00904c50ec600485a8870f0024268431f8012134a179c00924f90b2e0048b3e858f0024a0d4281801249fa12ac00923cd08ee00490a6845700248e2422580124faa0f3c00918690756004910083a7002418f41cf801248820dfc009254503d600480f4837b002456341b98012488a0d9c009229906ae004888e832300243784189801244d20aec009220503ae00480ea814f00243a74083801206fa03fc7b714c5016e0e48a6d027901561598966809f002432c8a5e809b4aa416340118bca1aac189880d23c500260dc804f0b720024026801123f201fc0c48435006a16d49d0805b00aa33dc684825519f60e6c2848081087e1fcc3b287ff076a176c208405b80122b92027c5b90012013400891f900fe062421a8035009e17e402d8cb707ae0e743fe87ad04fa39ca02dc07f0312013421a804f00b609f42c9405b8106074c5ee807f0bf206240268435006a013c0dc839d0ffa1eb473982810b42378c26f8ddc809b002403f804d00b631049d58c8480b700240c4807f009e16e4728805b23f2029c65d8cb7084e0f5c21f815d115e34b43fe87f50f5a209c1798e7282bb00240c840a78106074c2da85b309b64eda02dc4db0012020c0e985b30b6a4edc2044055801201fc12a84df1a1101360c4846900fe013402d80a7076230bc1128054814f062403f85b923f2029c1eb83e31c59029e2dc91f90106074c728805b02ba2f7403f803b007a013c3a489fd25621fcc3e380a71c4e088469881d900c223dc1c282f5136606ac6c340a780b601fc01d92b10fe61f1c3b2808303a639440ae8bdd014e38fc0d98d350e7e39120d9c08303a62f747288e3f007a013c3a481d900c223dc1c282f5136636340d5c0ef10b9029e02d807f00764ac43f987ff0eca013c43a826d0106074c728815d030a00f40c48427087e029c45181ab21d634620d5c07f00b6013c43a826d1ca205743a481bd070a439404181d3030a4cf20aec07f0bf200240c4804f0b72102465d91f9084e06ac65b405b801201fc02d85f5076205740c8d411192d057604181d3030a020c70b81d280b73944004818908d2) (ReplayFast.packedGroup 6 0x16061c1857f0b02279a476c755124a170a387c70f22d223b247cc5830afa2e2247ad24304890cfe19f80a691e345cc54048a1a81e2a6a439c1d90e761b540d54825863a2a623e7c22119c90cf619e82d8883f024c20f46f1a7ea2a6a2c6c58d0de11dbe0a6876e8f5f13242ce476f8362174c0a5876e8ed721cc54c421783ee085c3b1c775198d1c3e83c91691d9d158e0d885628deb04dc4dc41fd83fa07e20a8c02d1bb605422edc9c708010d864cf83611d2d15d62138ede886f0b6c65f4429886e10a42198ec88a1b07945fb8bef0aea27920f2c50d03c913fe94084fe888f095435b43e98bb60fa4223906707be41fa1f4c8f907ba0fa230ec439086a396a2f5c3e307ce3982179c2f3262617ca28fc5f501ca0e6227cc3e32219134636b861488f304a43874361933e11e21a0c67911e90c3e1bd8082830743040c140eb94ca00b4075813c82e705cc1ee83e31ef50c0e7c48f7e84e7286c5078a07143a1dac50b426f948228fc28f8a428307134430e8afe826f0d841b189d0816b1944334407380e61f3a04ac6d5061d01ce04a868d0d26229c039826d016a060c137863b0c6e18bc09b8273238644ac0d781b501a647dc427830f0e764f0a09bc68d0f5e0cac09b820f05960dca15ec6d523d9060e05a80950d1a1a4c453807304da09bc31d862f04e6470c89581af01a647dc0c1827d836a253a139c0950d2602d41bf868d114e09bc317830284df02d404a868d0d26229c039826d04e609bc8e1912b036a034c30491a123ee213c37a84f884e702d404a8273047a44aa139c095114e18c432a85f3012a1a4c05a837f0d1a0952137c65512960dfc349899b03a6191205ac0b5012a09b415e89a7163a09f4137827318850af604a826d055a18e441280b50d261a5458e83410ec617ac96482bc8ec7441494b434184da025458e8825280202d434a87630bd6258c1f183408ec7025413682ad0c621a3434988a70607195412a85f283070c0c1b640b5812a1a3413680b524020ab205ac0950d1a229c039826d0306302445088f1027602d20c1c0730ec6060c9c74763812a090c04a863b0c721a540399225283a0af46a1868d04da02d458e9437117a1d8a3d7c1b50f5e0aa237ac75d0dea1a741b648fb807a01ea05ac03d016923c6561807514c9223e36a83129043143c053470f8982145a32fc70f0e16197a181cadd03120c0c1a9480795ba0d4a3d0c08b08cd1d8e4108fe48a171c2c387892281f703ec88742638c0e4c4a0c4c37b014e062428542618e8e06dc28d417d8e160d4a0b9cf8307ae3e2a04ac09504c21e8205cc88f04c50256136809500e61d8c13088f121de489401e8173271e02e49a1817d030602142dc8b09100e5132478c26d008e0252469ce7f085a3932289ce2f085a386215ed401193214c49fe409584da0af4289809511a61d8c1309401193214c49fe81cd24724d0c977914b11e10af628988d304c20ca4132c24500c224a204ac053114e234c3b1826100e609b428985eb012a099494b88a30caa0234a0089b3057a285447d90e1272e4cb43f0813b04892856130876311a6500434b92ef014e23c445d844100d6513409d808293670ca43e34929848a4e0c3a3832491db109c76e427d99ba09f462744ff973613fc5a042658cba0992469c26d04c24ee23b7c11b0e251d8e13682610ec519ce33987f686831dbc137827d1d4d09961a0826490631cc452947b784aa1ae22b6c49307a101fe476807e84f701a410a423b998e08ea130c26113661edc895827b081619e415c807b007a0434001883084f709844d9867912521edc8e180cf2256000c14b88d300e609b40f7856d142a08441b68a3d00ee2cf433d873b245a09ec2f54a3d8eba2b741124a1584c209b43db89b322564d0c8c3456d8f6e26cc8e180cf0ad9280636a80a693fb0dfc15290e500ca25b24f7c06504350ae600e82b8936709848d349a190e21c724cdc679052e234c1bf875d1872029a4c0c0c711b925be001840092db331c10d483191e220c23b7d3d71ea909863e782612256081410491c300ca06d414b88d300e609b45ea83b306e5142e38585f2887f173c25042b980260ae219fca150dae17ca130c26d2486098219cc50b173d0c6636383190edd09863e78679052e234c039826d06e60db419c8261067e01bc03a81c914ca2e1459e80fd087e456c279818c887f01d4136807306da0dcc21f90af0d7d23c6478895504fa25664ab8ec707c23b424abc3e7181d25564aa8f7b07c23e1a4aac3e707b23e322b9c5731729252e1a0836c8ad315a42bf8b9a92531d8424e869a8db311041e746d58db21b542f943bf852e234c1bf8261067e0efa48ed1411239196e32d80a6923b121c4c949138de61be405344078392101a21fc29711a60a74130843e91f7347413e8ee71daa0f7c77048f1a65e09f4475cfa11f060f6c7c548b7807a0a1a458c6550be517ae2f58e9d04e63d6a457c9810d71118e48e895908c6255a451c33f012237b2447c33f0105223693584a090eb2c9418c8b6280e701cc289c26d248501ae035851290db023406c485d90ba412c1f0904290bb0f641f3905090af046c33441698c2205a2427c1f70eea073c1848845823617ca333c8d70b3d0efe53280828573007c59e4271835e069c0c7407384e201cc136923b04e201cc13686672401)) (q (ReplayFast.packedGroup 6 0xf2426844518d3e1142128cbb70a3105ee1288f5482e305ec0b8808297b7462c2a6882117b52f767958e890bde3bfa215d07308563b423b1c76304312f6e14084d4919f0d6c57d450d83ca233c2864bd9a82e43f4195458b824a14642bfc73317b10bce0fb90c90eea146c39982f28ae314342b8858b13f515f62be857e929f05342af45738ae62e821c1c94f07052f6639d8743067d0c1e183852297af3a1c2178f1e97ab00d474d4bb78e761d0c3a3833e8bd702942f58052976b194ca2e430781860c1a5cdce9d1f0610bc7c8459f888217ca214d46d0b3e10a2465c11b0782359c4654825904a280a5c4c2df05d633825a5c393124d15963848564967b0dfc15649cb93962a524d8c947013e26c204ec987013a27924e5cba106ce272a225c58108962ffa576c33915f506e60dc8b8915d92a260398a88913b1b5444e487590ea2bba26cc08d09b12bb60dc8b4a81734fa405c43cb87960f342f18aec85630ac4544445188a2020a56bcce505ca35e232ed0e1167a03541e84345868a1972554c1570b391e8604287a08d472b5c48f447388e61a8a511c08f0105250e4d6809f127d11ee5558aa908f6250a3eec7dd1445298e16380b6940f281c5134a5d8cf2298a137ca5d04dd2e2612f85f2926f19e44d947dda7be334449b44c5a04213147b5476b8ed6280a0f4c3210fba07a25c3c5011681197632e871296f312743354a678f224042035c06b08cd1a8e3518a4294c3049461893130435297652e8a670a42298252ec5250a5629722b6c6070ad920964128a8096ef24b42438a429697484c2f947bb8c121eea5a3c3eb09412d0637b82550d792cfe87e90c90a2a145c3089266967b1b8422f4b3797d22dd2597c9cf168e0d7c5d3436596ca0d944e04b0b90c22a424f9c2e91fdd24e637c8255165d236e49c83e321710d6e5a1835b17411d5e7f882e91e411c3e2448756885310a438788db1615233e46789f2966b3a1c2158f1e963b2c745784b2f8e26244a58ecb7506ca270a2bac4350ae92c6e27684df1e452c6652c8f7891b710e446d491b835a246a0c0c18102ee020a0aac1550ac92c5e1788e728607358c4e240f381e60c0a589c6750c2925568e490ed055923ae4aa88ea936f1d7c4db4b0d84423ef2556c5f7243642da4c4c073045e1e42187c657083903dea1186a901ee03cc18782d88cb7467412a46578cae196a405c9891559132e265880a96173b2c218906a931345044c4847b17c92c2652c8d691ef12c1e119822d1f352b4e83d8ad3212125b62e58662844b08944b64b0586ce2c024dcc9b91ecd2bfe1be86d10235290637c8a4085e7473c1794ae5a85a2b9481183d920512b961f083e720312ad601d8ab495c72b0c3314347868e08bc1108fb495c3046c331427f87ea09fa500c37d14012b4e2178ee495a339cc55a81e282b3056494e4a5f84b6297a563d1b122ee0faa561c5e30c852ae615f896a956b00cc01b8e88955b261c5f1847d17f92a9e55688e915552a866ca8157262d29c67bb822f20c129b60d4818a94d32fe455a4a63841e2f1a3b1d1590ec5297e10885f2861b1b541864a5994b20bc41728f0894b33fd41748f28871742541c5907e94af13b426f8e8b085e3cc23dfc07315150686834907f1ffe3f8483e81a10f7e21e2072c5f501c9294e7ca900705d23cca3b6c8790eda352a3e1c5f7045e1f0a072c0e5073d29465288a531f0a10c474b4a53885a10bc74f4a519d323df421c8f9294831bcc08d87f6923706940c5437187ca0dc234ec75d0d392356091925c918f0d6c48d476989ce1da2450c8a7118d21ce0d388d48713229c645427784ee0e22164c8a705910b2e0e482ca885311a42144137826e2282339c73310e5161633a867280231acc00842af8b0a0aba51fc57717b126ce9688c76866f163c19b489b914e2e1a3e7c8a711351ac64d987ce867b1ac419e4a3d850a381a51cc03b25610fc61f891a4849301cc12448a38512228a517c3f728d51d8e0fb8762945b16bc8a343c187822f9a3dcc7590f711f0e03987c286631d4419845bf86b616fa19bc35f066d28ae0ee8bd68e5301cc3944a23a7be2942510d021205a109c8184a1d914e307c5348614929f16044a789f2924f249c5144a1ba21e084446842d581b2020a0a7c14f05a9285e0e491990e9928569c993ae941f1d3405b4091811a02440ea400d801a28b2503c95f05662b322b5c0150ad527d651783af145516265d08b6f0b122e0a04ac09503b20c2a387c429211e3b8c2179078885310a4387431d95e228a418e8b7293cf2d744e092c516c927467b38791203926e61179034861b0c3461943dd929e27fc2c489f285ab229c16a8350860703dc0414173860605cc7cb82e1201105ce0b982e1200a0f5c7fe430387ba0c0c1708ffb07b2400a1eec17307c60f741708ff69367089c3ba4307860e30623e7c7cf0ee9054e01181532711269e51b8a21144628e40ce8a10933f0494916874705e5258e5818bb516962edc0ce8b34929f162c2c78c1a920b24147928f7505d23fca4a5c7510dcd24a61ec8dcc9187230c5b1852d16b10b5612f82d5069d23be35f88ef0d71237e46f8aea919b2b44466427983f23794666837b04f1249609685188aff15fc5ba45818b7627d42c040c38a5614c406144b1964e2b3c5b58b5509622d9a1dcc0f50771) (ReplayFast.packedGroup 6 0x1dc4188c2b0d7246cc1b7832b062619ec1a08be908210abe07694030cc21a1c1498289051e0d5413683d5114e11a434b868f0932049c36e83270de60dbc898832d06f606242d1804d274220cc05385fb09b61bfc19e813907f60aec5088f37055e1e442f742bb809a168c15d846315f6071c4768b0085773cdc11782af9f0a294428f41958006287208bcfa304423f22076c079055e4284076819512da045408b82ba832b065403b82af214203b445389190577229c99b933b0cc64cac61a85f115fe0b748d442af81da236210cc4df1de5065642e80ed832a03b431b86be81db06540768661114e086213cc7030e022d3210cc7c70d7d065607688a7032a205c10c863b0c5e18dc349868d183e09540d881a903a2233210cc079114e19840ca83a309ee13f407687c70d721a941e192692366174440b84db12320af41f8804d0306461c813903d207241047f6886f1f61065603c8194832f405c80890131d623eac2ff8370832b229c07681950c5e18dc349868d183e09540d481b7245223320cac8a701da01c426d866104da0f543e386b9236649a485082bd0306086c0ca802112de10342688a10832b13d47b2822f202d03b603c80ec82a32e542bb8b6e81db04e407641278bbe1ae2076c661114e055407681270d7e1af46b381950eba054434d8a190cee3f1c03883d282a31af435286bf0eba1a3c24e88330932174c0d4807700e248dc0a8818e824f229c330815501da0c544a881270de61d743fb86b50b0a1dbc1e3846909320724193893b232e48dc8cc81d1031e026414880b30ace07e453283f5122605fc47386ff018207dc13c819704322dbc5c68b7b172a2e84596840505fa0aec8ea4219838e4b3c4ad897112d2259c4b082fd0eaa086213cc2af12d62e34596827901b90abe476897101ba2ccc5c98279a62a1dfa10cc4050a921f62093c6b924d20cac0e4807700e2049c16441558df61ae4349868d0d4a2e92076d40301da1af435286bf0eba1984453819525d2169c850807702660eac1e1804d04f2103412a8677119503b6a018661114e39f403b8071027604cc10c875d0fee1ad42c28327078e12641fd83f501da239c99192d714c60b6414a81551832141210cc1330276136c33088a70d7246cc934846106561a9c35285df0e4608649918341140248345e38a630496037c011890b28da168c02690e906020abc29345df8d4a1a5c3478ba48a4f2a5c3ee9056855f29c443f8b2f2852149c9ce909f1f323cd477186190f3105562d184f3121605545e3873b0e824b5c3a4404d855e01344f289ff0aee27ea076d13f01d915861a587bd0bbd0f0e2b086050aba024c1e18420919b0df446681831b491d2605386150e11131e3a48a10824f02cc0588c3b005a131c09349c9909e0af2048c09116f905462ce85a7016205422bac29d10d910ae2ba842a8c6730e437e86330fed0c060c9905d1d82416c82983011e490b3e16789c8916340f475c843920411e1e5eb8f1a8af3299c54342af855e15e2268cb8915ad0d5e1ab9172899719fc26841298252132a32cc8a7161d0a8632c82a083bb07743c345f183b622c20a8c5f102a1099631c826480130dec004484f83ba213a511c1c31a45286e1bb8a2c86c7286c506435786ae0d8c5a4494993ce055c563448989122a9a150c2a127d123a65da8a2328d9122624488e9090e2522244c94709122aea5fcc20514192ca64c18b2921c9257615b895c976f03e403b80710059299e3998bb6923301dc50b44f594ce3d92096c925025a2fe216cc2db05b24d8448c428189ea0a0216bd19300ee2262079c0f305ad15e6a0f8578986f06ec3a590e084e330248728271016d30d6331933b266e2c3c9558388821b01840864305a1d227141824c3397ca1b8487049c9a16a00b216ec295016e4d8485a82dc890b27242424c2fa3d60dba612c207178d308e3699164843b2f1c10e473f81e21cfa610c6fb0c811186230832a90bb2ad42b8c8d906fe15c2256c85d095a412260dcc550bca31ea55ac329265522864508b5886270a24189836e8bdf2ad42f74c19a5b2085414e80f5178d305615282a90516062a607cbe508c92ff61bd82d697f709641514a4780c60fd45234bf98e6609425eecf2f05d23ffa2f7ce830f4621a45ee82e91ff23f2c2f78eac97e34bfc14a4bed87ce0f6471a4bdb8d064b925d2ca0106552c8e237930095bb2e944b84a438f9e47ac151497f98c648b22bccbff0af230b2189cadd06260b441a9481b814a1e4497347578eae0bc41728f028fb7292440d8a428547260c1514485964625fc244848512f903b6076829485030a045ed46a396fe1f6c351457191c215c2595c5c715c10afe51382bf12bd279e8d88d9507d5247606a821c91bf4cdc99d848f0f02119a42fc0b1016600b22b8d3372676237c4b6450da3ae43f498041e583ca15c4286480b93ce2bba230c6d50d3d0c16230845f01aa217a16ac069060a0b5215fc2bf16c111be8d8932d0f9e2cac151433b90162474237418b835e069c0c54313835a0cec1894be9930643922c5d1650e8e162a047c08f1bb5264e8b086b891bf290435c48cd86f6092a387c2e71de1092e38788cd04951c3e46f824a88df1c3c4c8846f13252f960688cbc97672bc44e1835916752c8e4e490b117651a7e591832a8a4314bc2908c2489a3))) (q (q (ReplayFast.packedGroup 6 0x7241bd814b021e06f41a78089011a101a0dec8a703790d3e0c3834f0226043c0a5837b0392229c22485b900d2260c5f2886d070a459c950434f830e0454089810f02960dec0e488a70a3e2f940df882714ca42fc554834f097642cc3de94390e7a459c2b685ec8a3f229c0a581870a7242fc28f45398a7242fc1a7453991ca459a28fc14b114e2aa41a78d5522ce197c2514515914e1ca434e93b886a703dc1a94429a46a220a112d167264208921fec1a7036a1bd216bc1b5007a1fa216ad14b07d102f605e863904c61a4c34687b6817b0b541e3851505aa18bc07686950d261a3445383fd00e201dca0182d702460ab42f486530caa194459483b30712033c19a87bf017a069c28f84288a2b0b5407686950a2a01cc31b88a707fa0fdc47b807112aa0ab43df876b04fa0b2c94e85390ab514561e382d487df15fc28a43a38512305216ac693114e1a3416a866104c6095461387b685ab19a413186950d261a3445385e30bd2194c32a811b256a1b4436787bb0eaa19742b580d912a9098e96e863101da0e8c34a86930352437402981bb06fe1a34052826308ca22f470f83d9140d098e517863101da0e8c34a81b70d1a229c1308263183e12fc1f782d48c630dfc15683a38d2a1a4c0d490dd00a618ec31c83a300e62a241e9853115290e8e31886390c761a54349868d114e307c1d1805325de090c0528db90f320f6470f88fd145d1e661be88748747229c3188c1f0c7218ec34a86930352437402981b706f606ec1be87470d1a22f42328c3707de02941f18a2f00c6146425f84cd09921b7c2ce83a312c50fbe30383a9074a004c70083d1097e06d40db83ef21c11e461fb91948eff0a2c2374777847a1d5e03088fa8c8703b432145c5867e17123aac5e30caa0c0a1f5c2191a6505fe532817e85ab0fac05241b1836229b213dc2d504f51d262d785ad17e51c8601e822a8e1f00cc97c862485434a1415080a680d706d403546f5807e04f2165c13105951ba6011874c84331ba427682188dd33e042708eee8d6b010412091948d570fec1d2468587ea475a33dc5cd0b9e1d8425146738942254425140cb806a032c90a42018c02080232dc01d002a449a325c72917d20ab2140c6990d220a02320c0f50ef118ce2ca84bd0f6a173c39d93cc8a47117c23281b511d1148637493d2860f18ec31c80c30d2a2592061c3070a46030c2904625806642da1f5c37f07d6281a30ec017003e01ea06cc05d01b1146e1e4851a8c3316648ac43eb9696003219bca3b144a26ac4968337149108ee1f58467035e069c0da8915047518161bb8b248997132c38445efa22644548e345ed88ce252455045df897a01321b3c82909690d165d38367139d073e0e78345014d080614c80590401176e5c2813c8ba7190435e86f70cb5174639089108b8b11041e8455b811e1a12049c4670126156c2e9459f83b2075c01088b48b130764036802c8843024c210455b8ab6108a2c2c31715090f0e9cd89c0826f04dc1e1457d93e63dba2a9c00307d10f0e1e18a8085c71894171454994b235c458c441f8aa6107a293c7db1425147e5328b7d027913d69cb914b0dae4592139c2731425045e08b822f04523d32268c7571ebe1c3c7b944c780e617b2231c1b501fa2f92230c4c712a510ee3aa85c4885704ec0998411807a298a1f8c023098224921e9c07315310f1e03c8300873317d41cc43c3960a1bd21e0c72927720dfc05343a38c3a321c2198c7486e3162447c8b690afa162219ecbfd0d550c4e08d859e86030c0407688a7149e1af459e934314810c0e8e189ef05490c0607682dd949e1ae216cc0ed0cd5085e10b89608577247423342a788562b4a13fd0c314e5085e21d8b70812f336404b415586d6168a076c07901d9049e2d585af0b62301a076c155024e03b4038807704fe18dc1498289114e198c66c87810ca2226410b865911b1085e10b838484ff055413f94030c8109fe0aa83f707fe03b41fe812705120a3c13683d5114e1904330862f0d261a342f9897f04fe0b5c47b8183054e44ac03f892b057640c216bc9c911390a9e26d818304aa27440dd84650fb909fe45385f30d6209520aac0ed04fe049c03b815505260a2445393372676336444c896f102e04f40d3838911b109fe09382a72642055403b80ed05260a244538cd9113225b413f93f90a020b5a13fc8a7094a09fc0d38d0f0279085e1d98be906de19ec10b42c9960e26e2153d32b02ab049c076828f114e19840aa836b054e227401087c7134d0abe08a86be854f01c433990f9236649a415e821a82ab049c0768289114e0dbc0aa8c2b21f201c403b86b923d6192c8b1421786f60a9c10d81af034e06d42f28353218a04f20aac0ed024e0dbc1bd8661114e1a3c34b88330c661eda093c1271842049c453866102a9049e42e81390cc203b41578293114e049c61582171ace1afc974875d22ca1a6c50c867715d1085e10b875d0d6a0f1a10bc1c90d7249a419587770d4e11841be812300e201dc47483030bb6099a093c66101da0abc1b58293114e1a5c3478127042e20cc974837f00a60fec052800d09da137c66042178de60c9c3fb86b50ede474c2cc89390e260dfc10b83f511cd0aee493848714650abe2b888a70cc20abc099807105761d741e083c70d361ad45f08a188577229c0768289055e) (ReplayFast.packedGroup 6 0x43220afcecb02be41122a2c8c9126e00322a0c0a509da014a29ec13b21b914e605e8af489e32cd479042b9857201ea000c5fd09e22ab44338001256513c62fe83e10c4d06160c2936109e10d761ec835c882314e49b08c8122fe153420881a70b9212a425086771042119a29cc5c70b4d149e05e87c68a3f17d49aa43f1a716167a00bc01707e1140e126850282bb01fc0ae446387ea118a035c74300d5146e36b851a80cb01942ba43f787ee1ad228bc17900fe1502179c1d905e5145647088de8373229c0dc4513914e2ca2285c5690ae5140e5c393ac89af076c52f440581da02ea1b2c0ed16f105ae59b8af0819b135c0668b5f02d62d92066cb63159a257c06285bb0eb22d545b280cd066323744e0416b9512281c5c888a709962d8c3a88b9116aa05ac5ae85770e0216b43b08acd06f24b24484846916ae19c46bb8405103e208c42084bb0e5e151459286c5095643f45ad416b940e2e4454488a709962e443b0900f16c62e444af8aef16aa1d841b289c10b1e027c27f8b59020205ac3ca8895066113fe2ca918e89af2a245038b91114e132e3658972819b2d7c35f81c912be2b3406281c716c61d445038a89114e0454037807518762d5424385830b860334429809910e2474c91b88c10b320d5427f44c78cee128225dc3770ea21b1c39744b1822a1d32248c41911191046092841081731954144879b017111ee05e869a879f146428b860f079d099e0e4826688ef01cc547447396be12445b043e59e360f94794447188e23e6c2fa8f7e88e317dc2fc907a88db00f4194807a88bf00f4122807a820b19fc22f80030cfe438406891b3034e179c2f2832914e61af2065d26b0c264a72007c031073a1ff43c680cb001e041207ad2e10a9617a43fd84d7163e03d2231c44d229510f601d85f700e608bc741921926a905fe04588a7007a05fc97a4407889a1f142e243c181da4bba1dfca07126e0afa1aec50917810d5e9f38c9f08ce1ceca3242bba686293c33485f10ca62c8c8d882ba86a7132c19f4351a67618fa1a7c0bd18564bbc1f4802515ee46cc279864e860f2d9c23b84b085af06bc0d3818c85a336545f84273a21e213c506426f86a20b4438590c484c301fc2d94223939a511c48f41bb92c24c445b8418389d2014a064c32f157d030e09c86b080ff01fc148921c80ff032403f80c30272014c6e28b3d06fe000c6d783e101da281a064c07f01860df418a92ed030501fe03f86fb008a030c3c8826101324b7497380a500a60df485f874b03760dfc35880c904461194137863711b109be1be837f08e636e46c782e104e5088e1bd846907fe09bc08a8a79152e24a429340c98e7206a459085cf0cb6445203fc05301861ce4022809901921e4413086b100fe15ac2f7866c80ff032435880530e7206a41ea83ff21ba2cf403f826d05ad03261be90bf0eea07dc3a3869e8187088c06187410e721d1c064863907810326111834f00a61d2c39c80c90d7601e431f88fd060d0d3e0d487390a02173c0db874709f6146411180c3069e18e43a087390e8e0f021a7c05300f2131a111c77503ee04e412240c3843e02641368079225e029497380c309b6140416b838f00a60f9c11185eb17da234c131c08b05a5088e1368079225e029404c92e7043e030c26d838f00a60b5c1ec84fb0a0206dc3a38519022a28bc97a8512818704e43ba81f7048a01bc4538079225e029410f826d01324b9c17c87a90fbe0df485f874b03761ce40d487470446173c1a780c3286e11944de82628187014c3ba874701850d3e0d487390b9e014c03783530ac60d3c50f84a723f230f41834353914e23cc08786de869f1d2c0dd87470ac6119c50f8263a2ca28ba111c079225e029410f826d01324b9c17c87a90fbe1e8c3ff837d217e1dd40c29445069e445403e82630946198c99c85a5087a192436e853d082a36d41118d88869f014c3ba874b03761ce43a392c921c2030e8fc922d01860c1c36e90a91b1e088c6dc42d789b6140c40d42d18696492416885f30543083444e40e7809626ec28080e7009e4a4a0c0c761237505f60e492b882af0724453807700e204cc0c0826682a707244538bb681ef0d5c58088f106ba2baa027c15702a6072437d813d037a07040da837b01ee013c3948b40809f055c0a981c90df604f40de814b114e013c31686352391013e1bd804f100d055e0e4815303820dec00c813d2642459c0da8157037a05f43ae938304aa1b342f8421984320bbc1708f0109be3c120dec1c9114e0dac4609199016629920bec17d00ea47220bec1530392006409e81c122ce06d40ab923f10b20efc9dc415782960d4a00cc157037a054c099801902960dec45386f30df20b5c91b82a102fa2c4435e93430fed0a8604682a085af055c0e4813300320dec16b4157837a07240a9813300320ca40a5837b114e0dac4609199111202cc0c790b302ae036411594390b3a13cc23141bd8d5206f216dc47b05b6251c236894485b711c42438ab083ab14244cc41bd8392054c19481c105b60f1c30e41538272043c0a5837b0392229c1a781bd003a0754165808521760dac0a984490da20e149c193b882a70dec0a581d5069e07240878113037a021485d836b114e2f9400e82cb080e045425d815311ca142c2e9415382a632fc35685148977459c8b18152880f)) (q (ReplayFast.packedGroup 6 0x1e12018c3e107ce3d0c7d68bcd1f6d003e9da8229045e08cc10f80031e7a1e147a1813b001e4f1c02189c70e9e3d1c7a685cd1e9230f406d85bd03a9003e114822f043e08cc79e81391dd200c40018f430f0a0f840398d49078e17d4276800f073e045c15a87f9121e1da42848865107630f44bc8bcf0a6a036c3d840e798720caa007c43902c2003a061c053017a198c3c0865103224caa025c053017a198c2028781267619440c8863e803739f43e5804b0186006c07340c38096030c073cd392089030e7ef901d243a0d540648ffb065e0b7c07380c315d5039e3438b7e8193453c35490bf019204ac36886b881931aa43e8914f243a012c0eb85e104dd006e8a7921d00960d544538e7d03f21aa43e890bf01de039c83c80c91fbe144c9c98a1f20ea07ec120801b132507ee02988a715b62e5c14c8fb90a7e0c24106820b20d617cc1678656819328ac10580c883f33fec1aa901d05be2bf41208831050a0d347ef832f15d506c617287c08353014c49c86be830701cc235417f830605fc3df418382fe060c79081f907aa06a479486950c56128c93581ba835307e40c18f21278e06a478d4183878203b40fc81b1030507e6076817f16a906de142840b225506c605e83e483073c6c0bf821719da2d541f283d7047a3c7493591f882ff060c9778f1b02fe3c9c21c842d08663a1c78f8f21007a0a1c3298263089e09c455e8f1d1e520f6c066417f82fe3bb468d805302fe3bb40d88f2903064bbc78d88a71d0e1e1c21a865319b23c8433486870d1e1a5c142840b1dfa3be41148299036e3c740318406836f4dd428f41b18082060c97788a7048250441fb8ae3148a15ac30e87870d2a303c6ed417f83064bbc78d81b102fe3a1c3c384350ca62af4790417f80a6060c9778f1b00e600f43bb82871df23bf4110824905321e8c43490d310f24d5c78f8f1d266211640bf41b183064bbc78d8f2903621a1c344866b26764cdc79081b70516128c79291b107ce03320dbc18325de229c247878683633ca40c192ef036201cc78d822f05f21e943b38f2507ce26243148b1b0dba349a0d8cf291e36136c4c481a987ce3c920c1c0ed030606a40d883bb1e5106c61fa8053078e3c2c79286e304661ca40398f1d247a22dc272928b00fa30243d08efd16f23c7c252864d07a60ab410083251df106a60c1872900e63c849c08f1f084e3c6c85280bb19264a94a1b82da8307060c9e393810f0d060e9c084f081f7095c52140c984be097418640c384ae0d2c0d78428809b013458e9056817303ec2c440a585b212a203fc4c70951014e03f807925de014a03fc05306fe0f04156405380a6026403f8d1b03f1014e0299341014a014c06186170eea07dc1bd837f048a0ab446c866101da15ac13540a59cfa014c3ba81f7036e0dec3a581a906fe02e44a683c7269603242b540538306030c3ba8229014a337414c805310ce434c9ab8cf30192000a029c7750362030c1148052814b06c406187750452029412487a50ece014e0648775018617fc052837d065615ec02941b183f6060c06187750452185c0fb82451aa231646728003053206c20fdc18301861dd430b80a503ee0dfc18a81fd048a0ab400180ed019a0f6c2b187a719e506c613b80591b5d060e85080c986fe0324085c079019903261e280c3814a0dec1bf80c303f6042c0648c8d085e393498b8d730eea0a641bd837f15bd032608581fb0eea0dec1bf807f05364b7c6698d731b420a64064410b82160dfc17b410b8362060c08582950caa02f433141fb821637ac0d8810b1bd6060c06180a506f60dfc62f842f086a374c6ec93170d2a0ba414a41838216060c0fd8dea8307060c0fdc37f0519060e1bd874b0eea07dc4a6837f1ae601cc14c8a77065e4b7c6d040c38216060c1298d73053632341bf837b262e39346f5807303f60e3c0618d11267e0b9c387438f8306094c9a08d7285cf056c5d941fb8216060c129837f06f635cc98b8e4d053632340408deb014a1dd466981fb0ef61eac12493411a210a6e04c807f14fd06c604c807f105a07e20c1c77506fe01cc14c8a7d05360b9c0c1837b052206c214dc2e702160a6a17bc0bd05d3090446c42e78306091c085877506fe07e40398099052a504a0c1c247021601fc0c18073052a1dd41bf94128307042c0c1829b905a37aa0c1c775053249d41bd837f04a636841978aca81930b9c064410b8216060c129c37f017a06ea126c06f00ea00b20c1c1830216094c126428d817a4ee2126c1f9014a10bc3ba837d06fe0a3412680bd02da0bdc66c8db4851b02f442e424d83f20294217824d25be36220c1c1830215094e416810a830720b40399275014a1dd43a5850303fa060c68582490f561dec12981b706f606a41bf80b91ade0dbc0ad893484a70a6c126c0bd19b1060e05281fd018601cc3ba81f70e8e10e40c1838f19c2093437d82430d3d09363ba8ce505ee0df41bf80bd02d9060e0c180a48217029403982530216093473f84391a7e34440618183071d042e3ba80a5051a344412487ab03ea334c129837b25be368407082e906de029401a815b0a82042a146c28f036e06a424f425380e61dd41bd837f25be32346d0807f150607e46b9828d0532094c53b45638eea02946e080528ab717d494c41fd83fa01fc0fc41b186aa06c45d94235846a) (q (ReplayFast.packedGroup 6 0x686029932b0f02244a0b5c009064601de004807500de01c4453816b059601dc33c87bf0dd204aa0b5c05300e2229c00481a100ee02f40da8075034e298c0b582450412260c14e80731516307c61782948343014c004807102d601dc05e8245041219e445391c303421d842098255183d068603b80bd00e206848e140eb80a6136407541a1848e002403c92ef00e201cc5458b5504ae0a245d988db1676270c5b7847f16e905ce02981c90f1105ae03b800900e208dc8958169850a490a0a1c02317f501de0a187bf001201c403c807516aa128c03b802304b22fa41518681047a058e97782d480ef014c0a1800900f2128c5aa807100ee01bc45382cb026a04c403a821f16fa26f407581dd074a0f3c0d788bf07d220b411e867d0e32121446b866703ca3f048059033213242140b981f08287014c03b87bf001201c445391b101ae49ac12c820700ea04d407540778f7e002403888a700ee073403c806f0286128c8d880d704b2014c03a80ea82ab07345394143801201dc03881cd0f7e229c59086bf04fe4b2203bc07709522dd43df800900e22d54242815512c22dc45788b6906e22dbc8aa852b028621542df8bf911022cec59388a904ae2dcc237893282ab2dc44b08b550f7e00240388b6f0286161c39181a71135050e0388b6b117e11d494e8b66825730944d940c5a5b60b8a004cced145200244b0407781da1efa004c00916de1efc0628077164e225c0768b5480ef01c4062800916de1efc36e800318622dac362812b14ba01dc5aa861f063a483a095c7bf01da1872085c123076500263df80ed021600241968a290ec2031436e80bd001e461c0d585e522b213fc35b410b80120cb451487bf018a1b7445386610daa18740858a7523422352085c0710cf2229c3df86610ec2280400782110d4a17ca004c0710f7e19e44538b3b04ae47a415281af034e06d400480710cf21efc59d8257054a07dc3b080c50dba1eec4574009842200243858c1e8013084420c83090011031606280bd19d903165b98a2919da25843df80710cc2266c37f80ed16aa229c61c875d0cf2003c0fb810b1386070c57880c504ae47a40c4913108de03041088b6d12662c9c2d6814316d60ddc18b893c82171efc03880ed16aa19844cd86ff114e30e4007804f018b2dd43ae80710cf205ac37e805315e22cec038829700e60c541938b2708124324162893316d64fdc3f387d50fca0ccc123876d2362497c5b383af200101c603881ba81571d8427f407182c607444e1895116de25843df8af100e212340d0407181562dd4399896102c607444e1895116de2b3c06281690f7e229c493810b038e04540e4853106322c9c191812b00ea30ec9b385b90132062c13388c106aa159c2cc80708157014c493815501561eda0e8cacf06f2058c0b4892702aa02ac0e881d5075a02f40ec8b6f0ec213fc84e847b16da2dd45b3932d08d216b43a887010ce2292c41184bb0e5e2cc459341d983aa0eb40e880cd12c22b3c0b181690f7e229c3ac8531256e1234428881d14962d9c0ec87230792307a0ecc1690eb20744066853112c24adc42a883503aa0eb44938b6b23ae07648f88d5d164d07560b187bf114e07540ec8b6b0e461b5c60f41d9924e0554055873308f611a40e880cd12c205a43df88a70a0e14a405e86610daa2dd4183909d16de4f7457841d5817a014c0b4892702aa02ac5ba875103a20334567837902c607545b7876109fe48b484e847b014e1d245b58b6708d21bfc3628671240a1e4a0eacaf112c212349ee41d180f2249a0d0c0ed019905a60aa8b7282c71afc0aac1bb0f7e229c265892680e309e493840578c221bf202ac44d079500c6007821f00aa015c029806102d200c202bc055043e01c40b18057085e4e040aa4163807a22dc624864a80ab003c10f80ed00aa018403d856b11f6000c01f805700e210bc0aa865328da31340b18a69167e137c0d08f8d11d60d7428489790b32027c4ec41a1845a17e478c902915ca14243b4809f12f10556817822d1f2901c6811822d1f0d015e750822d1d750156007806100a6087c42e868f0d2e003c0768661022e01c4001856b11f6015c02a87110aaa0a54135829d0f15015e076885d043e003c34786610d2e045c03880550272187447d8c1b052a1524230829d23d21a9438940558e76003c10f8e0d244a04e430e922d0716306c357805520e63e548408f3314a6424c2fc83d910c901561c5807300ae41a483e8f2f0a12138402a81a080af295c2178ea11d5e255c02b8e8c80e31a5c3478985137e154400e807105a1045e02981d91402039c053407180a605a405385510f8a279c84e81550ec500c642b86970cd500864538a16801f00841e380211cfa087c001800f022e1e140388d4907b204e40188a89057e033401e912b21da095c0e882890315074673e836f17320d1a038c07125dd045e5868f8c80e3087c1fd811724d600840388e7d1f86010c099813903a2472407d833b06de14f4952845a83a324dc895867915ea228c4774071804239f40388043027604e4453834703a203b409b41d19876074208bc21f01da0ab2007c00f00434ed401040318c3a0efa007c053043e08a4007822f276a3a3c3fa803d0276000c119811700620f1c30e822b03aa09a4145814b251d0756453802d054601c40664117a76a) (ReplayFast.packedGroup 6 0xeee1c78c670072017c26d83ba877f0f9c2fa839e875f0e3c633803900be136c1d78c890777030c2798c8f18fa320c1f385f5230650ba1d7c38f18ce10b4004438fa78e27c202fc38f191216bc2d58c8309d6017c6338039075e323c1dcc5f507ce4ecc1cf43af93e20ffc641805f18ce0e3c64484eb063e31ac1ec8b58863f27c40ff83f718e23114216856f0ffa1a542da87ad063e087c13682f8871f27c41c786ab18cd0e3e1c784ed19050e3e4f8805f18ce0e3c6358253191e07861ed81e084a71a541ff878104a5078610c81e0871f27c452383f51906319c4f885b10b5e16ac1298c8f07ce2ee45e08bc50b8e172491c885d15ce0ada129c69504a6198c1c3c6510321017e35589f080bb017c02e851686ff0fdc65a437d84c2335219dc08b01120cea19ac5b10b5e16ac1ec8535106e20ec3b287f906690dee1308cc886f30f641fb89a486ef0fdc2058e310696351a1b8c5b10b56049c25e8c0286bb16b42d785ab17ea12f45fb43538b5e16ac5fa434b8b6216bc9c24347810216c42d6843110920cca19fc5af0b5614d20bec5b10b5605f424c849d17c602844c8433b9aae512c6fb431f8fe61ffca25831e866b110c1db43338b5a16ac2189432864b20ec29b431f9c0e3142173c5b10b5a16ac557849b156d0ad6217840f101e3742159c3e71c850a1e1f38e7684d327c45058439146908ee1f389a282eb09a417385510e1215340ba4221914e16c42d785ab044208ec4ca8999132212f413482e70aa21c240bac61302e908ee84e8595131508862d885ad0b56267484e898e8433448c971420184c2164a0f5c3db25c506f651982b315b106a625087c50b8e097a0d0c42f001105f62d885ab093a12640768ab0815316c42d78221015105d658a823a82e7459491681cd0ebe4fe412a8b2082d71c0ca2d410f84c202cc0104103829a072409281f1050e11541ab40f787a211640f840d1806e040c0f5400d801a0056a0182d8801b00340d0859b0cd609ac4b2400d801a04e40d085970b36072400a80d1118221744b2868f0cc206a2068c03d02ea07e200ac1a10b360034009c3290d7d00360d0859b039200340da805d01a204f4089807b02d600340da88a700ba0ecc06681c9001a06d409e805d0342061c089807b021e166c068939725de1afc027817d0c7203dc256400d856a0684009859b001a01ec00a816b82d605f435f416b914e132c35f40158342004c00a800d00f6166c9dc87290ec2434413282b6802b0684009800d039205cc09e811f114e00b415a8015011230248e193ca802b0ad40d08597115a07240098173027a047c453800d005a226412c8412801b068415a81c9002605cc09e8123035a4bbc00a8075007a48dc00681bd1aaa2594323816b239106f62e384a321da470c0d58289250900360d0801302e6072409e8597008201d408781230b36080497782ad001a06f4079821908c10ad60d089090b3625b210cc5d107d60864170860b1e0d004e4538013003a04840b8874c834307242e7867b0e6a0684068831f00c604840d98467029a0ad218fc1c90cf6068406885cf0e6a1cc4453830f02e604f402d8123023e463401e86df005a119c05880892416179421b4173914e044c098817281a3072445381b500ba03442ed41a18392173c39888c503410c76453807500de05ca103c8a708aa018c0b9410f8b2e166c45381c9024a164c0878113040e01745f283cf2316179436993ee859b070c16643139386166c5b7430f824a072437a81728613319423d43078ec211ea17bc9ad038624fa029c053082103d602980f485d3014c3c542e780a60d4a0abc05302ad0b9602987f485c7014c39b42df80a6136216dc0530e4109ee029827a85a3014c1f7422580a60892140c05305010b3e02985228597014c320423b80a608ea0e7c053039d03ce02980f2858f014c18942b780a6111a048c05301210ad602988e88537014c595417180a605c2143c05308a109fe029893884f3014c570427780a60c3a138c053077109be0298a4084d7014c419426980a60cfa133c0530f6d097e02986d884bb014c413425580a61682034c05300d1094e02984d28457014c249421780a61102104c0530819046e029811a840f014c1c3420180a60c7a0fec053058d07ee029825483f3014c11541e780a6079a0f8c0530fc1074e02981d28367014c0d9419180a60642053c053014d020e029808283cb4a3425e884a83b303b487741d180e629ec4a082b7154902be029844923521b4445386a9015e182437b8844815f0c9c3689383239202bc9dc416b81da4cec25182d5057d058e6be862280ef1954076866880e3014c215400980ee002411c816300e21ca420982a482570054011812a82c701dc038816303a243b4069912b028619e40b588a7170a0e8a0e8c2390011050e00a814282d701340b1c077156a0022026c071001201dc0268257047244aa026c0ed06de05ac0e8896300e2002403b81d903ca058c45f8125001201c40ec90c30ec21cc439980770cf201d411c812b24d6124433e8375066a22f402641638e621ccc33c823924d6124430a816283cb090c00441d980a601c433c81d10f6d07563308679114e095c8f4912b035e08242f981890d5a201a0e8c00900e20ca40b4c053114e18e43ae867904aa307c104912b02d209120ddc0790945))))) (q (q (q (ReplayFast.packedGroup 6 0x9a450584ef02c2115c6c941e580a217d402f8171136a08ec48641718ca63134011877882cb017c028803509ce50bc41787f9001210bc4da8cd9017a28c41df89a2810334341a38cf880ab16b42d58bf713f6027c4ce405180aa5154028405580aa385451a93490101023e5e981908103017c0408e0f1bee10c400440558102383c51a805107aa017c04781650f52201440a81711bee445c677840b1a520d2c02a8df082cb213470484db1c1e28d41ea85ad0b5e16ac1f08df100c601546fb8431081e0d1c2c88819196205943d684fb007e3724701807b1a721d1410f8cef00e6189202ac653089a118c02a84a1083a183c319809b8e620792047c0811c1e28d4028805f1c120f846f8809b1cfa33bc0198073011e37dc218831f02c25122047c653089a108404782e8813728d40288e0907c237c4523861707aa026c34b82168137014470483e11be2185c04d4217856e100c37e409b946a0f5499d933924162b9c254408180a2017c2d885ad04e237dc040809b266e198c42e86491b56105440a8e091076030c70a86e30d7a16bc2d584db0a6d026e028805f146a082410b8651001201cc34a8e150d2e1a3c70483e11be2000c10f890f0d7a099c70184db0a02459c1108cb1047e026ca178cef260a3a0a10bca35001201cc34a8e15114e1a5c347820907aa16ac0538e0907c237c403182170806097c60f86b709360b9c2cc89b084e328d41ea8cd90d2a09c470a41d38d3206440e9864484e306a46f883e11c1106a62268063035102b62d685af13ee1d2404f899680a302b4028810104e2017c0568051058f05f42524271815a0d9402842558b6216bc24b81cb93d22f7c04f898c8203126416c405180a2017c2d685af0b5604045e48bcb175a25e404f89d90b2e05340e5818c820301441cc8cb1015a017c2d885ab04e20404707816113aa27744e9849b08620b1a080c27100a20e6465880ad00be0ebc2e485c71c120f4c12a8bab1962274c0808b0284ab16c42d688a7078a027c4ea89db04aa275a1e2c8a70b6216b44bd897712ea095627083c504aa380a1e9c5ad0b2a276c5d7809f12f50ebe138805f0b5627745d8809f12f909c60288399196202b42d885ad0b560ebc138800d17a22efc4818599178a38241e2c4e11c061a9c2a586b70dc2216c5f342718b6216b470483c50b92171c2cb859b177a2f0c229845509c209c470143c58b6216b42d58bd1177e05341ddc45504b90ebe1cc80ad00be16c42d58e0f075e0eec5df844d1bee10c45d843bb8732383c056805100be16c42d681cb031a05345de844d175e10c46fb43af815a01442d885ad075e072c0c681af029a2ef424d8514875f01442d685ab08ba2f421ccd3c701590e3e16888ab26f50c7e20790f11a8906c6a1d8e2482e310c420740ad80a228d452689a328761d3c4d440518362017c18f80ad00a216c42d685ab177a2efc2cb8ba913aa027c4ba40518a0201442d685af0b56113422a838f17a2240c5e585a719560f240b885110ac90e3e28082e3893625b2056c05f063e014417180ad19de1f2c1cc40ad871e01441718033015a1a1c34a82090cc2229c70a85f30bee17ec9569116815b0e3c02882e31c1e02b46fb844d094502b61368431081e20643be80ad1b9219941ccc46f01990e3e2d885ab00e62a8c54f849b0cd50c7e02f83f500a10b8e1f6912e80a30144140c8171be1014602881b1902e28d2028c817050201440d88695058f33646fb40518b6216bc1a583b71a52014411e803f224d0a0640b8e1525c620243d681b1050237da0d8c803102620243d685b10b5a0204207944b082a10c46ab85d70c92383c3e58e0d0d8619a46778dc91b0609b40d842819c2a194c66c8209114e445c3348cef27aa1ae43658a1c81d703b40be913880bf017c61f80eb102e319a075cc830b6216bc2d580eb191213a41408c6b07b20cd42d482ab8baa0aac41b4281990603ac64484e900be30fc4f885af0b560a042d4883b0ff20b1c6478399085a31c417182d2858f320c274831e8503320c27483e7063e323a075c8a71906017c61f89f1075e31ac14083d507ce323c01f81ff027204c409a8063148e47e48ca83bb18e2140c22a823d0f4631840758c4b10d212e46284281875e31ac4538c830b5a16bc1408c8f0bea0e3c41b883b0ffe20a43fc82c718fa137c1cf800509690b1e02f8c3f13e24c9c3538a1f0a1e1e7c2a68c71289631441638697258d0e3e02f8c3f0a020e3c6414281875e31ac641805f187e27c42d785ab07e6181c1e2883d0a6a14ec26f86dd18fa0a0431f43c580be30fc3d6803f077727c41d78c6b07e6017c61f8139148e0fdc8ca8c5b0a06311410f8c6105d614721d7cc8300be30fc4f885b10b5e0f6401f83af106e1d941a592e3076e312c6478051047a449a1d7c05f187e320c1ec8501071f16bc2d585350a76137c36e8d2718f9075e35080e90849017e02f81d7191d017e02f8c830ff220ec1dd8c89071e319c2d785ab07ce16a20ebc05f19061fe441d83bb19120e3c63385af0b560eba02fc3bb19120e3c633803900be136c2d785ab03ae20ec64183bf191e0ebe1e285a883af0ebc638880519060eec644838f18ce00e402f84db01fe16c42d783bf0a0a323c35383c5073e28e42ea8c45076a075c247860718d50f161c78c6700be136c1ec831f18d5) (ReplayFast.packedGroup 6 0x17c2d680a3178644cc1e940a380aa026c03b85af0b2a152c47f838f178102760288077011e0f5404d83e70352030c71b409b80ee00ac0478051016a332404d83e707b233540ff8cb48137026c02f8051005602d46678439020216b45d7409b805602d403b808f01364d2466a409b80be014401580b5199e10e46648101013a01dc02a808f0b6216bc1f380a3175632d404d844d177502d605a810180ee015404780e9893a085a05ac09d00ee015404780510b6202d432981e501d239dc74083e703c238c422683cb274218cc5dc40e980aa023c03b865303ca471c04e805100be16b42d7843902c2277c4f1809b13c102d603b9349011d0276028809d016a13bc73b40b5813a00ac66440a380a217d402f803507b608641ce409d8056020402840778056014404e80a300ee020627684e9199d01de02f809d047601dc20787ff0fe620444008815109a028c0158051006a02d41cd856f07aa0f64040837f192902061a38377010101de051809d047600ac028805f0b5a16ac7248cb900ee05842c8884d0ff21fc41d0856f07b2393c67c83f71c3502d6028805f056a17d40158e810666335204ec09d0147390c02f81a100a10276028805f0342023c02a8077013a165402885b106ca028c0e58bb88147015404783650056172424d885d053601ac09e409d811e01542d685af013a028c608826b26721b3c14d40a380be01440518009085e023c02a83650b36030c08983d28147027402f80511c860ad42fa80c31cf5027602a805f00a216b404e8077085e00344f140778056014403b8cb8813b056c26d85a480ab027405a805500bd02760048103013a02d4047805f0b5e16ac04f80a3024e229c0748999020226c2093c0a5011d044e1f38e4e820702d42d5892100be16ac05a89e5011e02844d880a5016a16ac45985b113da16bc4fc809d011e040633b86970d2a19840ba409d816a023c028805f0b5602740748499022604044f2810313b9044e047805f016a03a424c80510b56261c4be810388720a1c34a8e808203017c04f800881d316c42d589ed17c6027c4c8409d8b5603a4136810100be02d404e4101a27208ea074c0b5011e017c2d584a901da26c455540b5820616b42d580e90cd202d432991d902e103a6047802b0206064c07481010952229c33b82090d2e01441c88661183e0dac35e86b90d9a029c389850506ba155c11d410381d2023c080856701d2014402f81670e5a1cac2d687270b56040c5fb8bd10b3a30b421784f30e2a224c43b811318523364159868a822716ac2d685af183a245c047805f041226740508ab70cc2307c1e482d08207023c2cc80eb84d625b2074c08f09420b1c02f407789da390a015c08f00a2017c2d885ab01d600ac0b98103085e08ec3618d8b0b4e061c5548dd501d212845a98077065e357a074c173005603ac081823b00a232ac2d38127011e044c08080e88227229c487856507920d5a081c02b0b56049c07581a523a22d3c0b98bef01fe1cac0cf819b0e4e2ffc0b281030d4e05cc26a80f1005616c42d58be3120e049c0a68112834b040c353817309aa03c401585b10b562f8c48381270a9e169c089c25d02262f92081c0ff01d600ac09385ab02e62fbc0d285b117c60d4c0478ca30b4e1c3408141a5a3ea16ac5a7872b033e066c393894f17fe05960b289e482e7049c01580eb0b5e16ac28084fb047615742af873b035a4a345fa4127805603ac2d685ab024e14040b8c23b17ed049e09385ad0b5600ac2d88c0d0202023a093c5ad0b5600ac60b805117a20e4c5fb40ada1b6075a015c05f0b6216b400680ad0056263c24089ea8057023c1b280eb0056049c353817309a9049e075802b015a03fc0b88173024d05c68fa800d0aba069439d91648057140427d802b09fd02b607580ad04a2140427d823b02e105ce35f86cf02e50946171808e815b023c24d800d039a017c50f80ad282e459439985cf0a024ce20b8c55d01361cc40b8423b80a2017c21784391c91072e1f382531c9d069639585b1033e066c39385af180227a4605816516a105f600688a4813718cc399809a82e313fc3a440eb81d6023c02f865303ca05c427d8cd902fa02f445381cb04a20b440d2844d087d072e028805f0b5e16ac0e58bf5179610e41438e808397023c02f85b10b5e126c8e381ca844316c42d685af0b56307424d8c04842f03b489c41e58d2e198a074c5af0b5603a45e54171811e194c135866281d7023c0758171093633620b8c0eb0a02023c02885ad0b5e16ac0b88c1d01d2105c5e584990cc505c604780eb089a2a7461e40eb8a022a740758c3d024d03ae0b8808f00be03ac2504171811e107c3e285c90b8e08ac1b2825e82cb0d7c3754127811e014402f85b10b5a16bc602812718022f7c2cb839304aa2eea074c5af0b562fd41c98c12811f059452681710a021afc2d7808f135216b410b8165149a05c43618a0901d212d441588390b561b7429b89a2811f05940b888a7149a14043538a1f03ca349c2a6808f1461085e02884df134505c6028839104d200220b2c16513521a9c028805f0b5e16ac10b84f302e21adc4da86dd085e103c4d1881509da0c9210bc2171462017c0288035072216b42d58269141613bc0b08591109a1fe41cd856f140a0de44d1421782ca26a4028839100be16b42d585f503ca)) (q (ReplayFast.packedGroup 6 0x12a201bc30f06e500ae1e783cc801702f4015800b101900ae005875d0df600ac0ec80ed23762bd4471867505aa0332015c75d0de6046c334400b80161a3c104875d00560f1c37980710ede072416d403581620122015c8b700161a543478209114e00ac01e902b006a239c60f82ac806b002c34a875d00ae478a015c75d21ca44ac06982248017229c2658d1b18921394347803d116e2fa413283c708d900160618039006e00d4002800b134600ac01e8005205608e46a08d07008a441c124400b800a002c7154035800a36fc01b80350bea00e4002802b1a0e00ec118804510321eb485b851d0a8609b41758cc9272a3782022c0050056268c0058e2b04c602a472140399a3600aa01bc005001600ac71589a300a6382201ace7b000b00dc022802b000a344c0258046800b001401a84ed007216bc2d583b8809700dc022802b0522344a024c8a707ea00f402a4037806e00ac024808b05a60114002803509da012a024c045000a00d42768049009728c41f3898880930114015803d006e001401a84ed2056087c02883e71c9e22dc6ba944b00e6170440c4045805600f401b800501fe1e4451782430b2608f48fc926b0b5602f45c74037801601246d8804507aa00ac01a83e71c6e1ddc69788a7007a00142768227009601bc1208cf50bf20bbc12492f10f46037c3ff802d0dbe022401b404b80160124022802b006a0f9c71b89a5114e00f400280ff0cb6283a024c04507aa002c015803507ce38dc3bb89a5114e00f400284ed072203fc12186fb02760b940fc861d256a191c2db869103a615142ac8220808b002c002803509da01140288cf4808b002c0158005006a13b401c85af0b56457473e8dcf1b620bb429a883d10761e343fc8107077e056c0258e36806f356ca258e1a806b0014005802b006a37c402490ef07560f5427b81b0806b00140158035146a011401e902b043e01cc02e88190ee21eb401b8cef22ba0fdc73e8dc91c2a36ac17686e3064100de10f80371d06078c70a82ef048636aa02eca350056229c01e833b00ab2994892800d040e1282022c03507ea28d201ac00500560124029805f07aa50ec01a4005801600ac0028045149a32c465a805387da43ba022c135000a011401588a700a601540b7822b17090156002802b2226014e01580850116021c2dc81f1217e4c9c0298d1f0676380c0568d8280a716b42d7855f171501160058280800b00ac00286a700a613ec26a8055039a0174015804509f6229c078817d00590176042808703e1015601584fb01e2017402a81792145017601588a701e2287c022800b010a2f94016837100ce13a488a8e3080ab00ac0228055010e05bc05b405589f61a9c0f884d480a7002c65a8a4d005616ac01e83f52056014c66a91f9145e090c3bb926b0b261a545c74053805629340058cb500c60fd401e88a7000a16bc2d583e700aa136c04080f500a630ec0068bcb0776128202ac3e70bea29340058cb507ea16bc2d5853500a220ec64a886b1cfa102c6538af9193500162d685af0b56026c66184df00ba33541f380550a6a00141b3883680bb29340058cb507ea181c5179417268901462d785ab00a101562d785ab09be14d42d685af106e20ec41487f9096617641cf4051a76628e2005c08f0056002c02e837c80170174005802b00a20984661405180aa01441ec81eb0eca1fcc402883b00ba16bc2d592e909b613ec51c8533192a1b8c73e8ca680a3014402ec055011e002c015805d1cd2268c73d81eb03c2200c26d84ef102601dc054d44b116e35aa02ec0550b6216bc2d583d909da14d4155833480ab023c02a800b0056380c51a8e151c120f8497188031026017427980f51bee512c45b8d5680bb015470780551c12023c70a83e125c6200c409802b0676002c70188a7224a02a4658805d137902a602a8e09011e38541f092e3100a20ec2d785ab09d614d2047c08f0d4e02f416c80a391c24cec04ecbd30c7e0e1c2f9409b84c200aa047c0bd001626a401588b7282218ac6b28d01015234ea03bc02b1cee03d4721405580aa017e877802a80ab00ac024800b07f600d65f589a88017002c01a93c7134500d600580351c11002e01a802b0016136c26e84e100aa205c0c28e0e801700d42d785ab001620ac4008839069601dc694805f0a6901de9e3800b1056200401590ef25ba0f549718a3080bf00ac1ea83e10eee3852005c035005616c42d685af285e12d4259800b0bba0ef4402883b067e0f84130802b1962293486b8cd480ab00ac8528cb0806b16c42d685af006a137c1ec8055096a12cc00280a280ab16c42d7882b105e20043fc83b5076e17542214035805600d427384e31992061473b4035806a50bc028c37b005500d64158801069607ac01589a31a8239ec1ff877680570144047802b00ee03a404e8055006a332427381e1269239ea01ac05501d2027402f8051006a16c42d685af09be0f6404d84b50966028e00585d904060eda04dc05101d202741ec805509be017c01a85b10b5e20ac41788010ff24e441da405581d202740478077013601542e480b5005601446618e6909da07841ec8e7107fe028a074c08f00ee026c02a85c90b8e113420f87c504560fd412f409d813a38aa05ac54b0ff60b2a04ec051005632d4276809d00ee023c02a80e901470154047809b0b8e) (q (ReplayFast.packedGroup 6 0x198a00ac015278e01c402c866a80e3408402c807100fa3dac00a8687017a1a5c347903f008e10f481283f50d0a4cb404482ba80fb010405f4071802a01c47b58faf00b21634023824507f202f481082490f46434c06f93b880e30164921401580b200549218f6a802b01640ef8047002a40840388093043e01cc262401580b202b4818801512ca01f402c818280fb005433b807d2062016406d8eb9286e324a00ad2ef00e6016400a8489206101f602c8073127d01c61c8903100b2288421a928b1d71016600483c101523dac81080711d7222c42178435205a40c405a902500b21a1c05e843d207d01c681080cf052640541458fcf01523dac02c80ed224a4bec97a86870cc202f4130807d08be40b481f8a6900e2193421e82f115e609d481290371fd6184c46840cf8526043a054c059017a03b4148828525de102c75c912b2042002406688b1085e2b9404981a92059016605480cf07aa4bbc81080930946002402c8ae500c61134816842f1d720a4422f820123ad016606783d525de40840048397072a024c251826d0c56038c7d7902500b21804935887b11b209047b58717258e32ba049d031012613e2067c009019e0f0481040cf819e3ae42178cd92059033e076826d05220a2c14982611ed63f3c80a8071162e03343d18297236221a443c9331205902a601c903101da1212049c09325ba4082049d031017a02a47d780cf043e09047b582490f46434c06f93b9017a02a481880cf043e3ebc1208f6b04921e8c86980df114e03b407290250c0e28bc24280bd0c7e024c3cb40e587ae033206fcfaf052e49ac9ab91f92049033e023800301da236494e8647164242a2054c23d01471824054409da66e028a049c6a70139023e05880b304c21d32015c455005501561a28a98806302f431f4019817a0062017c2b907fa0aa200cc67901be006433c88a70eba00bc9c181fb07121b440d380cf14e6023a017c019114e09ba00cc01926861d748c788a70bc6149c366867915ea03b4250926b01ae184c04982e880331d7445385e30a4e0ca419386cd076217ec26d8019001619e457a86dd052e1a1c334890f09fa140413680ed17b222fc07485a304fe279c0e68055065a095c8f481af0c3a42840fc833d005e002407288eb01ea0e2c018895901fe093c43487a305f22f7456840ff9fc210bc7f140f5845e17dc0b140e580121a1c5138031045e039407a8f7b173645b47c040f5907621ac41b886901ca18842eb85f702f503a627f8551168d00663ae800b0cf2229c07480f50a4e266c61c81fb0fee1dbc00c861923a503d6074867915ea1d742f1865515fe46c418180790ce503a633c80df84d62bd205ac3f5035102a6321804680e302bc0388729008e02a411e80df017a381c15281d081530024057807125de3c3405a80a91e2502d603892431e3202d4343807100e60fc400480af008e4bbc7868eeb048a10f40308f0f265a1a144c284551e2210bc742830f017502d6038866a815310d42138e8525163c42038c0a901da4b740388f0d043e2914571869501be3c4c00480cd086a0ae401e8e8480e303a478980ed25ba3c3405a8071047a002421380cd1e22050c33e407181da03a478992dd016a28ec0388b7681d303b434a84a30c5603b493580cd01bf4bbc78680bd016a3c4c06f80e38c0e291c31f81910d4a028a06fcf0f07b23c5a054cf1901be3c3c05483df07b63c4c9e38f0c815303b49778f0d01c602a40e680cd027a0afc08f88a700de01d45328bc721862f6a071c0df1e1e3c640768687087a03340db8eea81bf037c076914b2416164c07180a9004a033423780d723d20a245cc8f0a81c703b49778f0d01c63c6206fcf1901da037c78786130006091497782851e1a11bc06680e387ce3c5a06fc5e51e3203b406f8eeb25de3c3421e86872675037e78c80ed08160a143e792ef2856033205bc8a70bc60a8204ac8d1012902d678683e31e2d02be07680ad80f2011a054c4a9090a3c4a04dc6ed0011023e18186550fed011e8e480470eba0ab44538729149e4d0c2f885f315fe0c0a023c08f239201cc05484db1532011c54a849d001a002405d83a515120e4c4a180ac808f01cc54c8a9b015224fc0e3893110aa22042968a03011e11a454080470632435404d8861150a1b0430f8a91024624bc54440ad8a5e3b32054c08f08d201cc54c8a9b140624fc3a880a9001a2a540e380ad15121bc42e188550fae02bc3b58a85016a2a4444f83ff001d02d668a822905f902be039893f001a2a540e3808f08d2011c0018c31161502b6039893f001a2a540e38a03011e11a430f87b9112e0eb45428c311522011c68a40a980e624fc54d8477011e11a48e489ad05ee02a454a849b015600245468a93013e031c377871a8153023c2348073135a2a6c17b8a990ea224fc50191c901522a2430f87b9075a011c9398d150d824b0a054c073093200244c08a8c813714b4290408fa39202f439491c915ea0b72045c00d09410226506820d04e5021e0dd8b20810b068c4214081837a25aa03bc22d05de4b32038cb2112ca191a034c1590429019e250856b001a449202fc4b12249017632c830c80af003405d40558ec2165413b405390ea4c942468aec80a3038c0684005800a1dca025c91b03160c72023c825150202bc2c28a02808b01a410d403981da) (ReplayFast.packedGroup 6 0x1a603d82090032198403488a718720c9c96b819480f70184034c0bd1841012e080804a80c303b49778553144e03b4977856b00f639f433088a7001e1d5c03080691bb600241b0822f054d01a62a9830500d22acc066929d236222fc26b84c90b1501ee33080ed1856203497789650aa602bc00783410816018404982c900f622f401f827d08c902be4b292ef1476033405780030cf24a7492f8757245a19b41c640a7a0b241147b9843d2099027e50080e7014d02760e490e90ca642f411580f6813306bc90b402b914a079c08c80f10055024e4e290c923ae0d8c87e4081817a0202022c1010089023e8969119141a285201ec03d0103020431e809c81030b641a8403d807a027203bc1010835017e1aa8b99241a075202ec9af1ce64b34797405ba4aa096402e40498b020f7407440438202487a01ec0ed008d00ee2f485e524ce0bca00bc00d15f6003405a88a7007600f40588a65001a016c519806f10be01e45af8c3b00862e7c08081c91742005c07e8049064608fc596819d16860dac482818f09e601da024c8a7011e00ea00bc00d1742016c51988a7007600f405881010586005c191874c802f003402d8a33114e00ec01e80b114ca0c74060896b00f22d7c5b7848300de217c0218b9f01322cb419c86c70102252c86a861b0a5201dc5ce8b8d00be090c23c8017009230aa040c88510fa1e0c3e980dd03320bea02dc21f008e03b402d821f001a020433c803b01660ae202dc00d00b5010e0068093173a010c55c8a328087027c0218101065201160e48044813f003405a4093801600ea02dcab91739010e01d800b001a0d540218b95009e2d0c5ce8afb01261f8c4458ba1147e2dba021c00d00862bea022d199013d010e027800d119e010c49d804500f2016c05d4045801a2dbc5c1803b12d62d7c8fe84830726011482240bb801a013c5a18101039228cc05d81c1165902ee17a82c5062e4b6c7f3405b801a04040a681c90086063c5d0856701d6016a021c14d008602ec01d800b05b102ee01d81c9036611b2021c04f008600ea02dc04f007607240068315064e2cb40718b8d024a04a40fe803d01a9011600580a4808704040e488a7027a047c090885f06d900ee08081c9001a00ec1aa804515f602ec42387eb00b6013c5a18093172a11742b380431741024e89b9277058646a4596405b808a040402d800d173e02ec41f888b00760d542b38ba122ea1c0c04940bb801a2e840228101039203cc2b380bb0087010c2c3800d009e00ec1aa810103922e340e08b4315f62cb49fb80eb93421f52021c00d16de013c5a18afb00862e0c4b580f9165a4b6c1628317146601e45af83a509060e4c0758ffa81f304043c740bb801a2bec022803b020207245cf8073152a0dac05d8b4281e700340218b83020207240c6845d027e052c5ca850b02d6151c5a1888709562e34a0b86be808b0034021810103922bec022818d08ba051c0a58b4317420c5435f832701e62cb2022c00d008600ec0e481770d7e359c8b88327065228cc022800e81e72e5464080f881272d0c1b580b4808703cc0068043078e2d7a021c00d020a2dbc2cc8b951742159c0818b9f01e600ec57d831506aa25ac241804306d62d0c0ce8093165a0c8c5194105801a2e8400680f3039204040c6814b1686040c5cf803b15f606745968323146611745ca81af062a0d540ab8b5f02a2024a081c00d01e62bec18a81010392070402783290df62cb45a18ba11466040c22e8b950fce04145c64103801a2e840278b43039204040e08b2d0b3213cc5ca80f9a82e1f9c5c640f380760d540068101039203cc2b3859917422e5409e8123165a2bec07c804f168649dc3f1888b0e3903e657d8b2d17422e7c0ce8b4306d60b72079c10100b502ee0ce91cb165900ee0068afb001a00ec5c18101246e05340e480f9235e0d6c0bf8859015232049df8e7d0e4a241201dc00d039204048d7819306b6056c1899237029a2e545a181490ace062c48d896b10b2054c18a831d16be28cc2418093038203cc01d810281272e843838b9f14d645d430f8891112a22043f786e70dca05143608b8d0956459201dc1010316246c18e80a910b207240e0803b001e12b411a8092808700344b586dd06aa2e840398751152a00344d6804301760dcc2c782cd1d7e3b0c54985c709fe1afa011c0230e7d03ce0df80f2820b227c0074103a1421342080c139055e04542e588a70a4e198a03bc8c3053d00ee1ff803a805301cc03b40178052005a05bc323016d03fe45385608123076c04840f58bd21aa415e40e988960e0a072c2d925dd038ea068afa81b70fa406640cf92b24cba01dc0bd019e02f408486bd0076073405e8ac30ad6229c27f92b908461bec3018ad50112119a01dc0bd095100ce06d803b00663b2a06fc6cd0c5a2c4a06dcbd51efd035636788a7255e018c01640cf8ebe12a205fc0d508b204141e840b9941a02e495740b580e62a52057c02f01990006284800080e301c414140a9815e4bba050c5fd1559015602a82b10a62272a04fc8a710b200f43a6409382fe2c2448283e70af90226687827c80e301e40f94059914e30ca021c09f014226b2017c02f008619e442e4043805e04e402380ed00060ae415283a30086091c12b828910ba02f40078337152e12b2017c04701da00bc02386790cb2)))) (q (q (ReplayFast.packedGroup 6 0x2d5c063801d0dba00ac592821f052e2d8412281ed01f62ce4162803d16be129c3ad8071000201248068fa70bfe17d4003828f1a36156c0258330809300ac06682bf10c600cc12281ed01f64b6a01ec86300660334453865918721112019c0cd10c649ac4af8b6115de00cc01f80fb167204044e083c3028200f45af875b013500f604382be80670afc19480cd10c6196445382bf1246050c0198b3904ae47ac12640338066270457780cd24d62d5c0158b2512be2d845b28141038619bc06387530e062e8c50d8b5f0b262d6a019caef019a218c9358b57003a00ac019800d094e20b4062403384ae1254261402b857e218c06688a7006600ac01e93d880670c8c15f40058fae0012015c1ed040a016a014ca89019a002c0b480bd237e009400480cd03aa483434b836b00f500965b28b3915de2c940ce8b628037177c02440018052002c80e803300020a141478fdf208a006c560829927aa3ee2000c033005200ac030800b01da000412280252602475c57b848a806700a401580ed0d0e41ec000829708de017414280671d9500ae83d800100520144032802b001603b480e846f05120a148228f7f08e200cc07682eb15de08cc30d81e88057014483d806500563b2a033c2c11efd00ae015802900ce3dfc11f828f203a411400d8afc80cf0a5c160406580a20004014805d81da1dfa028c02900164074028828f208a2dfc00dc2ed00363cb2028c00b005609147bf800b203a00a4076800116fe0bbc7968ac50a1900ae0018001805602f4028800111b10146000802900a202f407680da80a3014480e800116fe00ac1c282411efe0bbc1708f2d1ff642fc934863d062100ae000802a80a30004121802b87d210040664001801600ac850800080570004120802900020a44832829700020fa400d8f2d005207b410f901d00e608dc7dc80fb26ae1ecc3f68d3901da41140af92d505da0da2000d29d052e419445380731efe00ac028821f00de019483d847107d2002c80e805d1e5a05744de907720ea1b8c000405da0f600a403984cf0f4621a402e40658102014202ec28b26623f7c43c906a80a300ac01480ed0eae00ba015c00b00ba3dfc80e822d005628dc014805101da4684017405180a241ea015cf7f203a08b40198073010241ec028802a80bb3dfc80e822d006601cc36e802b01024a740398f7f0066407411686dd005601747bf901d045a419449989f480bb00a40768055810202f415f402ba0ca41ec1f480a0805300a402e802b0016407483d90770dc629ba014c0ad00ba00a4394830720ee01541b9904480bb00ac3948af50cd501463719076805300ac005901d005201cc0ad81011e5a01f47bf847100ba0bbc02880d120ea03843598ffa80bb011c015800b203a19ac0808f2d0e522bdc0ad821f00e63dfc177805d0f5607d48c881068057011c11e8029808e1ca4032824100ce0a9415481a7036a034c046824324d60a5c4538f7f1f72087c80e91f920ca4d5c3d990d30f9a1e8c0148f2d007e00ac4de8ffb120241d2033c28d00cb011c02fc00b11e9013612580fb0d45010e1b7824b095900d6564895d1689008e011802c805703bc0ee802385be0a8a00fc245008d00765b0847d12bd004e092807500ee008c078802b14b64592005c00b149e4d0c033400b80ca0ca4005801301da022c032823f01da4bbc005885d01da0194009801f0ec222f401a80090e6a02f400e86610d0e0fa401980cd052e4a6c15387c306c100d600e885d01da019405e86870522076414983e9014e017c066401fa3b6013200ec00b10ba03b400980bd003e1d7400e825f0d4a20c433986bc803f002c07691b32295002e00981010086004c00f800b006a007c021800b08aa004c032891b0639010e076829300fd002e42e8661002619dc04c923710ba007c34b86770016099a00fc85d017a03b400f81d9051646c406d801301da007c059829310ba019405e8c2b213a229c0318c3b0086020c099851b00d2307a03fc85d00ca007c34b86770652099a034c4bf0f5e146200fc85d003e019405e8831213a004c034807f0792020e05f8133063901a6009885d00d2072433b80bd059e22e41d280da80ff21744538c1f00260404330801d00ca0f442bc8125063a0b5ca0a859d0992328a034c0cb013a4a7200fc85d0cee14e416e401d803e0074453824d00c9019e45386b904de1af2009c1390025013625083088027019c1e080690026217403380ed00ca02f402683e9069e009429c911e809b013403dc0bd019a4e1c0c0895f13822bbc5b18b5f16ca121c9ee401380260192033c06700d3019442e8209095d019e1e3885d00ce04dc1b980bd1512236c822905907ce4152033c3c725dd01962b8806700ca01a4006837280cf019c4538065017a018434780690ec2198404f873b213a0c040e6800d06860dbc2b5818904f60064108832a80cf229c03280bd00c21a3c03487610cc2027c84e8289060244ac00683430ad603641744065817a011c03380690ec21984030868f093601fc08b830100d242843ab856b0c3a04cc09d8295231e019404183490701019e0238061008e0c04034849b00ce01a424d90a10d1e0a541358301026619840348761114e02ac0fd807b183e0cac06f871f09e901fe006806880f71b540e7888e80d32174023806900f61a5c076807f04cd) (ReplayFast.packedGroup 5 0xb4042827d012d00260018008801b001c335400987d20002003c0090cee001c0078467001a229c005808904d5003e329800d0d2e229c00486770016003a006c0bd0012001c306938101da000400383d500190026008804700f2000400483d5000e02f4006d2ef07d100261ea8011000e1a549e384a100ae033c006800900e6250a008c013078203b40038001017a0fa2003c011000e02b2008c0bd0016004452a86bf0e461ae2008c017000f001c05e88a7001603b433085270006087c009883118560044122828500e20a44031801523660f4200ac04512ca229c44e8687024a162c1ba801b011e0d34125905700a6065a008c0bd0006004c615866101da229c005861300da475c9968c1f0cee01d4008858b099a0872008d207025e004487e40138016229c330868f0d2e003e2938266800f02f4003800f00c2011c007c079000e02f400a801323ae003c61591648027004c00ac007017a0a3c03e8c2b002a005e9a1920a800f02f4003800300160fd4342920b048a0a3c9a1400780061a5c05e801702360fd400a840b001e43f40038668802b00548b240178dae229c3698c1f0cd2195400580bd0db60fd459188f4802b005428786970236002c05e87c90489005605e801500160a3c1228060802b002c05e801503de007a00ac0bd00bd004e00580bd0489003e28880bd114e002c309806d265a003c4398036801f002c00386610129001e005824505122c8a002c3e9080200060058001019a00a402388a7000a43b489581b501a6091c12b8055001e0ecc19b4005800200a4003861d0009001e00080cd0cf200a402380bd0032229c3b0909d001a1984004932d133e001c3028705002a257c5b28b5713822d6c5928b81023a02ac5118b5c800f08444e44005819a00040148047017a018423486790032229c5138b6316ca2d7c0028b2514ba083c01f810b04fa27048f480271671001617a831b21920054a108a610076084c60f4001800200ac012800116c600145af800b005621d400a9421024a230c4af847310c60afc06688a704ae11bc0378cfd0766202a002c001005621d40058863057e0334453800d039a00949288015000a2e040098592800b229c0aa90c325c900060038b3912be0004006801716ca11cc0e3870300124b548f04001800e2ce400081f700562c94302895f019a27040e18141003a00141628aee803b0334000829d15de257c4e081c3000e2ce443182bf019a2d845b28753118e2282002c46f236224cc5ab8b5b018e1b2408e800505fd001e0668863057e49445ab801d009e2bbc4e08b650f62021c5af4001857e0ca415f886300662bbc4af80cd24d6)) (q (ReplayFast.packedGroup 4 0x234425483a6803f030c00ec00f0489006e00380388033001c46c4003800e2364005800301ae49ac00c801b02b1006610880190711006e00d800324d6007400380a4803b1d7c4db91670355000e00d8007008e4c848b380030ebe26dc4fe825b0cc5000e0038047000603b425340038006006c00380e50009006e01780070145006645380f4802f229c05c4015914e04b2009c8a7091d003e00c882d00164c8492180070026010400a8021081609f4154808500022dfc111800f096e1d7c07286cd080606e425683590069003e000882d0016490c003801300820054010840b001e013400b400f8002003c009800b00820054416801924860084205827d26420aa422483ad000e05b41119431171e013456e81c50d92047429280a911b6490421d400f905a002c00c90a100de004c00794168033000400380130016010400a924300424284037882d0816229c35f9329236601342bc83d1002f02a42564015808234e2009cd3f00020404098804108162b1490e879d225e004c08c86bd1ace1a94611814f2416010a009d14f00de1e7490e8139026a040402088a70a0204440488023019203fc003830b04962b74111803516fe05b446d8027033a2e3c9fc9180802328bc8eb824480134cb425382450011003e97484c114aa229c0208d1b147a) (q (ReplayFast.packedGroup 3 0x416c896d0ebe09e466c81cd0ebe001c00585cf2572140403591928003003400d80a901860014000800300ea003c00d80ed000e002c0089417018600740048ac50d4e243c97486131b02004c02c400f81da003a000c0ed000e0054323800709520064000401581da002c00f801701da001c2548001018601d41d483e9265a475c036861326022c8c010821d025619542f884cd0029008634193e4802f03b4000802301da001c00b84a90033154c00c810d005d005e07680070952002c0768023003a082c05b8075237e0ea4076800b07d20f4445d910f0042005a011c0ed000e00c405b8646804303b4003932d0a1a) (ReplayFast.packedGroup 0 0x3932b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33035 : (runProg 6 (evenMask 217) (s33035,get4 s33035 0) p33035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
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
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h24 h32 h68 h72 h76 h88 h90 h96 h102 h108 h118 h122 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7597,(R u1 Z3 1)⟩,⟨Z940,Z5193,Z940,Z940⟩,⟨(R Z1865 u108 108),Z5817,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2610 49),Z6546,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,Z7773,(R u1 Z201 1)⟩,⟨Z1093,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1093,Z1093⟩,⟨Z2042,(R Z6082 u108 108),Z2042,Z2042⟩,⟨(R u127 Z2850 127),Z6691,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z478,Z4565,Z478,Z478⟩,⟨Z1369,(R (R (R (R Z5541 u32 32) u90 90) u96 96) u126 126),Z1369,Z1369⟩,⟨(R u122 Z2181 122),Z6211,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3127 63),Z7097,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z713,(R (R Z4868 u72 72) u102 102),Z713,Z713⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5732 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2361,Z6410,Z2361,Z2361⟩,⟨Z3395,Z7251,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3683,(R Z7647 u108 108),(R u65 Z26 65)⟩,⟨(R u24 Z971 24),(R (R Z5236 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1920 u102 102),(R Z5856 u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2668,Z6575,Z2668,Z2668⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨Z1171,Z5376,Z1171,Z1171⟩,⟨(R (R Z2078 u72 72) u102 102),Z6112,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u49 Z2932 49),Z6914,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4764 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5581 u90 90),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2244,Z6248,Z2244,Z2244⟩,⟨(R u63 Z3232 63),Z7121,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4897 u72 72) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,(R (R (R Z5749 u32 32) u96 96) u126 126),Z1737,Z1737⟩,⟨(R Z2397 u126 126),Z6438,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3465,(R Z7284 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,Z7682,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),Z5271,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1983,Z6032,Z1983,Z1983⟩,⟨(R Z2695 u114 114),(R Z6610 u108 108),(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨Z300,Z4242,Z300,Z300⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R (R Z5420 u32 32) u90 90) u96 96),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2113,Z6146,Z2113,Z2113⟩,⟨Z3018,(R Z6987 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),(R Z4789 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R (R Z5658 u32 32) u96 96),Z1482,Z1482⟩,⟨Z2312,(R Z6275 u108 108),Z2312,Z2312⟩,⟨(R u127 Z3256 127),Z7178,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z758,(R (R Z5138 u32 32) u96 96),Z758,Z758⟩,⟨Z1797,Z5768,Z1797,Z1797⟩,⟨Z2477,(R Z6476 u108 108),Z2477,Z2477⟩,⟨Z3525,Z7379,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3767,Z7727,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1063,Z5294,Z1063,Z1063⟩,⟨Z2025,Z6059,Z2025,Z2025⟩,⟨(R u118 Z2783 118),Z6642,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4514 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1290,Z5486,Z1290,Z1290⟩,⟨Z2140,Z6182,Z2140,Z2140⟩,⟨Z3088,(R Z7017 u108 108),Z3088,Z3088⟩⟩,⟨⟨Z689,(R (R (R (R Z4850 u32 32) u72 72) u96 96) u102 102),Z689,Z689⟩,⟨Z1517,(R (R Z5714 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2344,Z6320,Z2344,Z2344⟩,⟨(R u127 Z3298 127),(R Z7222 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z875,(R Z5159 u102 102),Z875,Z875⟩,⟨Z1826,(R Z5791 u102 102),Z1826,Z1826⟩,⟨(R u49 Z2524 49),(R Z6515 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3587,Z7450,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R Z7613 u108 108),(R u1 Z8 1)⟩,⟨Z950,(R (R Z5211 u32 32) u96 96),Z950,Z950⟩,⟨Z1879,Z5825,Z1879,Z1879⟩,⟨(R u113 Z2624 113),(R Z6551 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R Z7788 u108 108),(R u65 Z226 65)⟩,⟨(R u118 Z1111 118),(R (R Z5363 u32 32) u96 96),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2046,Z6087,Z2046,Z2046⟩,⟨(R u24 Z2878 24),Z6891,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4610 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1382,(R Z5547 u90 90),Z1382,Z1382⟩,⟨Z2191,(R Z6216 u108 108),Z2191,Z2191⟩,⟨(R u127 Z3162 127),Z7104,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,(R (R Z4873 u72 72) u102 102),Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5737 u32 32) u96 96) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2365,Z6418,Z2365,Z2365⟩,⟨Z3417,Z7258,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z7657,(R u65 Z31 65)⟩,⟨(R u24 Z977 24),(R (R (R Z5259 u32 32) u96 96) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1926,Z5863,Z1926,Z1926⟩,⟨Z2672,(R Z6582 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z270,(R (R (R Z4008 u32 32) u72 72) u96 96),Z270,Z270⟩,⟨(R Z1180 u88 88),(R Z5382 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6124,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6939,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4772 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1440 76),(R (R Z5601 u32 32) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2250,Z6255,Z2250,Z2250⟩,⟨(R u63 Z3237 63),Z7125,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5062 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5753 u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2401,Z6454,Z2401,Z2401⟩,⟨Z3493,Z7329,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R Z7692 u108 108),(R u65 Z68 65)⟩,⟨Z1025,(R Z5276 u126 126),Z1025,Z1025⟩,⟨Z2002,Z6038,Z2002,Z2002⟩,⟨Z2700,Z6615,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z315 15),Z4274,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1248,(R (R Z5443 u32 32) u96 96),Z1248,Z1248⟩,⟨Z2121,(R Z6151 u108 108),Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6993,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4796 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R (R (R Z5662 u32 32) u96 96) u126 126),Z1493,Z1493⟩,⟨Z2319,Z6280,Z2319,Z2319⟩,⟨(R u127 Z3260 127),Z7182,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5143 u32 32) u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,Z5774,Z1808,Z1808⟩,⟨Z2495,Z6495,Z2495,Z2495⟩,⟨Z3555,Z7392,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7738,(R u65 Z128 65)⟩,⟨Z1074,Z5301,Z1074,Z1074⟩,⟨Z2030,Z6064,Z2030,Z2030⟩,⟨(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),(R Z6655 u108 108),(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4528 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1296,(R Z5514 u90 90),Z1296,Z1296⟩,⟨Z2147,Z6190,Z2147,Z2147⟩,⟨(R Z3094 u58 58),Z7037,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z695,(R (R (R Z4854 u32 32) u72 72) u96 96),Z695,Z695⟩,⟨(R Z1526 u32 32),(R (R (R Z5718 u32 32) u96 96) u102 102),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2349,(R Z6330 u108 108),Z2349,Z2349⟩,⟨Z3324,Z7232,Z3324,Z3324⟩⟩,⟨⟨Z888,Z5166,Z888,Z888⟩,⟨Z1835,(R (R Z5795 u102 102) u126 126),Z1835,Z1835⟩,⟨(R u113 Z2534 113),Z6520,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3595,Z7571,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7633,(R u1 Z18 1)⟩,⟨Z961,(R (R (R Z5224 u32 32) u90 90) u96 96),Z961,Z961⟩,⟨Z1894,Z5838,Z1894,Z1894⟩,⟨(R u113 Z2635 113),Z6556,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,Z7800,(R u65 Z237 65)⟩,⟨(R u118 Z1121 118),(R (R Z5367 u32 32) u96 96),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2050,Z6092,Z2050,Z2050⟩,⟨Z2891,Z6902,Z2891,Z2891⟩⟩,⟨⟨(R u76 Z489 76),Z4658,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1392,(R Z5563 u90 90),Z1392,Z1392⟩,⟨Z2230,Z6222,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z7110,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z721,(R Z4879 u72 72),Z721,Z721⟩,⟨Z1712,(R (R Z5741 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2370,Z6423,Z2370,Z2370⟩,⟨Z3452,(R Z7267 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,(R Z7668 u108 108),(R u1 Z40 1)⟩,⟨Z985,(R (R Z5263 u32 32) u96 96),Z985,Z985⟩,⟨Z1933,Z5886,Z1933,Z1933⟩,⟨Z2680,Z6587,Z2680,Z2680⟩⟩,⟨⟨Z281,(R (R Z4148 u32 32) u96 96),Z281,Z281⟩,⟨(R u24 Z1186 24),Z5393,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2096,Z6131,Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z6971,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4776 u72 72),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1465,(R (R Z5606 u32 32) u96 96),Z1465,Z1465⟩,⟨Z2259,Z6260,Z2259,Z2259⟩,⟨(R u127 Z3248 127),Z7146,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5084,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1774,(R Z5757 u102 102),Z1774,Z1774⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6459,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3500,Z7339,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7702,Z88⟩,⟨Z1045,(R Z5281 u102 102),Z1045,Z1045⟩,⟨Z2007,Z6043,Z2007,Z2007⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6620,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4300,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,(R (R Z5456 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2130,Z6156,Z2130,Z2130⟩,⟨(R u127 Z3051 127),Z6998,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4810 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z5681,Z1497,Z1497⟩,⟨Z2329,Z6302,Z2329,Z2329⟩,⟨(R u63 Z3265 63),Z7190,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5147 u32 32) u96 96) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,Z5779,Z1815,Z1815⟩,⟨Z2504,Z6500,Z2504,Z2504⟩,⟨Z3564,Z7434,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3823,Z7744,(R u76 (R u68 Z176 68) 76)⟩,⟨(R u24 Z1078 24),Z5308,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2034,Z6071,Z2034,Z2034⟩,⟨(R u63 Z2826 63),Z6663,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4540 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1305,(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),Z1305,Z1305⟩,⟨Z2167,Z6196,Z2167,Z2167⟩,⟨(R u122 Z3099 122),Z7046,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z704,(R (R (R (R Z4858 u32 32) u72 72) u96 96) u126 126),Z704,Z704⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R (R Z5722 u32 32) u96 96) u102 102),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z2353,Z6336,Z2353,Z2353⟩,⟨Z3328,Z7239,Z3328,Z3328⟩⟩,⟨⟨(R Z913 u114 114),Z5173,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1848 68),(R (R Z5801 u102 102) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2538 113),Z6535,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3620,Z7581,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z7643,(R u65 Z22 65)⟩,⟨Z966,(R Z5228 u90 90),Z966,Z966⟩,⟨Z1913,Z5848,Z1913,Z1913⟩,⟨Z2662,Z6570,Z2662,Z2662⟩⟩,⟨⟨Z247,Z3880,Z7819,Z247⟩,⟨(R u24 Z1130 24),(R (R Z5371 u32 32) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2062,Z6106,Z2062,Z2062⟩,⟨Z2902,Z6909,Z2902,Z2902⟩⟩,⟨⟨(R Z510 u90 90),Z4696,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1398,(R Z5573 u90 90),Z1398,Z1398⟩,⟨(R Z2238 u108 108),Z6236,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3200 u58 58),Z7115,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4890 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1733,(R (R Z5745 u32 32) u96 96),Z1733,Z1733⟩,⟨Z2381,(R Z6430 u108 108),Z2381,Z2381⟩,⟨Z3460,Z7274,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,Z7674,(R u1 Z44 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5267 u32 32) u96 96) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,Z5911,Z1942,Z1942⟩,⟨Z2691,Z6592,Z2691,Z2691⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4210 u32 32) u96 96),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1194 24),(R Z5411 u126 126),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2108,Z6139,Z2108,Z2108⟩,⟨(R (R u122 (R (R Z3013 u90 90) u114 114) 122) u126 126),(R Z6977 u108 108),(R (R u122 (R (R Z3013 u90 90) u114 114) 122) u126 126),(R (R u122 (R (R Z3013 u90 90) u114 114) 122) u126 126)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4781 u72 72),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1478,(R (R Z5653 u32 32) u96 96),Z1478,Z1478⟩,⟨(R Z2266 u12 12),Z6270,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3252 127),Z7173,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1788,Z5761,Z1788,Z1788⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6466,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3519,Z7355,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,Z7715,(R u1 Z104 1)⟩,⟨Z1052,Z5288,Z1052,Z1052⟩,⟨Z2016,Z6054,Z2016,Z2016⟩,⟨(R u113 Z2739 113),(R Z6636 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z349 u72 72),Z4354,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1283 u90 90),(R (R Z5460 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2135,Z6170,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z7009,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,(R (R (R Z4825 u72 72) u90 90) u126 126),Z669,Z669⟩,⟨Z1506,(R (R Z5710 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2340,Z6312,Z2340,Z2340⟩,⟨(R u63 Z3270 63),Z7195,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5151,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1820,Z5784,Z1820,Z1820⟩,⟨(R u49 Z2511 49),Z6506,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3578,(R Z7439 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3830,Z7750,(R u76 (R u68 Z187 68) 76)⟩,⟨Z1084,(R (R Z5316 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2038,Z6076,Z2038,Z2038⟩,⟨(R u127 Z2841 127),(R Z6676 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4550 u32 32) u96 96) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1344,Z1344⟩,⟨Z2171,Z6203,Z2171,Z2171⟩,⟨(R u122 Z3110 122),Z7057,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z708,(R Z4862 u72 72),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5727 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2357,Z6402,Z2357,Z2357⟩,⟨Z3375,Z7245,Z3375,Z3375⟩⟩,⟨⟨Z922,Z5179,Z922,Z922⟩,⟨Z1856,(R Z5808 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2551 49),Z6540,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3637,Z7589,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7598,(R u1 Z4 1)⟩,⟨Z941,(R (R Z5197 u32 32) u96 96),Z941,Z941⟩,⟨Z1871,Z5819,Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z6547,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R Z7777 u108 108),(R u1 Z213 1)⟩,⟨Z1108,(R Z5333 u90 90),Z1108,Z1108⟩,⟨Z2043,(R Z6083 u108 108),Z2043,Z2043⟩,⟨(R u127 Z2852 127),Z6692,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4574,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1371,(R (R Z5542 u90 90) u102 102),Z1371,Z1371⟩,⟨(R u122 Z2182 122),Z6212,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3128 63),Z7100,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z714,(R (R Z4870 u72 72) u102 102),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5734 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2362,Z6411,Z2362,Z2362⟩,⟨Z3397,(R Z7252 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,Z7649,(R u65 Z28 65)⟩,⟨Z972,(R (R Z5247 u32 32) u96 96),Z972,Z972⟩,⟨(R Z1922 u102 102),Z5857,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2669,Z6576,Z2669,Z2669⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R Z1176 u88 88),Z5378,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6118,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6929,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4765 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1428 76),(R (R Z5587 u32 32) u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2245,Z6250,Z2245,Z2245⟩,⟨(R u63 Z3233 63),Z7122,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4898 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1753,(R (R Z5750 u32 32) u96 96),Z1753,Z1753⟩,⟨(R (R Z2398 u102 102) u126 126),Z6440,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3488,Z7287,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,Z7688,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z5273,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1989,Z6034,Z1989,Z1989⟩,⟨(R Z2696 u114 114),(R Z6611 u108 108),(R Z2696 u114 114),(R Z2696 u114 114)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4250 u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,(R Z5424 u90 90),Z1235,Z1235⟩,⟨Z2115,Z6147,Z2115,Z2115⟩,⟨(R u63 Z3019 63),Z6988,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4790 u72 72) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,(R (R Z5659 u32 32) u96 96),Z1483,Z1483⟩,⟨Z2313,(R Z6276 u108 108),Z2313,Z2313⟩,⟨(R u127 Z3257 127),Z7179,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1798,Z5769,Z1798,Z1798⟩,⟨Z2478,Z6480,Z2478,Z2478⟩,⟨Z3546,Z7380,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3773,Z7733,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,Z5296,Z1070,Z1070⟩,⟨Z2027,Z6060,Z2027,Z2027⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),Z6643,(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4516 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1291,Z5499,Z1291,Z1291⟩,⟨Z2141,Z6184,Z2141,Z2141⟩,⟨Z3091,Z7018,Z3091,Z3091⟩⟩,⟨⟨Z690,(R (R (R Z4851 u32 32) u72 72) u96 96),Z690,Z690⟩,⟨Z1518,(R (R Z5715 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2345,Z6326,Z2345,Z2345⟩,⟨Z3317,Z7224,Z3317,Z3317⟩⟩,⟨⟨Z885,(R Z5160 u102 102),Z885,Z885⟩,⟨Z1829,(R Z5792 u102 102),Z1829,Z1829⟩,⟨(R u113 Z2530 113),(R Z6516 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,Z7465,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,Z7614,(R u1 Z9 1)⟩,⟨Z951,Z5216,Z951,Z951⟩,⟨Z1885,(R Z5827 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2632 113),(R Z6552 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,Z7797,(R u65 Z227 65)⟩,⟨(R u118 Z1112 118),(R (R (R Z5364 u32 32) u96 96) u102 102),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2047,Z6088,Z2047,Z2047⟩,⟨(R Z2880 u54 54),Z6895,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z484,Z4634,Z484,Z484⟩,⟨Z1388,(R (R Z5553 u90 90) u102 102),Z1388,Z1388⟩,⟨Z2212,Z6218,Z2212,Z2212⟩,⟨(R u127 Z3163 127),Z7107,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,(R Z4876 u72 72),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5738 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2366,Z6419,Z2366,Z2366⟩,⟨Z3418,(R Z7260 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,Z7660,(R u65 Z32 65)⟩,⟨Z979,(R (R Z5260 u32 32) u96 96),Z979,Z979⟩,⟨Z1928,Z5864,Z1928,Z1928⟩,⟨Z2673,(R Z6583 u108 108),Z2673,Z2673⟩⟩,⟨⟨Z271,(R (R Z4014 u72 72) u102 102),Z271,Z271⟩,⟨Z1181,(R Z5386 u102 102),Z1181,Z1181⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6941 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4773 u32 32) u72 72) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5602 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2253,Z6256,Z2253,Z2253⟩,⟨(R u63 Z3239 63),Z7129,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5063,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5754 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6455,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3495,Z7332,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3745,Z7694,(R u65 Z69 65)⟩,⟨Z1037,(R Z5277 u102 102),Z1037,Z1037⟩,⟨Z2003,Z6039,Z2003,Z2003⟩,⟨(R u49 Z2717 49),Z6616,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4276,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1259,(R Z5445 u102 102),Z1259,Z1259⟩,⟨Z2122,(R Z6152 u108 108),Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6994,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4802 u32 32) u72 72) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,(R Z5663 u102 102),Z1494,Z1494⟩,⟨Z2326,Z6282,Z2326,Z2326⟩,⟨(R u127 Z3261 127),(R Z7183 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5144 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1812,Z5775,Z1812,Z1812⟩,⟨(R Z2501 u108 108),Z6496,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3557,Z7413,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,Z7741,(R u65 Z129 65)⟩,⟨Z1075,(R Z5302 u126 126),Z1075,Z1075⟩,⟨Z2031,Z6067,Z2031,Z2031⟩,⟨(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),(R Z6656 u108 108),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4532 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1299,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1299,Z1299⟩,⟨Z2149,Z6192,Z2149,Z2149⟩,⟨(R Z3095 u58 58),Z7041,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z696,(R (R (R Z4855 u32 32) u72 72) u96 96),Z696,Z696⟩,⟨Z1534,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1534,Z1534⟩,⟨Z2350,(R Z6331 u108 108),Z2350,Z2350⟩,⟨Z3325,(R Z7233 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z889,Z5167,Z889,Z889⟩,⟨(R Z1843 u4 4),(R Z5796 u102 102),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2535 113),Z6522,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3596,(R Z7573 u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7636,(R u65 Z19 65)⟩,⟨Z962,(R Z5225 u90 90),Z962,Z962⟩,⟨Z1896,Z5839,Z1896,Z1896⟩,⟨(R u113 Z2636 113),Z6558,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3877,Z7805,(R u65 Z238 65)⟩,⟨(R u118 Z1122 118),(R (R Z5368 u32 32) u96 96),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2053,Z6102,Z2053,Z2053⟩,⟨(R u118 Z2896 118),Z6905,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4678,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1393,(R Z5566 u90 90),Z1393,Z1393⟩,⟨Z2235,Z6223,Z2235,Z2235⟩,⟨(R Z3175 u126 126),Z7111,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z722,(R Z4880 u72 72),Z722,Z722⟩,⟨Z1723,(R (R (R Z5742 u32 32) u96 96) u126 126),Z1723,Z1723⟩,⟨Z2373,Z6424,Z2373,Z2373⟩,⟨Z3455,Z7268,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,Z7669,(R u1 Z41 1)⟩,⟨(R u24 Z988 24),(R (R Z5264 u32 32) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1935,Z5890,Z1935,Z1935⟩,⟨Z2681,Z6588,Z2681,Z2681⟩⟩,⟨⟨Z290,Z4174,Z290,Z290⟩,⟨(R u24 Z1188 24),Z5404,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2104,Z6132,Z2104,Z2104⟩,⟨(R u113 Z2958 113),Z6972,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4778 u72 72),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1469,(R (R (R Z5607 u32 32) u96 96) u126 126),Z1469,Z1469⟩,⟨Z2263,Z6262,Z2263,Z2263⟩,⟨(R u127 Z3249 127),Z7149,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5090,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R Z5758 u102 102),Z1783,Z1783⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6460,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3503,Z7340,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7707 u108 108),(R u1 Z100 1)⟩,⟨Z1046,(R Z5282 u102 102),Z1046,Z1046⟩,⟨Z2009,Z6044,Z2009,Z2009⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6631,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4326 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1277,(R (R Z5457 u32 32) u96 96),Z1277,Z1277⟩,⟨Z2131,Z6158,Z2131,Z2131⟩,⟨(R u127 Z3056 127),Z7001,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z4815 u32 32) u72 72) u90 90) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,Z5683,Z1499,Z1499⟩,⟨Z2330,Z6306,Z2330,Z2330⟩,⟨(R u63 Z3266 63),Z7191,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5148 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z5780,Z1817,Z1817⟩,⟨(R Z2505 u108 108),Z6502,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3572,Z7435,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3827,Z7745,(R u68 Z177 68)⟩,⟨(R u24 Z1079 24),(R Z5313 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2035,Z6072,Z2035,Z2035⟩,⟨(R u127 Z2834 127),Z6664,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4544 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1311 u58 58),(R (R (R Z5534 u32 32) u90 90) u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u122 Z2168 122),Z6198,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3101 122),Z7047,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z705,(R (R Z4859 u72 72) u102 102),Z705,Z705⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z5723 u32 32) u96 96) u102 102),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨Z2354,Z6338,Z2354,Z2354⟩,⟨Z3345,Z7241,Z3345,Z3345⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5174,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1850,(R Z5802 u102 102),Z1850,Z1850⟩,⟨(R (R u113 Z2540 113) u114 114),Z6536,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3632,(R Z7583 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7644,(R u65 Z23 65)⟩,⟨Z967,(R Z5229 u90 90),Z967,Z967⟩,⟨Z1917,(R Z5849 u126 126),Z1917,Z1917⟩,⟨Z2664,Z6571,Z2664,Z2664⟩⟩,⟨⟨Z260,Z3881,(R Z7823 u108 108),Z260⟩,⟨Z1142,(R (R (R Z5372 u32 32) u96 96) u126 126),Z1142,Z1142⟩,⟨Z2064,Z6107,Z2064,Z2064⟩,⟨(R Z2910 u88 88),Z6910,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z512,(R Z4751 u72 72),Z512,Z512⟩,⟨Z1403,(R Z5574 u90 90),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6242,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3201 u54 54),Z7118,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4891 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1734,(R (R (R Z5746 u32 32) u96 96) u126 126),Z1734,Z1734⟩,⟨Z2387,(R Z6432 u108 108),Z2387,Z2387⟩,⟨Z3462,Z7275,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,Z7675,(R u1 Z45 1)⟩,⟨Z1005,(R Z5268 u102 102),Z1005,Z1005⟩,⟨(R Z1948 u54 54),Z5918,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2692,Z6603,Z2692,Z2692⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4218 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1195 24),Z5412,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2109,Z6140,Z2109,Z2109⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),Z6979,(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4782 u72 72),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1479,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1479,Z1479⟩,⟨(R Z2267 u12 12),Z6271,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3253 127),Z7175,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5110 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1789,Z5762,Z1789,Z1789⟩,⟨Z2454,Z6468,Z2454,Z2454⟩,⟨Z3521,Z7359,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3763,(R Z7718 u108 108),(R Z113 u4 4)⟩,⟨Z1053,Z5289,Z1053,Z1053⟩,⟨Z2019,Z6055,Z2019,Z2019⟩,⟨(R u113 Z2743 113),Z6638,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1285 u90 90),(R (R Z5461 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨(R u127 Z3063 127),(R Z7011 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,(R (R (R Z4827 u32 32) u72 72) u96 96),Z671,Z671⟩,⟨Z1507,(R (R Z5711 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2341,Z6315,Z2341,Z2341⟩,⟨(R u63 Z3272 63),(R Z7197 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5152,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1821,(R Z5785 u126 126),Z1821,Z1821⟩,⟨(R u49 Z2514 49),Z6510,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3579,Z7440,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3854,Z7751,(R (R u68 Z190 68) u72 72)⟩,⟨(R u24 Z1087 24),Z5317,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2039,Z6078,Z2039,Z2039⟩,⟨(R u127 Z2846 127),(R Z6679 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4552 u32 32) u96 96) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1364,Z1364⟩,⟨(R u122 Z2172 122),Z6204,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3112 122),Z7065,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z710,(R Z4863 u72 72),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5728 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2358,Z6404,Z2358,Z2358⟩,⟨Z3378,Z7248,Z3378,Z3378⟩⟩,⟨⟨Z934,Z5183,Z934,Z934⟩,⟨(R u68 Z1857 68),(R (R Z5810 u102 102) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2594,Z6542,Z2594,Z2594⟩,⟨Z3639,Z7590,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z7600 u108 108),(R u1 Z5 1)⟩,⟨Z948,Z5205,Z948,Z948⟩,⟨Z1873,Z5823,Z1873,Z1873⟩,⟨(R u113 Z2622 113),Z6548,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,Z7778,(R u65 Z221 65)⟩,⟨(R u118 Z1109 118),(R (R Z5341 u32 32) u96 96),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2044,(R Z6084 u108 108),Z2044,Z2044⟩,⟨Z2855,Z6889,Z2855,Z2855⟩⟩,⟨⟨(R Z481 u12 12),(R Z4593 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1375,(R Z5544 u90 90),Z1375,Z1375⟩,⟨(R Z2184 u108 108),(R Z6214 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3136 63),Z7101,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z715,(R (R Z4871 u72 72) u102 102),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5735 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2363,Z6412,Z2363,Z2363⟩,⟨Z3399,Z7253,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R Z7655 u108 108),(R u65 Z29 65)⟩,⟨Z974,Z5248,Z974,Z974⟩,⟨Z1923,Z5858,Z1923,Z1923⟩,⟨Z2670,Z6579,Z2670,Z2670⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨(R Z1177 u88 88),Z5379,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6120,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6935,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4768 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1429,(R (R Z5598 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2247,Z6252,Z2247,Z2247⟩,⟨(R u63 Z3234 63),(R Z7123 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5058,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R (R Z5751 u32 32) u96 96) u126 126),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R (R Z2399 u102 102) u126 126),Z6450,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3489,Z7304,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7690,(R u65 Z66 65)⟩,⟨(R Z1018 u88 88),Z5274,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1999,Z6035,Z1999,Z1999⟩,⟨(R Z2697 u114 114),(R Z6612 u108 108),(R Z2697 u114 114),(R Z2697 u114 114)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4270 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,Z5431,Z1236,Z1236⟩,⟨Z2116,Z6148,Z2116,Z2116⟩,⟨(R u63 Z3024 63),Z6989,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4791 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,(R (R Z5660 u32 32) u96 96),Z1491,Z1491⟩,⟨Z2316,Z6278,Z2316,Z2316⟩,⟨(R u127 Z3258 127),Z7180,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5141 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1799,Z5770,Z1799,Z1799⟩,⟨Z2479,Z6482,Z2479,Z2479⟩,⟨Z3547,Z7385,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7734,(R u65 Z126 65)⟩,⟨Z1071,Z5298,Z1071,Z1071⟩,⟨Z2028,Z6062,Z2028,Z2028⟩,⟨(R (R u118 (R Z2801 u114 114) 118) u126 126),Z6644,(R (R u118 (R Z2801 u114 114) 118) u126 126),(R (R u118 (R Z2801 u114 114) 118) u126 126)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1293,(R Z5502 u126 126),Z1293,Z1293⟩,⟨Z2143,Z6186,Z2143,Z2143⟩,⟨(R Z3092 u58 58),Z7019,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z691,(R (R (R Z4852 u32 32) u72 72) u96 96),Z691,Z691⟩,⟨Z1519,(R (R (R Z5716 u32 32) u96 96) u126 126),Z1519,Z1519⟩,⟨Z2347,Z6327,Z2347,Z2347⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩,⟨⟨Z886,(R Z5161 u102 102),Z886,Z886⟩,⟨Z1830,(R Z5793 u102 102),Z1830,Z1830⟩,⟨(R u113 Z2531 113),Z6518,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3591,(R Z7469 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3656,Z7615,(R u1 Z10 1)⟩,⟨Z952,Z5219,Z952,Z952⟩,⟨Z1886,Z5828,Z1886,Z1886⟩,⟨(R u113 Z2633 113),Z6554,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z7798 u108 108),(R u65 Z232 65)⟩,⟨Z1119,(R (R Z5365 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2048,Z6090,Z2048,Z2048⟩,⟨(R u118 Z2886 118),Z6898,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R Z485 u12 12),Z4636,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1389,(R Z5560 u90 90),Z1389,Z1389⟩,⟨Z2214,Z6219,Z2214,Z2214⟩,⟨(R u127 Z3164 127),Z7108,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R Z4877 u72 72),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5739 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2367,Z6420,Z2367,Z2367⟩,⟨Z3420,Z7262,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,(R Z7662 u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z981 24),(R (R Z5261 u32 32) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1929,(R Z5865 u126 126),Z1929,Z1929⟩,⟨Z2678,(R Z6584 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z272,(R Z4034 u72 72),Z272,Z272⟩,⟨(R u24 Z1183 24),(R Z5387 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2084,Z6128,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6961,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4774 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R (R Z5604 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2254,Z6258,Z2254,Z2254⟩,⟨(R u63 Z3244 63),Z7130,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5077 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R Z5755 u102 102),Z1765,Z1765⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6456,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3496,Z7334,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,Z7698,(R u65 Z70 65)⟩,⟨Z1038,(R Z5278 u102 102),Z1038,Z1038⟩,⟨Z2004,Z6040,Z2004,Z2004⟩,⟨(R u49 Z2719 49),Z6618,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4278 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,(R (R Z5454 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2125,Z6154,Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R Z6996 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4804 u72 72) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R Z5675 u102 102),Z1495,Z1495⟩,⟨Z2327,Z6284,Z2327,Z2327⟩,⟨(R u127 Z3262 127),Z7184,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5145 u32 32) u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1813,Z5777,Z1813,Z1813⟩,⟨(R Z2502 u108 108),Z6498,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3559,Z7423,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,Z7742,(R u65 Z130 65)⟩,⟨Z1076,Z5304,Z1076,Z1076⟩,⟨Z2032,Z6068,Z2032,Z2032⟩,⟨Z2806,Z6659,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4536 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1300,(R Z5525 u90 90),Z1300,Z1300⟩,⟨Z2151,Z6194,Z2151,Z2151⟩,⟨Z3096,Z7042,Z3096,Z3096⟩⟩,⟨⟨Z697,(R (R (R Z4856 u32 32) u72 72) u96 96),Z697,Z697⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z5720 u32 32) u96 96) u102 102),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2351,(R Z6332 u108 108),Z2351,Z2351⟩,⟨Z3326,Z7235,Z3326,Z3326⟩⟩,⟨⟨Z902,Z5168,Z902,Z902⟩,⟨Z1845,(R Z5797 u102 102),Z1845,Z1845⟩,⟨(R u113 Z2536 113),Z6524,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3602,Z7574,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R Z7638 u108 108),(R u65 Z20 65)⟩,⟨Z964,(R (R Z5226 u90 90) u102 102),Z964,Z964⟩,⟨Z1897,Z5841,Z1897,Z1897⟩,⟨Z2645,Z6559,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R Z7809 u108 108),(R u65 Z239 65)⟩,⟨(R Z1123 u88 88),(R (R Z5369 u32 32) u96 96),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2056,Z6103,Z2056,Z2056⟩,⟨(R u118 Z2897 118),Z6906,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u76 Z498 76),Z4680,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1394,(R Z5567 u90 90),Z1394,Z1394⟩,⟨(R Z2236 u108 108),Z6224,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3198 u54 54) u58 58),Z7112,(R (R Z3198 u54 54) u58 58),(R (R Z3198 u54 54) u58 58)⟩⟩,⟨⟨Z723,(R Z4885 u72 72),Z723,Z723⟩,⟨Z1724,(R (R Z5743 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2375,Z6426,Z2375,Z2375⟩,⟨Z3456,Z7269,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7670,(R u1 Z42 1)⟩,⟨Z998,(R (R Z5265 u32 32) u96 96),Z998,Z998⟩,⟨Z1937,Z5902,Z1937,Z1937⟩,⟨Z2682,Z6590,Z2682,Z2682⟩⟩,⟨⟨(R Z294 u72 72),Z4190,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1189 24),Z5406,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2105,Z6135,Z2105,Z2105⟩,⟨(R u122 Z2994 122),Z6974,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4779 u72 72),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1470,(R Z5608 u102 102),Z1470,Z1470⟩,⟨(R Z2264 u12 12),Z6264,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3250 127),Z7154,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5091 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,(R Z5759 u102 102),Z1786,Z1786⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6462,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3505,Z7350,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R Z7713 u108 108),(R u1 Z101 1)⟩,⟨Z1048,(R (R Z5284 u102 102) u126 126),Z1048,Z1048⟩,⟨Z2010,Z6050,Z2010,Z2010⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6632,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4328 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R (R Z5458 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2133,Z6159,Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R Z7004 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4820 u72 72) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R (R (R Z5708 u32 32) u96 96) u102 102),Z1500,Z1500⟩,⟨Z2331,Z6310,Z2331,Z2331⟩,⟨(R u63 Z3267 63),Z7192,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5149,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,(R Z5782 u126 126),Z1818,Z1818⟩,⟨(R u49 Z2509 49),Z6503,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3574,Z7436,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3828,Z7748,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1081,Z5314,Z1081,Z1081⟩,⟨Z2036,Z6074,Z2036,Z2036⟩,⟨(R u127 Z2837 127),(R Z6674 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4546 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨Z2169,Z6199,Z2169,Z2169⟩,⟨Z3106,(R Z7048 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z706,(R Z4860 u72 72),Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5724 u32 32) u96 96) u102 102) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2355,Z6339,Z2355,Z2355⟩,⟨Z3372,(R Z7243 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5177 u126 126),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1851 68),(R Z5803 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2544 49),Z6538,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3633,Z7585,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7645,(R u65 Z24 65)⟩,⟨Z969,(R Z5231 u90 90),Z969,Z969⟩,⟨(R Z1918 u102 102),Z5853,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2666,Z6572,Z2666,Z2666⟩⟩,⟨⟨Z261,Z3882,(R Z7824 u108 108),Z261⟩,⟨Z1167,(R Z5373 u102 102),Z1167,Z1167⟩,⟨Z2073,Z6108,Z2073,Z2073⟩,⟨Z2912,(R Z6912 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4754 u72 72) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,(R Z5577 u90 90),Z1409,Z1409⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨(R (R Z3202 u54 54) u58 58),Z7119,(R (R Z3202 u54 54) u58 58),(R (R Z3202 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4894 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1735,(R (R Z5747 u32 32) u96 96),Z1735,Z1735⟩,⟨(R (R Z2395 u102 102) u126 126),Z6434,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3463,(R Z7278 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,(R Z7678 u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z5269,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨Z2693,Z6604,Z2693,Z2693⟩⟩,⟨⟨(R Z298 u102 102),Z4222,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1198 24),Z5413,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2110,Z6143,Z2110,Z2110⟩,⟨(R (R u122 (R (R Z3016 u90 90) u114 114) 122) u126 126),Z6982,(R (R u122 (R (R Z3016 u90 90) u114 114) 122) u126 126),(R (R u122 (R (R Z3016 u90 90) u114 114) 122) u126 126)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4784 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1480,(R (R Z5656 u32 32) u96 96),Z1480,Z1480⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z7176,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5116 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1791,Z5763,Z1791,Z1791⟩,⟨Z2465,Z6472,Z2465,Z2465⟩,⟨Z3522,Z7367,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3764,(R Z7723 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1057,Z5292,Z1057,Z1057⟩,⟨Z2022,Z6056,Z2022,Z2022⟩,⟨(R u113 Z2744 113),Z6639,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z375 u4 4),(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1286 u90 90),(R (R Z5462 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2137,Z6174,Z2137,Z2137⟩,⟨Z3071,Z7012,Z3071,Z3071⟩⟩,⟨⟨Z682,(R (R (R Z4838 u32 32) u72 72) u96 96),Z682,Z682⟩,⟨Z1509,(R (R Z5712 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2342,Z6316,Z2342,Z2342⟩,⟨(R u127 Z3295 127),Z7199,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5153,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1823,(R Z5789 u102 102),Z1823,Z1823⟩,⟨(R u49 Z2515 49),Z6512,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3582,Z7441,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z194,Z3858,Z7756,Z194⟩,⟨(R u24 Z1088 24),(R Z5318 u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2040,Z6079,Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R Z6680 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,(R Z4554 u102 102),Z455,Z455⟩,⟨Z1366,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1366,Z1366⟩,⟨(R u122 Z2179 122),Z6207,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3122 u108 108),Z7071,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z711,(R Z4864 u72 72),Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5729 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2359,Z6406,Z2359,Z2359⟩,⟨Z3380,Z7249,Z3380,Z3380⟩⟩,⟨⟨Z935,(R Z5186 u126 126),Z935,Z935⟩,⟨(R u68 Z1860 68),(R Z5811 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2597 49),Z6543,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,(R Z7592 u108 108),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7609,(R u1 Z6 1)⟩,⟨Z949,(R Z5208 u90 90),Z949,Z949⟩,⟨Z1874,Z5824,Z1874,Z1874⟩,⟨(R u113 Z2623 113),(R Z6550 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,Z7779,(R u65 Z225 65)⟩,⟨Z1110,(R (R Z5352 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2045,Z6086,Z2045,Z2045⟩,⟨Z2859,Z6890,Z2859,Z2859⟩⟩,⟨⟨(R Z482 u12 12),(R Z4606 u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1376,(R Z5545 u90 90),Z1376,Z1376⟩,⟨Z2189,(R Z6215 u108 108),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7102 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,(R (R Z4872 u72 72) u102 102),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5736 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2364,Z6416,Z2364,Z2364⟩,⟨Z3412,Z7254,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7656,(R u65 Z30 65)⟩,⟨(R u24 Z975 24),(R (R Z5258 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1925,(R Z5859 u126 126),Z1925,Z1925⟩,⟨Z2671,Z6580,Z2671,Z2671⟩⟩,⟨⟨Z269,(R (R (R Z4006 u32 32) u72 72) u96 96),Z269,Z269⟩,⟨(R Z1179 u88 88),Z5380,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2081 u72 72),Z6123,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6936,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4769 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2248,Z6254,Z2248,Z2248⟩,⟨(R u63 Z3235 63),Z7124,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5059 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1760 u102 102),(R (R (R Z5752 u32 32) u96 96) u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2400 u102 102) u126 126),Z6452,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3491,Z7325,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,Z7691,(R u65 Z67 65)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨Z2001,Z6036,Z2001,Z2001⟩,⟨(R Z2699 u114 114),Z6614,(R Z2699 u114 114),(R Z2699 u114 114)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4272 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1242,(R (R Z5432 u32 32) u96 96),Z1242,Z1242⟩,⟨Z2119,(R Z6150 u108 108),Z2119,Z2119⟩,⟨(R u63 Z3025 63),Z6992,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4795 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R (R Z5661 u32 32) u96 96),Z1492,Z1492⟩,⟨Z2318,Z6279,Z2318,Z2318⟩,⟨(R u127 Z3259 127),Z7181,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5142 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1800,Z5772,Z1800,Z1800⟩,⟨Z2494,Z6494,Z2494,Z2494⟩,⟨Z3553,(R Z7389 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R Z7736 u108 108),(R u65 Z127 65)⟩,⟨Z1072,Z5299,Z1072,Z1072⟩,⟨Z2029,Z6063,Z2029,Z2029⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),(R Z6654 u108 108),(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4524 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1294,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1294,Z1294⟩,⟨Z2145,Z6188,Z2145,Z2145⟩,⟨(R Z3093 u58 58),(R Z7028 u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z694,(R (R (R Z4853 u32 32) u72 72) u96 96),Z694,Z694⟩,⟨Z1520,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1520,Z1520⟩,⟨Z2348,Z6328,Z2348,Z2348⟩,⟨Z3320,Z7231,Z3320,Z3320⟩⟩,⟨⟨Z887,(R (R Z5164 u102 102) u126 126),Z887,Z887⟩,⟨Z1832,(R Z5794 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2533 113),Z6519,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3593,Z7567,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7627,(R u1 Z12 1)⟩,⟨Z960,(R Z5222 u90 90),Z960,Z960⟩,⟨Z1893,Z5832,Z1893,Z1893⟩,⟨(R u113 Z2634 113),Z6555,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,Z7799,(R u65 Z233 65)⟩,⟨(R u118 Z1120 118),(R (R Z5366 u32 32) u96 96),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2049,Z6091,Z2049,Z2049⟩,⟨(R u118 Z2888 118),Z6901,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u76 Z486 76),Z4649,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1390,(R Z5561 u90 90),Z1390,Z1390⟩,⟨Z2229,Z6220,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z7109,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,(R Z4878 u72 72),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5740 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2368,Z6422,Z2368,Z2368⟩,⟨Z3451,Z7265,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3703,Z7664,Z35⟩,⟨(R u24 Z983 24),(R (R Z5262 u32 32) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1931,Z5882,Z1931,Z1931⟩,⟨Z2679,Z6586,Z2679,Z2679⟩⟩,⟨⟨Z273,(R (R Z4146 u32 32) u96 96),Z273,Z273⟩,⟨(R u24 Z1185 24),Z5392,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2095,Z6130,Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6968,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4775 u72 72) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,(R (R Z5605 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2256,Z6259,Z2256,Z2256⟩,⟨(R u63 Z3247 63),Z7134,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),Z5083,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,(R Z5756 u102 102),Z1770,Z1770⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6458,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3498,(R Z7338 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7700 u108 108),(R u65 Z71 65)⟩,⟨Z1044,(R Z5280 u102 102),Z1044,Z1044⟩,⟨Z2006,Z6042,Z2006,Z2006⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6619,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4298,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,(R (R (R Z5455 u32 32) u96 96) u102 102),Z1273,Z1273⟩,⟨Z2128,Z6155,Z2128,Z2128⟩,⟨(R u127 Z3050 127),Z6997,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4809 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R Z5676 u102 102),Z1496,Z1496⟩,⟨Z2328,Z6300,Z2328,Z2328⟩,⟨(R u127 Z3263 127),Z7185,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5146 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R Z5778 u126 126),Z1814,Z1814⟩,⟨(R Z2503 u108 108),Z6499,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3560,(R Z7429 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3800,(R Z7743 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1077 24),Z5307,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2033,Z6070,Z2033,Z2033⟩,⟨(R u63 Z2814 63),Z6660,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4538 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1302,(R (R (R Z5532 u32 32) u90 90) u96 96),Z1302,Z1302⟩,⟨Z2154,Z6195,Z2154,Z2154⟩,⟨(R Z3097 u58 58),Z7043,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z702,(R (R (R Z4857 u32 32) u72 72) u96 96),Z702,Z702⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z5721 u32 32) u96 96) u102 102),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨Z2352,Z6334,Z2352,Z2352⟩,⟨Z3327,Z7238,Z3327,Z3327⟩⟩,⟨⟨(R (R Z912 u90 90) u114 114),Z5172,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1847,(R Z5798 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2537 113),Z6534,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,Z7578,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z7640,(R u65 Z21 65)⟩,⟨Z965,(R Z5227 u90 90),Z965,Z965⟩,⟨Z1911,Z5843,Z1911,Z1911⟩,⟨Z2647,Z6560,Z2647,Z2647⟩⟩,⟨⟨Z244,Z3879,Z7812,Z244⟩,⟨Z1129,(R (R Z5370 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2061,Z6104,Z2061,Z2061⟩,⟨(R u118 Z2899 118),Z6907,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u76 Z500 76),Z4694,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1396,(R Z5572 u90 90),Z1396,Z1396⟩,⟨(R Z2237 u108 108),Z6234,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3199 u54 54) u58 58),(R Z7113 u108 108),(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4889 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1725,(R (R Z5744 u32 32) u96 96),Z1725,Z1725⟩,⟨Z2378,Z6428,Z2378,Z2378⟩,⟨Z3458,(R Z7273 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R Z7673 u108 108),(R u1 Z43 1)⟩,⟨(R u68 Z999 68),(R (R Z5266 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1939,Z5910,Z1939,Z1939⟩,⟨Z2690,Z6591,Z2690,Z2690⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4194,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1192 24),Z5408,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2107,Z6136,Z2107,Z2107⟩,⟨(R (R u122 (R Z3012 u114 114) 122) u126 126),Z6975,(R (R u122 (R Z3012 u114 114) 122) u126 126),(R (R u122 (R Z3012 u114 114) 122) u126 126)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4780 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1471,Z5639,Z1471,Z1471⟩,⟨(R Z2265 u12 12),Z6268,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3251 127),Z7167,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5103 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,(R (R Z5760 u102 102) u126 126),Z1787,Z1787⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6464,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3517,Z7353,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,Z7714,(R u1 Z103 1)⟩,⟨Z1051,Z5285,Z1051,Z1051⟩,⟨Z2015,Z6052,Z2015,Z2015⟩,⟨(R u113 Z2738 113),(R Z6635 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4334 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R (R Z5459 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2134,Z6160,Z2134,Z2134⟩,⟨(R u127 Z3061 127),Z7006,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4822 u72 72) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,(R (R Z5709 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2338,Z6311,Z2338,Z2338⟩,⟨(R u63 Z3269 63),Z7193,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5150,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1819,Z5783,Z1819,Z1819⟩,⟨(R u49 Z2510 49),Z6504,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3575,Z7437,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3829,(R Z7749 u108 108),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1082,Z5315,Z1082,Z1082⟩,⟨Z2037,Z6075,Z2037,Z2037⟩,⟨(R u127 Z2840 127),(R Z6675 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4548 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1343,Z1343⟩,⟨(R u122 Z2170 122),Z6200,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3108 122),Z7050,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z707,(R Z4861 u72 72),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5726 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2356,Z6340,Z2356,Z2356⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩,⟨⟨Z917,Z5178,Z917,Z917⟩,⟨(R u68 Z1854 68),(R Z5807 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2545 49),Z6539,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3635,Z7588,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7646,(R u65 Z25 65)⟩,⟨Z970,(R (R Z5234 u90 90) u126 126),Z970,Z970⟩,⟨(R Z1919 u102 102),Z5854,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2667,Z6574,Z2667,Z2667⟩⟩,⟨⟨Z262,Z3883,Z7827,Z262⟩,⟨Z1168,Z5374,Z1168,Z1168⟩,⟨(R Z2077 u102 102),Z6110,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u49 Z2926 49),Z6913,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1418 u12 12),(R Z5578 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2243,Z6246,Z2243,Z2243⟩,⟨(R (R Z3203 u54 54) u58 58),Z7120,(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4895 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1736,(R (R Z5748 u32 32) u96 96),Z1736,Z1736⟩,⟨(R Z2396 u102 102),Z6436,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3464,Z7280,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R Z7679 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z5270,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1978,Z6031,Z1978,Z1978⟩,⟨(R Z2694 u114 114),Z6608,(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4234,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1201 24),(R Z5419 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2112,Z6144,Z2112,Z2112⟩,⟨(R (R u122 (R (R Z3017 u90 90) u114 114) 122) u126 126),Z6985,(R (R u122 (R (R Z3017 u90 90) u114 114) 122) u126 126),(R (R u122 (R (R Z3017 u90 90) u114 114) 122) u126 126)⟩⟩,⟨⟨Z618,(R (R (R Z4788 u32 32) u72 72) u96 96),Z618,Z618⟩,⟨Z1481,(R (R Z5657 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2300,(R Z6274 u108 108),Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z7177,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5127 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1796,Z5764,Z1796,Z1796⟩,⟨Z2475,(R Z6475 u108 108),Z2475,Z2475⟩,⟨Z3524,Z7374,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3765,(R Z7724 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1058,Z5293,Z1058,Z1058⟩,⟨Z2024,Z6058,Z2024,Z2024⟩,⟨(R u113 Z2745 113),Z6640,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,(R (R Z4472 u32 32) u96 96),Z406,Z406⟩,⟨Z1289,(R (R (R Z5463 u32 32) u96 96) u126 126),Z1289,Z1289⟩,⟨Z2138,Z6176,Z2138,Z2138⟩,⟨Z3079,Z7013,Z3079,Z3079⟩⟩,⟨⟨Z688,(R (R (R Z4849 u32 32) u72 72) u96 96),Z688,Z688⟩,⟨Z1510,(R (R Z5713 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2343,Z6319,Z2343,Z2343⟩,⟨(R u127 Z3296 127),Z7220,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z864,(R Z5158 u102 102),Z864,Z864⟩,⟨Z1824,(R Z5790 u102 102),Z1824,Z1824⟩,⟨(R u49 Z2518 49),(R Z6514 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3585,Z7446,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3859,(R Z7760 u108 108),(R u1 Z200 1)⟩,⟨(R u24 Z1090 24),Z5324,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨(R u127 Z2849 127),Z6690,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,Z4562,Z459,Z459⟩,⟨Z1367,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1367,Z1367⟩,⟨Z2180,Z6208,Z2180,Z2180⟩,⟨Z3124,Z7072,Z3124,Z3124⟩⟩,⟨⟨Z712,(R Z4865 u72 72),Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5730 u32 32) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2360,Z6408,Z2360,Z2360⟩,⟨Z3394,Z7250,Z3394,Z3394⟩⟩,⟨⟨Z939,(R Z5189 u126 126),Z939,Z939⟩,⟨(R u68 Z1863 68),(R (R Z5813 u102 102) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2598 49),Z6544,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3642,Z7594,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33035 ok33035)
