import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s35684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 1044942872669356080) (lf 57349)) (node (lf 221199) (lf 1134986279256653840) (lf 221199) (lf 221199)) (node (lf 9445602264933595545760) (lf 105013293449236) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117024664621465768) (lf 1098953083654602760) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 40134926082057) (lf 3162467) (lf 8560235107285029503032) (lf 40134926082057)) (node (lf 31339370061863) (lf 9150566931048665137180) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173196812426) (lf 1044940128856637490) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 945837291111579668) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 117660831105048) (lf 115462277578826) (lf 26939175854089)) (node (lf 1071961176664260774) (lf 8855392018564662329398) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206032956583854226) (lf 1098993770618060882) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445854497302812360888) (lf 846777889042399268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838659591) (lf 1135020368882270286) (lf 5838659591) (lf 5838659591)) (node (lf 1405154423445192728) (lf 74773166325768) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1925351) (lf 8560054936911655288840) (lf 1925351) (lf 1925351)) (node (lf 2105585) (lf 111061815083046) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597575) (lf 3277117) (lf 1098992666072973360) (lf 1597575)) (node (lf 2214797329) (lf 954855485616750616) (lf 2214797329) (lf 2214797329)) (node (lf 125908377182341) (lf 115461539381284) (lf 125908377182341) (lf 125908377182341)) (node (lf 13429788193594314408036) (lf 909804095509233676) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3457393) (lf 936852083834486844) (lf 5033271307)) (node (lf 89464347826477860678582280) (lf 1080969474960392232) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535523139655) (lf 945860937725395004) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662549) (lf 7748515297854340235284) (lf 16443662549) (lf 16443662549))) (node (node (lf 114909770817677) (lf 92369916067880) (lf 14093746258) (lf 114909770817677)) (node (lf 11289920815357025861650) (lf 138551351017544) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470204565) (lf 6789032397843495747592) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732084845) (lf 13153894436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428896601853558792) (lf 819734300642705424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67623924949035) (lf 9127321608) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 97865662087176) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 945849385739485226) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 882803390747803698) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 136352327729176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 882810541734133802) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 8560172032700990390284) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957195) (lf 3219847) (lf 7748569367438147846212) (lf 1140957195)) (node (lf 10994736874783047434250) (lf 7822257252446690033710) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465225) (lf 1098986074036666436) (lf 5436465225) (lf 5436465225)) (node (lf 16712130791) (lf 115458653700116) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 107215270133818) (lf 10403094675) (lf 10403094675)) (node (lf 16443187349) (lf 1117024661869101168) (lf 16443187349) (lf 16443187349)) (node (lf 2040021) (lf 7453151213295266594824) (lf 2040021) (lf 2040021)) (node (lf 139105000128700) (lf 15570108452) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12550627467) (lf 6715371526736136437776) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 860290892316508172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118569510) (lf 7453367386077380771848) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375389) (lf 114360618450986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 107764488110136) (lf 10134560903)) (node (lf 127005875314855) (lf 864791194482688028) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 114355585286192) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507124957392) (lf 936830091722522644) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5301723147) (lf 878287698908119056) (lf 7748569368537659473990) (lf 5301723147)) (node (lf 1540236) (lf 9298113871936450363438) (lf 1540236) (lf 1540236)) (node (lf 50033618231379) (lf 1044946177043005514) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259417144) (lf 11408850980) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981046450943836164) (lf 136352529645688) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 105012756471820) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 74774038741000) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 7305712385186817523750) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 9297942718657935556624) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123837) (lf 747678908379611156) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642281) (lf 8560199052099731406856) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 936849882931986480) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3309875) (lf 936857579513495600) (lf 90119)) (node (lf 1319063) (lf 8043744265628499492880) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 12818186276) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 81373255860236) (lf 7315742795) (lf 7315742795))) (node (node (lf 79791760605869320014209030) (lf 3342691) (lf 1044936275868319800) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 7822203205952626606120) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436432397) (lf 882810542673657912) (lf 5436432397) (lf 5436432397)) (node (lf 16846315699) (lf 1098959680723877908) (lf 16846315699) (lf 16846315699))) (node (node (lf 26940249612297) (lf 138551552344088) (lf 1044946171472969802) (lf 26940249612297)) (node (lf 26941189333009) (lf 954868686601748538) (lf 26941189333009) (lf 26941189333009)) (node (lf 46734814781461) (lf 1564780) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 12348489764) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 1080981571400237142) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 860285394489851912) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 846751500763267080) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 8560226090190170095654) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1098993765584617520) (lf 1335443)) (node (lf 12953329809) (lf 105564793585688) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276495052932) (lf 127550328922148) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927727) (lf 7231925394598193938444) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033517067) (lf 3178869) (lf 134153036005436) (lf 5033517067)) (node (lf 128105521160329) (lf 954855485617012776) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967755) (lf 891820491177246788) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712114389) (lf 108861583835156) (lf 16712114389) (lf 16712114389))) (node (node (lf 936828446616682632) (lf 105564793757742) (lf 134155988795496) (lf 936828446616682632)) (node (lf 12550824083) (lf 1117005970171428942) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672278) (lf 76974940848136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366077) (lf 936857579513495588) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378259) (lf 927820693310210064) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 1044909887320743944) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 7305739390291907379208) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 7674647268860702900266) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 114361155321906) (lf 10000375941)) (node (lf 30239724216359) (lf 138546787188760) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583311200390) (lf 936853737262678058) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129722695729) (lf 9002902897670079692812) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321394720907) (lf 3441021) (lf 9002947964452679057476) (lf 86321394720907)) (node (lf 15772016811) (lf 963875885051199534) (lf 15772016811) (lf 15772016811)) (node (lf 44535523123217) (lf 945864786217418822) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880247) (lf 1044916484659019796) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 1080971125435793466) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520901268) (lf 1080977167783411784) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 12765696389844703002698) (lf 666607518889443336) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1056879) (lf 1099005860212703268) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 7600815242275805528080) (lf 1286173) (lf 1286173)) (node (lf 173731159187514) (lf 909832137485139980) (lf 173731159187514) (lf 173731159187514)) (node (lf 15638257831) (lf 8560172030501967134728) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 127554758180906) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 7674737348549831868472) (lf 13355835527)) (node (lf 127005338427527) (lf 105563585839132) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532530700077006856) (lf 127550328922160) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1990771) (lf 747678905225494548) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 927848735286345744) (lf 9002947965552190685254) (lf 9731956875)) (node (lf 61026184060971) (lf 9298276001523035996206) (lf 61026184060971) (lf 61026184060971)) (node (lf 50033618214931) (lf 945870277333106768) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130793) (lf 107756703318052) (lf 16712130793) (lf 16712130793))) (node (node (lf 14295408787) (lf 116561319460936) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 105015306608690) (lf 135801968418983) (lf 135801968418983)) (node (lf 1712289) (lf 7231871349203642138632) (lf 1712289) (lf 1712289)) (node (lf 1153058960071049406) (lf 101166210285606) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 103914654638229) (lf 105562780532752) (lf 103914654638229) (lf 103914654638229)) (node (lf 16980091037) (lf 860288693830090772) (lf 16980091037) (lf 16980091037)) (node (lf 108807456308923179341512744) (lf 8560226073697495678984) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227943) (lf 101162317971504) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1098987168514752560) (lf 1106053)) (node (lf 1269903) (lf 9298239956233342550032) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 105015977410596) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 936825693676011532) (lf 16040943787) (lf 16040943787))) (node (node (lf 756683911430455428) (lf 3309929) (lf 107764756545596) (lf 756683911430455428)) (node (lf 57727649128485) (lf 7896026211044618059816) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315529797) (lf 936849883938816056) (lf 7315529797) (lf 7315529797)) (node (lf 68727597867123) (lf 8560090972305744085012) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82209907429036952849072140) (lf 107212853280796) (lf 9002956978249003581520) (lf 82209907429036952849072140)) (node (lf 1369121227842846736) (lf 1135012671696896058) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1531287650685190164) (lf 16375513183) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980598971) (lf 891816085010481188) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 1117012567442522202) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 860290892048072712) (lf 16711688377) (lf 16711688377)) (node (lf 8929278100447367282850) (lf 936823494652854280) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 8560235097389424853030) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3162439) (lf 127550597431344) (lf 872488965)) (node (lf 319523) (lf 100060390408216) (lf 319523) (lf 319523)) (node (lf 56630687899719) (lf 882796792805621798) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194343) (lf 7674674273965792755724) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3252619) (lf 108864805060676) (lf 11476770955)) (node (lf 1044936279962468488) (lf 1134999473396187176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967695) (lf 936856481008582724) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298276040563618513108) (lf 111060607123476) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1204243) (lf 1080971124630487086) (lf 1204243) (lf 1204243)) (node (lf 12685090995) (lf 1117009268706312276) (lf 12685090995) (lf 12685090995)) (node (lf 14430134423) (lf 666607514057605128) (lf 14430134423) (lf 14430134423)) (node (lf 14020088513050675347516) (lf 936859778536783908) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3959644179) (lf 1080943082922508304) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393259) (lf 860268902083624972) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892455) (lf 828737105475076104) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 7748515309948968140842) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3457359) (lf 127555295051826) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 756690504137375772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 105015306240048) (lf 44535120453701) (lf 44535120453701)) (node (lf 111225898279995991999184976) (lf 114358605185036) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537279629) (lf 3359103) (lf 13154222148) (lf 10537279629)) (node (lf 102816082649227) (lf 1135012670891589678) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965201) (lf 1044943978019749958) (lf 7583965201) (lf 7583965201)) (node (lf 9150697582724241866934) (lf 846767993437601828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 13087801416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1080981565829988424) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 74770012209160) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 882796790993518630) (lf 974959) (lf 974959))) (node (node (lf 33537319477269) (lf 8855193839290336739344) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548475) (lf 9395757068) (lf 1548475) (lf 1548475)) (node (lf 16577781927) (lf 7674737322161552801800) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 882803388063301680) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7674755362948341383224) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 1116998271174115356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521035) (lf 882810542271004722) (lf 6107521035) (lf 6107521035)) (node (lf 7852679219) (lf 765693303735009300) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 1116999919636250640) (lf 127556637229126) (lf 11745222795)) (node (lf 61026049810471) (lf 963875885588070454) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 1044949469739343952) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17249018101) (lf 393252) (lf 17249018101) (lf 17249018101))) (node (node (lf 14295408773) (lf 131954482479176) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 127556167467103) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 91268592222216) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 107763280150566) (lf 8658034801) (lf 8658034801))) (node (node (lf 720662262378037388) (lf 981890281547448336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516143) (lf 909832138022010900) (lf 516143) (lf 516143)) (node (lf 136904835915945) (lf 8560235080896750436360) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244331) (lf 12616958000) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 945870276460675120) (lf 1597573)) (node (lf 1564815) (lf 819747494782369816) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 108858027065380) (lf 1613893) (lf 1613893)) (node (lf 1126030764498567338) (lf 1098955282677268492) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 92368641532038) (lf 3211631) (lf 8560181066288524214332) (lf 92368641532038)) (node (lf 31339370061833) (lf 927847087629516840) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495254455284219972) (lf 1044936275599810616) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 13724936101522781798484) (lf 103364025614356) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114908697059469) (lf 1080971123422527516) (lf 1044949470007853136) (lf 114908697059469)) (node (lf 1466419) (lf 117660629778504) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 134153237332076) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250171) (lf 103361341259812) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 1135043458626453624) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 891787499385962504) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 74774038839304) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 134151559610406) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 7674674294856513683506) (lf 1409392645)) (node (lf 1400995) (lf 116561118134296) (lf 1400995) (lf 1400995)) (node (lf 98530627489893313900199942) (lf 11140849702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943791) (lf 7305793435686459179020) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3473785) (lf 7674755369545411149892) (lf 13624369291)) (node (lf 32438747488267) (lf 864791195690647598) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071971074416656526) (lf 1044942878508122180) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121147447) (lf 114359142055956) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 107215270101046) (lf 3422773267) (lf 3422773267)) (node (lf 16443220147) (lf 1117010368217940054) (lf 16443220147) (lf 16443220147)) (node (lf 1108003719927611542) (lf 6789068426640514777096) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754468946164) (lf 13959299108) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12550643867) (lf 6420169578360718196752) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 860280996711710732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274535) (lf 7674692286165279014920) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 7674737340853250474026) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 7231970454783723536440) (lf 4764852231)) (node (lf 100617059377319) (lf 864786796436111388) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 107758515421232) (lf 44535120453641) (lf 44535120453641)) (node (lf 111225898279994892218925104) (lf 9396125708) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1140973579) (lf 3473791) (lf 1098986069003436100) (lf 1140973579)) (node (lf 1540266) (lf 7822347324439237607470) (lf 1540266) (lf 1540266)) (node (lf 14027448465) (lf 1098987173548294214) (lf 14027448465) (lf 14027448465)) (node (lf 66528306077753) (lf 11140382756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46731190542357) (lf 119859855229018) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 8043744299713359953998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410617757850) (lf 909801896485879816) (lf 120410617757850) (lf 120410617757850)) (node (lf 2105583) (lf 11140464678) (lf 2105583) (lf 2105583))) (node (node (lf 10478020867438799962132) (lf 783705504831881232) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139100906021021) (lf 1044912086343999500) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642343) (lf 891787500258377736) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 97863783039024) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209159) (lf 3490139) (lf 114361557975096) (lf 40133852209159)) (node (lf 26940786663461) (lf 9150512887853136592924) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768011) (lf 936846585403932722) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 828743699055116308) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 13087801368) (lf 9003056051943247773766) (lf 13892968591)) (node (lf 96218744414351) (lf 963870381587365942) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361361107) (lf 1044950575089516626) (lf 133605361361107) (lf 133605361361107)) (node (lf 17249018089) (lf 891810587452260388) (lf 17249018089) (lf 17249018089))) (node (node (lf 1677910023) (lf 963883583041880142) (lf 1677910023) (lf 1677910023)) (node (lf 31339772715033) (lf 666607515869544456) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 765686706665242632) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 7748524314949199642662) (lf 17249050817) (lf 17249050817))) (node (node (lf 846764701413179532) (lf 927820693310603280) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564847) (lf 12819005460) (lf 1564847) (lf 1564847)) (node (lf 136905372803241) (lf 9127690248) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178801) (lf 909834881834975280) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 107759387836464) (lf 90117)) (node (lf 188431) (lf 8855364976076177129488) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 81371108990996) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117024664621449384) (lf 666609713080860684) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 127555697705016) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 864786797241417768) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 105015306715186) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 9932505108) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 119859854393368) (lf 127556905664586) (lf 26939175837705)) (node (lf 1071961176664260750) (lf 9150539923744552026166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 15570821224) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 882806686598234148) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 981901280086278228) (lf 5838921751) (lf 5838921751)) (node (lf 1405189058262908968) (lf 747672311309844488) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1990887) (lf 765686710691774472) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 8560199068592405823526) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1204363) (lf 3350935) (lf 14093533232) (lf 1204363)) (node (lf 10805813393) (lf 963862685005709336) (lf 10805813393) (lf 10805813393)) (node (lf 125358554259650) (lf 1564708) (lf 125358554259650) (lf 125358554259650)) (node (lf 1957999) (lf 936825693676109836) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3482023) (lf 115461338054716) (lf 2885804043)) (node (lf 101716168335497) (lf 1116998271979421736) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 12616982588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 107762072190996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114909770817673) (lf 1116999921246863400) (lf 134154512400466) (lf 114909770817673)) (node (lf 12550856883) (lf 954876383585796174) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 7231754255613330292744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727732019261) (lf 1044942872669356068) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330428900450345598984) (lf 837748699420622864) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67623924949019) (lf 12818907144) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852564549) (lf 801715507710803976) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 1044928579018031146) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 108863597101106) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 138551351017496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 882798991828877354) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974385) (lf 882782500026875916) (lf 1974385) (lf 1974385))) (node (node (lf 1946263563) (lf 3375485) (lf 114362363281476) (lf 1946263563)) (node (lf 10994736881380117200906) (lf 105564793798702) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965263) (lf 909835989198389318) (lf 7583965263) (lf 7583965263)) (node (lf 16712130775) (lf 127553281785876) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 107214866546746) (lf 12013707411) (lf 12013707411)) (node (lf 16443220117) (lf 1135039060378615920) (lf 16443220117) (lf 16443220117)) (node (lf 16644751572) (lf 7674512142180183867400) (lf 16644751572) (lf 16644751572)) (node (lf 140754468896956) (lf 884772) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14698111115) (lf 6862945479326081286160) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 882810539720867852) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 7674728314962298044424) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 8560226092389193351210) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 8560172056890246201400) (lf 11208302727)) (node (lf 127004935774343) (lf 8855256896282189807644) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 115461539381296) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753663541456) (lf 9932406804) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3154239495) (lf 105564056190992) (lf 114362497499206) (lf 3154239495)) (node (lf 1433647) (lf 8855401021365870575662) (lf 1433647) (lf 1433647)) (node (lf 63227757764691) (lf 111063493083210) (lf 63227757764691) (lf 63227757764691)) (node (lf 13872528070710125199416) (lf 97859890708516) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182981046451145187332) (lf 138551351337084) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 101717107859607) (lf 105013293342740) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1098953083654012936) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 7674647266661679644710) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 864791193677381648) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 860280997248581652) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129453998121) (lf 909801898767892488) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 945857082320945200) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 13288128560) (lf 155655)) (node (lf 1319055) (lf 8855401004873196158992) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 105015306240036) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 882782497342259212) (lf 7315742763) (lf 7315742763))) (node (node (lf 79791760605869320014209028) (lf 3424615) (lf 7305793462074738245692) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 9297942731852075089960) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315480645) (lf 891817741928415288) (lf 7315480645) (lf 7315480645)) (node (lf 16309182643) (lf 7231925398996240449556) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398537) (lf 878297595318222876) (lf 115462680232016) (lf 44533509398537)) (node (lf 62125695688745) (lf 963875885856505914) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135158293) (lf 884831) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 1044936275599491108) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 1117010368419266646) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 801715506838388744) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 882780298319101960) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 936839989206581286) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3260741) (lf 15570108464) (lf 1597587)) (node (lf 1319057) (lf 1080959575597105176) (lf 1319057) (lf 1319057)) (node (lf 1026937276495052932) (lf 12818677796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449731119) (lf 9002812825677532119052) (lf 7449731119) (lf 7449731119))) (node (node (lf 80396297311661228071944203) (lf 3277173) (lf 1044938474891575356) (lf 80396297311661228071944203)) (node (lf 101166412513416) (lf 981877083783888936) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 891820484734795844) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980549861) (lf 8560181044298291658772) (lf 16980549861) (lf 16980549861))) (node (node (lf 936836693155233932) (lf 107215270035502) (lf 16375513196) (lf 936836693155233932)) (node (lf 16308986035) (lf 1135020368680943694) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248573974) (lf 8559919828922833928200) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227619436) (lf 13288128548) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1946378251) (lf 954842291477086224) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648939) (lf 105012488142856) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241477) (lf 7674674271766769500168) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 97867943788586) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 8560226096787239862322) (lf 13221601413)) (node (lf 30239724199943) (lf 1080977167783411736) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035941177349128326) (lf 945860936517435434) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 70926084186161) (lf 7674755338759085572108) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9731940491) (lf 3473789) (lf 115461874925636) (lf 9731940491)) (node (lf 12550758539) (lf 981890283560714286) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 945864779774967878) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 1098959680724369428) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 1135014320964337722) (lf 12013756563) (lf 12013756563)) (node (lf 134152768077972) (lf 1117005965339246664) (lf 134152768077972) (lf 134152768077972)) (node (lf 12765696389844703002650) (lf 9002677715489687502856) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1056831) (lf 134148204101668) (lf 1056831) (lf 1056831))) (node (node (lf 15944730714125) (lf 7822176171160722800656) (lf 15944730714125) (lf 15944730714125)) (node (lf 173731159187484) (lf 936853735249412108) (lf 173731159187484) (lf 173731159187484)) (node (lf 16040911047) (lf 882780301003620360) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 11409391658) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 108863999754296) (lf 11208417415)) (node (lf 127005875298439) (lf 927847086824210460) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 7248535600) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 7231871355800711905300) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 115462009143366) (lf 9731956871)) (node (lf 26941189316623) (lf 864793395250806838) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438020456222141603906) (lf 13959422032) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775456441) (lf 108856349163556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 117660831105096) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 105015709261880) (lf 135801968320663) (lf 135801968320663)) (node (lf 17181573280) (lf 7305658325498614562824) (lf 17181573280) (lf 17181573280)) (node (lf 2105473) (lf 8560118003799113007142) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638221) (lf 927847086018904080) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 860290892853379092) (lf 1564735) (lf 1564735)) (node (lf 108807751456828358694338600) (lf 936823496532164616) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309863) (lf 882808885621522480) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 936859778536783920) (lf 1138821)) (node (lf 1564827) (lf 756690501989793816) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 107764957872164) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 945832893064970252) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174032212100) (lf 3342697) (lf 8560172059089269456956) (lf 79174032212100)) (node (lf 31338833158153) (lf 864793394311282728) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436383245) (lf 945860937456959544) (lf 5436383245) (lf 5436383245)) (node (lf 66528306159701) (lf 7674674278363839266836) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 82209907429036952849072136) (lf 927848736091652124) (lf 127557308317776) (lf 82209907429036952849072136)) (node (lf 1369155862660497448) (lf 1080966172667084858) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14295916741) (lf 127556167499880) (lf 14295916741) (lf 14295916741)) (node (lf 16846315739) (lf 909830483788398628) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301641) (lf 1135026965952036954) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622825) (lf 882810539452432392) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 945830694041813000) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 945847188461338662) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1099005860212703280) (lf 1409359877)) (node (lf 352291) (lf 105565598990360) (lf 352291) (lf 352291)) (node (lf 47833655336967) (lf 891803992060379174) (lf 47833655336967) (lf 47833655336967)) (node (lf 16175194319) (lf 101164465455116) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3375481) (lf 8560181070686570725444) (lf 13624254603)) (node (lf 1044936279962468488) (lf 8855364989270316662824) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 945863686705791044) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 909808495837659156) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1116999921649516590) (lf 1543675923) (lf 1543675923)) (node (lf 12416606357) (lf 1135023667215827028) (lf 12416606357) (lf 12416606357)) (node (lf 16577650887) (lf 6272559592575707807752) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025498824900668) (lf 13556596772) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 6107389979) (lf 1116971880478343184) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 666609717040283660) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 9002839845076273135624) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 107763548586026) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 11946262578) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 7600815248872875294748) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 105015708942384) (lf 57729259987013) (lf 57729259987013)) (node (lf 111225344864161882050265136) (lf 936825695555420172) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10537246853) (lf 3383707) (lf 134153572876356) (lf 10537246853)) (node (lf 8633913991695749628042) (lf 927837185985019950) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843385361) (lf 1044943972181205062) (lf 62127843385361) (lf 62127843385361)) (node (lf 2039929) (lf 882796790993436708) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 113262785462350) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 1117024657037197384) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 828737101985251336) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 891803990382477350) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 9150341744470226436112) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 12818939916) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 7748524298456525225992) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 945853783786012720) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3359067) (lf 111063023042616) (lf 1122313)) (node (lf 8486322021408760414342) (lf 1135012669683630108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181262859) (lf 891817741525762098) (lf 7181262859) (lf 7181262859)) (node (lf 7986896979) (lf 7231889370199221420052) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 1135014318145765392) (lf 13288439878) (lf 13892706443)) (node (lf 61026049777679) (lf 1080969475899916342) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438020456222074355730) (lf 1098992671106433104) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114409) (lf 127550328537124) (lf 16712114409) (lf 16712114409))) (node (node (lf 954848892909928580) (lf 136352529055816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 134153237332063) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 8560036922513145774088) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 8560172046994641551398) (lf 17249050873) (lf 17249050873))) (node (node (lf 846764701413228692) (lf 1080969473349779472) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581247) (lf 936853735786283028) (lf 1581247) (lf 1581247)) (node (lf 136905372803301) (lf 945830695786921992) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309867) (lf 1044938474622779440) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 13959299120) (lf 1138823)) (node (lf 855771900466610318) (lf 837761893560287256) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5704851525) (lf 111063492804644) (lf 5704851525) (lf 5704851525)) (node (lf 7584194667) (lf 91268860657676) (lf 7584194667) (lf 7584194667))) (node (node (lf 92368641532036) (lf 3285391) (lf 111063291478076) (lf 92368641532036)) (node (lf 57728186064937) (lf 954868685393788968) (lf 57728186064937) (lf 57728186064937)) (node (lf 1495254455284219916) (lf 105015709368376) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 139104933028083) (lf 7305793440084505690132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114908697059465) (lf 1116999920441557020) (lf 9003056057440805912656) (lf 114908697059465)) (node (lf 63225878470707) (lf 119859653066824) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443416773) (lf 5460866824533992112136) (lf 16443416773) (lf 16443416773)) (node (lf 16846119099) (lf 891820483057057828) (lf 16846119099) (lf 16846119099))) (node (node (lf 84626873552489231146975240) (lf 702640708586242064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 909832137216704520) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 1098953083654111240) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 801734195516145706) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 7674728338052042227762) (lf 2483134469)) (node (lf 1466531) (lf 117660629778456) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1044926379995160614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911055) (lf 7453367388276404027404) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3506553) (lf 111063828348996) (lf 13624500363)) (node (lf 58827831894059) (lf 7822239238048180518958) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071971074416623758) (lf 1044942872669577284) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7986798679) (lf 8560226080294565445652) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 107214598111286) (lf 5570256915) (lf 5570256915)) (node (lf 16443138197) (lf 1135024766727454806) (lf 16443138197) (lf 16443138197)) (node (lf 1761493) (lf 6936642379230459625480) (lf 1761493) (lf 1761493)) (node (lf 1153060609606975676) (lf 1044949469739221028) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698127515) (lf 864776900026007568) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 105012756086796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449927719) (lf 103363220307976) (lf 7449927719) (lf 7449927719)) (node (lf 3473689) (lf 108863060230186) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 96218610196615) (lf 7822203199355556839452) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 108864469516336) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192074449) (lf 134149814779916) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3154255887) (lf 3506559) (lf 7674755370644922777670) (lf 3154255887)) (node (lf 1392780) (lf 9150512897748741242926) (lf 1392780) (lf 1392780)) (node (lf 16174948497) (lf 945866985240674378) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259515496) (lf 1044926379994693668) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182728842672787832836) (lf 131954281570416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 9150666037728258162766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 137453652033690) (lf 936823494652755976) (lf 137453652033690) (lf 137453652033690)) (node (lf 2105535) (lf 1044926379994775590) (lf 2105535) (lf 2105535))) (node (node (lf 10478020867438799962124) (lf 7895990169053459496976) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581245) (lf 105012756578316) (lf 1581245) (lf 1581245)) (node (lf 66527500755017) (lf 9002902895471056437256) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195173) (lf 882806686598234160) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3539291) (lf 8560226100085774745656) (lf 22541666230281)) (node (lf 31338833174565) (lf 8043744272225569259548) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 945860937054306354) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 882786895388868628) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 13086818328) (lf 1098987168515063878) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 1080963973643829302) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 1044950569250971730) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303956185273) (lf 909824986230177828) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3691192343) (lf 981897981551394894) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 860268901815189512) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 7305676339897124077576) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 108862791794726) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 954842291477479440) (lf 270363) (lf 270363)) (node (lf 106115557171361) (lf 9932890132) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117024664621465828) (lf 134149546344456) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211569) (lf 936856480001851440) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 1098986069003108400) (lf 155653)) (node (lf 86441664369572614215221262) (lf 9150512881256066826256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 1098983322371915796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 7231790286609372577804) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605864921497911300) (lf 3260771) (lf 12348915768) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 783718698971414568) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436432453) (lf 1098983324385181746) (lf 5436432453) (lf 5436432453)) (node (lf 16577880243) (lf 1044916484390125588) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 131954482479128) (lf 13556875338) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 8855401025763917086774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 15570108511) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 891813885987192868) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 1117009268907638868) (lf 12282159251) (lf 12282159251)) (node (lf 1405189058262794264) (lf 860280996443275272) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1892547) (lf 9002776794681489833992) (lf 1892547) (lf 1892547)) (node (lf 2105537) (lf 909818391442309158) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1044950569250865200) (lf 1335435)) (node (lf 12953329821) (lf 981877083783626776) (lf 12953329821) (lf 12953329821)) (node (lf 116561454579844) (lf 778276) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584211023) (lf 9395634188) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033287691) (lf 3506545) (lf 127555966140476) (lf 5033287691)) (node (lf 128105521160359) (lf 1135012670488936488) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 12819333180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980582645) (lf 8560172037099036901396) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 878304193596047406) (lf 1044950569519480914) (lf 720655664502898824)) (node (lf 12282388627) (lf 963883582840553550) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 107759387836452) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345582600) (lf 105562780139536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550665770) (lf 9127583752) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564517) (lf 9002812823478508863496) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 93465736511530) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 891810590002561074) (lf 10000343173)) (node (lf 1315106069256880132) (lf 116553870278680) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 127007486173319) (lf 891817740988891178) (lf 127007486173319) (lf 127007486173319)) (node (lf 62129856946281) (lf 108861046964236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140957189) (lf 3391869) (lf 8560226106682844512324) (lf 1140957189)) (node (lf 12550791339) (lf 927847088032170030) (lf 12550791339) (lf 12550791339)) (node (lf 5436465169) (lf 936857586962661446) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 9932996628) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 927848738104918074) (lf 14161191059) (lf 14161191059)) (node (lf 103366442500244) (lf 1135043458425127032) (lf 103366442500244) (lf 103366442500244)) (node (lf 1794139) (lf 81372987424776) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 16375513124) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 864783497095872528) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 891817738975625228) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 7748515291257270468616) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 936842188229836842) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 882806689282687032) (lf 13355786375)) (node (lf 100617059360903) (lf 9150404801462079504412) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101424440460528091144) (lf 1564720) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1153054011731804368) (lf 1044916484390027284) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301723143) (lf 107215269789712) (lf 8560226107782356140102) (lf 5301723143)) (node (lf 26941189349415) (lf 9150666020136072118318) (lf 26941189349415) (lf 26941189349415)) (node (lf 47834460741651) (lf 1098989372571549770) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905775554793) (lf 101158828245028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 138551552901244) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 105014769737770) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 747672308155727880) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 8560090982201348735014) (lf 2023615) (lf 2023615))) (node (node (lf 103914386186381) (lf 8855256889685120040976) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548445) (lf 105013292957716) (lf 1548445) (lf 1548445)) (node (lf 66527500509225) (lf 7748569334452799012872) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 12348489776) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 1044943972181000240) (lf 155659)) (node (lf 1564833) (lf 9298122862643030704144) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 97862910623780) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 891789696731217932) (lf 7181262891) (lf 7181262891))) (node (node (lf 92918464454791) (lf 3178857) (lf 7453367414664683094076) (lf 92918464454791)) (node (lf 31339370061861) (lf 864791195287994408) (lf 31339370061861) (lf 31339370061861)) (node (lf 5033730061) (lf 891813887665029176) (lf 5033730061) (lf 5033730061)) (node (lf 9224480056519836713138) (lf 7674647256766074994708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907356971112272592904) (lf 878301993364799516) (lf 8560235120479169036368) (lf 82209907356971112272592904)) (node (lf 62125695688721) (lf 1080969476168351802) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 16375513151) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 101162317971492) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 1135024766928781398) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719529) (lf 860288693024784392) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925283) (lf 891787497708060680) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 9002947947960004640806) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 884784) (lf 7158066364012550996100)) (node (lf 1581217) (lf 1135002771930857496) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 7248535588) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 7231952416195958210572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9597722763) (lf 3309941) (lf 7453376426261984362564) (lf 9597722763)) (node (lf 127555698237606) (lf 1080956277062434856) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405666967751) (lf 909834883244310596) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549845) (lf 891794097328144404) (lf 16980549845) (lf 16980549845))) (node (node (lf 936836693155233928) (lf 107214061240366) (lf 1099005860212736104) (lf 936836693155233928)) (node (lf 16308920467) (lf 963886881375436884) (lf 16308920467) (lf 16308920467)) (node (lf 14430134471) (lf 630578721870413832) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025499227619388) (lf 1044943972181000228) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3959660571) (lf 963849490866044944) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 74774039224328) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443547845) (lf 101164197019656) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 8560090984400371990570) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 936846586276347954) (lf 13221666949)) (node (lf 56628540203047) (lf 1117024657037197336) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 12819185706) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722499121) (lf 111060070252556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537246859) (lf 3506557) (lf 945863681135755332) (lf 10537246859)) (node (lf 15772115115) (lf 1080969475363045422) (lf 15772115115) (lf 15772115115)) (node (lf 7583965257) (lf 13289119814) (lf 7583965257) (lf 7583965257)) (node (lf 16577781943) (lf 91262686642212) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 12886237256) (lf 14161240211) (lf 14161240211)) (node (lf 134153036513428) (lf 1080980466318344264) (lf 134153036513428) (lf 134153036513428)) (node (lf 12765696389844702937114) (lf 747672307484622856) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007735) (lf 801731996492890150) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025429) (lf 7895963147455695224848) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953559227) (lf 945860934504169484) (lf 12953559227) (lf 12953559227)) (node (lf 16040911015) (lf 9002893888271801679880) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 134151828045866) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 8560181064089500958776) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 954868684588482588) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107553867) (lf 134153237332016) (lf 6107553867) (lf 6107553867)) (node (lf 8255348851) (lf 7674593213570546450452) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 8560235114981610897478) (lf 11745239183)) (node (lf 61026184060967) (lf 105565330669622) (lf 61026184060967) (lf 61026184060967)) (node (lf 102157552558725185994768402) (lf 1044949469739221055) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130745) (lf 111055640854564) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670533) (lf 119859854393416) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 107764958093380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 7453232278088559411208) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 7674728331454972461094) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386137229) (lf 954868683783176208) (lf 103914386137229) (lf 103914386137229)) (node (lf 516155) (lf 882810540257738772) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 9002947931467330224136) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 936852081955274800) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 13556596784) (lf 1204357)) (node (lf 1237135) (lf 783712100156669976) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 107758515421220) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 9395535884) (lf 16846250155) (lf 16846250155))) (node (node (lf 756683911430455428) (lf 3244397) (lf 7674737350748855124028) (lf 756683911430455428)) (node (lf 57728185999397) (lf 837761894499958824) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315529741) (lf 12819300408) (lf 7315529741) (lf 7315529741)) (node (lf 68727597867093) (lf 101165002326036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849055752) (lf 954870333855924252) (lf 13959528528) (lf 82209907429036952849055752)) (node (lf 11216124826914795094032) (lf 113262583201864) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443416787) (lf 127550597431391) (lf 16443416787) (lf 16443416787)) (node (lf 16846315707) (lf 936852081955274788) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143619751945) (lf 1117024662070427760) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184553) (lf 882780300131205128) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315726437) (lf 9127198728) (lf 7315726437) (lf 7315726437)) (node (lf 3457287) (lf 127554489745446) (lf 3457287) (lf 3457287)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 134148204101680) (lf 2483101701)) (node (lf 417827) (lf 12885491736) (lf 417827) (lf 417827)) (node (lf 56630687883271) (lf 936839988334166054) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175194287) (lf 828739304498331660) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3424633) (lf 891820485607211076) (lf 11476787339)) (node (lf 127555698237576) (lf 9298239969427482083368) (lf 127555698237576) (lf 127555698237576)) (node (lf 1071971074416656582) (lf 13154902084) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121147495) (lf 9002920916466635718676) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 1135014320159031342) (lf 3422724115) (lf 3422724115)) (node (lf 16443187379) (lf 981902379396579414) (lf 16443187379) (lf 16443187379)) (node (lf 14430036119) (lf 666607514862911496) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245757) (lf 1044946171204288548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 1134986279256260624) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 105012755988492) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986815079) (lf 7231970428395444469768) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 8560172049193664806954) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 134152364916786) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 7895963154052764991516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 105015977410608) (lf 40136939708425) (lf 40136939708425)) (node (lf 111225898279995991998988336) (lf 115458116829196) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 702640716170477700) (lf 3408255) (lf 1044942872938086468) (lf 702640716170477700)) (node (lf 12684976269) (lf 1080959575597318190) (lf 12684976269) (lf 12684976269)) (node (lf 12396716465226540187664) (lf 108864469827654) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 66528440393833) (lf 909818389160312868) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944596496403) (lf 116561320345684) (lf 15944596496403) (lf 15944596496403)) (node (lf 30239992635415) (lf 1135039055815114824) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 882780298319003656) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 936839987327270950) (lf 2105595) (lf 2105595))) (node (node (lf 85835946946058649289785356) (lf 9297915697060171284496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091067) (lf 9396019212) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 108860778528776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 11945787440) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 909828287046959160) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 1080949679992668188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 909832140035276850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 7674611227969055965204) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 107212852920344) (lf 134153707094086) (lf 11745222791)) (node (lf 91277957943850287122137102) (lf 1116998272918945846) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 14094426194) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641238713) (lf 7248150564) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237015) (lf 138551552344136) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 860264503768612872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 747672312182259720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 882796793678037030) (lf 17249050865) (lf 17249050865))) (node (node (lf 846764701413228684) (lf 1116998270368808976) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564859) (lf 936830092729516052) (lf 1564859) (lf 1564859)) (node (lf 132506789388457) (lf 9002956938666584981512) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 103361341259824) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1044949469739221040) (lf 1204359)) (node (lf 2214830105) (lf 105564390883352) (lf 2214830105) (lf 2214830105)) (node (lf 6778593349) (lf 111057050353700) (lf 6778593349) (lf 6778593349)) (node (lf 8389501035) (lf 828739301008605196) (lf 8389501035) (lf 8389501035))) (node (node (lf 1138699) (lf 3375473) (lf 114361826410556) (lf 1138699)) (node (lf 57727649128457) (lf 963875884648546344) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495254455284170764) (lf 1098983324787834936) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16712114419) (lf 7453367392674450538516) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520417976457) (lf 1135014318951071772) (lf 1098992666073202768) (lf 88520417976457)) (node (lf 11289668611578869858322) (lf 131954281152584) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14295802005) (lf 630578717038575624) (lf 14295802005) (lf 14295802005)) (node (lf 9298289549712696230074) (lf 909834881834975268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330320810210796666888) (lf 756683904919994384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064487963) (lf 945860934235734024) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852630117) (lf 7231925392399170682888) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 882798990016774186) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 7748515314347014651954) (lf 2483200005)) (node (lf 1315073083908046852) (lf 119859653066776) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 98531217821732469624815622) (lf 105014769352746) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911023) (lf 7674728317161321299980) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3539321) (lf 909834884116725828) (lf 1155085)) (node (lf 10994520702000933650442) (lf 9297978763947629002798) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071970524325265550) (lf 107764958199876) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986667575) (lf 936830093601931284) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 981891933365026870) (lf 5570453523) (lf 5570453523)) (node (lf 12685090965) (lf 1080983770222166106) (lf 12685090965) (lf 12685090965)) (node (lf 16711868629) (lf 7231790284410349322248) (lf 16711868629) (lf 16711868629)) (node (lf 1153060609606975676) (lf 114356457701412) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627475) (lf 8855139796094808195088) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 860285394758287372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986798631) (lf 8560136001704948105224) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 891806191956049962) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79187223900077411688054791) (lf 3293523) (lf 7453367412465659838520) (lf 79187223900077411688054791)) (node (lf 127005338443943) (lf 8855220867485170778140) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 108858027065392) (lf 57729796874309) (lf 57729796874309)) (node (lf 141303419314385) (lf 81367081975828) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5301739535) (lf 3539327) (lf 111063962566726) (lf 5301739535)) (node (lf 12617859212) (lf 8855392014166615818286) (lf 12617859212) (lf 12617859212)) (node (lf 131955422773392) (lf 13557555274) (lf 131955422773392) (lf 131955422773392)) (node (lf 13872528070710259515448) (lf 91266713174052) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981046451145187346) (lf 131954483134576) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 101717107957927) (lf 8855419057754612645974) (lf 101717107957927) (lf 101717107957927)) (node (lf 137453651968154) (lf 9127100424) (lf 137453651968154) (lf 137453651968154)) (node (lf 2056439) (lf 91266713255974) (lf 2056439) (lf 2056439))) (node (node (lf 10478020865789331144716) (lf 8855220860888101011472) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 1098983321835044876) (lf 12953559197) (lf 12953559197)) (node (lf 66527500754985) (lf 7674755336560062316552) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 891813885987192880) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 936849884811231288) (lf 40133852274697)) (node (lf 22542605918217) (lf 8855401011470265925660) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 12819251250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 891794094777827348) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 113262784528408) (lf 114362765934666) (lf 1187857)) (node (lf 131403384938639) (lf 1116992771199664182) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 115461539594322) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018041) (lf 936846584397053988) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 1080977173353726030) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 666607518017028104) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 7674611221371986198536) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 8560181054193896308774) (lf 2105593) (lf 2105593))) (node (node (lf 270359) (lf 1080943082922901520) (lf 270359) (lf 270359)) (node (lf 869299194305118368) (lf 1044940126843371540) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1080992019110461608) (lf 1044909887589253128) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244337) (lf 945863679390810160) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 909835981346619440) (lf 286725)) (node (lf 1319067) (lf 9298086833846011674640) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 105014769303588) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 7674512144379207122956) (lf 7449976939) (lf 7449976939))) (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 134152767569976) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 7600842277067709333544) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315529803) (lf 860290895269298232) (lf 7315529803) (lf 7315529803)) (node (lf 16846315731) (lf 81371108605972) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398541) (lf 136352529055768) (lf 134153975529546) (lf 44533509398541)) (node (lf 8781505959233624260750) (lf 105565599105082) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 884799) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 936849882931986468) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 981902379597906006) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 105012487651336) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 828737101985349640) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 114360350015526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3178821) (lf 115455969345584) (lf 1597579)) (node (lf 1319069) (lf 1134999473395925016) (lf 1319069) (lf 1319069)) (node (lf 125357547602052) (lf 127556167467044) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584210991) (lf 76973062094860) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3539313) (lf 12617351228) (lf 2885902347)) (node (lf 128104447402121) (lf 927833887450136616) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300615) (lf 1044940129527726140) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712114405) (lf 7674737328758622568468) (lf 16712114405) (lf 16712114405))) (node (node (lf 7674566190327676371080) (lf 105564794544174) (lf 15570141288) (lf 7674566190327676371080)) (node (lf 16308953267) (lf 1080977173152399438) (lf 16308953267) (lf 16308953267)) (node (lf 12617996332616565440534) (lf 7453115184498247565320) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926889492541) (lf 1098986069003108388) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1269787) (lf 79169669234704) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1044940126038065160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 7231952413996934955016) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 7231925411090868355114) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 111062620389426) (lf 13221568645)) (node (lf 1368103) (lf 136347495497752) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 909832139498405930) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129722695761) (lf 8560181039900245147660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946296333) (lf 3416479) (lf 936856481880997956) (lf 1946296333)) (node (lf 11745452171) (lf 954868685796442158) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434569) (lf 936857580520210502) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880279) (lf 134150351650836) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 981891933633462330) (lf 12013723795) (lf 12013723795)) (node (lf 134153036562610) (lf 981897974504865864) (lf 134153036562610) (lf 134153036562610)) (node (lf 50033349713947) (lf 8559955857719852957704) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056887) (lf 127550597431332) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 756683907067609104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 173726931304476) (lf 891789698409218060) (lf 173726931304476) (lf 173726931304476)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 9002947950159027896362) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 9002893914660080746552) (lf 11208351879)) (node (lf 127005875364007) (lf 9150422815860589019164) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532530700077023240) (lf 127556167467056) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 140753663492304) (lf 81371108507668) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 5301985295) (lf 107212047974416) (lf 936857581392625734) (lf 5301985295)) (node (lf 26941189349391) (lf 9298239972726016966702) (lf 26941189349391) (lf 26941189349391)) (node (lf 63228026216531) (lf 945870283775557712) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130805) (lf 103358119936036) (lf 16712130805) (lf 16712130805))) (node (node (lf 117108525670547) (lf 113262784528456) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 12818571312) (lf 100617327796375) (lf 100617327796375)) (node (lf 2105553) (lf 6789149491433807593480) (lf 2105553) (lf 2105553)) (node (lf 1958079) (lf 7231952430489609371686) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 864793392700669968) (lf 88521223348365) (lf 88521223348365)) (node (lf 2072765) (lf 860285395295158292) (lf 2072765) (lf 2072765)) (node (lf 108807751488355205487820840) (lf 114358336749576) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 1044936275599491120) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 108858899480624) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 9150666003643397701648) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 105015708942372) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 909804095509135372) (lf 16040943819) (lf 16040943819))) (node (node (lf 92918464454789) (lf 3211625) (lf 7674728343549600366652) (lf 92918464454789)) (node (lf 26940786647049) (lf 819747495990444072) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315480589) (lf 936853738202202168) (lf 7315480589) (lf 7315480589)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429028706310520840) (lf 107215269888028) (lf 945870278205522000) (lf 82209907429028706310520840)) (node (lf 62125695639569) (lf 1116998273187381306) (lf 62125695639569) (lf 62125695639569)) (node (lf 1531270608053633044) (lf 16376127604) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980599003) (lf 1098979471933243428) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 1080983770423492698) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526441) (lf 828737104602660872) (lf 12953526441) (lf 12953526441)) (node (lf 1990851) (lf 909801896485978120) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 115459861659686) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3342661) (lf 16375513136) (lf 1089541)) (node (lf 303139) (lf 105565330522136) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 134153237332004) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194347) (lf 7305739392490930634764) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3342709) (lf 7674737355146901635140) (lf 10403029131)) (node (lf 127554691580040) (lf 1116985074618269736) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858267791) (lf 936856487451033668) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443547861) (lf 9002902902068126203924) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836693155217544) (lf 927848737299611694) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8929061901273685835922) (lf 1080980471687282772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650899) (lf 9002641686692668473352) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227553852) (lf 108858899480612) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6107144219) (lf 981863889643962384) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 1098983321566609416) (lf 103916399583387) (lf 103916399583387)) (node (lf 134155989721284) (lf 8560117987306438590472) (lf 134155989721284) (lf 134155989721284)) (node (lf 3277077) (lf 7674728333653995716650) (lf 3277077) (lf 3277077)))) (node (node (node (lf 882786900221427845) (lf 3440975) (lf 115460666966066) (lf 882786900221427845)) (node (lf 56628003266567) (lf 864783497901178908) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486466157489704943750) (lf 1098983323848310826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454063665) (lf 909804097791148044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940485) (lf 3539325) (lf 127556503011396) (lf 9731940485)) (node (lf 15771984011) (lf 1116998272382074926) (lf 15771984011) (lf 15771984011)) (node (lf 5436416017) (lf 13288333382) (lf 5436416017) (lf 5436416017)) (node (lf 16577650871) (lf 828753594659684388) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 12885491779) (lf 14161436819) (lf 14161436819)) (node (lf 134153036562580) (lf 1135023662652096584) (lf 134153036562580) (lf 134153036562580)) (node (lf 138003407855819) (lf 765686706262540296) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 828753594659766310) (lf 1007727) (lf 1007727))) (node (node (lf 18143888187405) (lf 8043537100045640073232) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559227) (lf 945832893937762316) (lf 12953559227) (lf 12953559227)) (node (lf 16577781959) (lf 7453376393276635529224) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 1044928579286925354) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 9002902921859335503928) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 1080969474155085852) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7181393995) (lf 860290894866645042) (lf 7181393995) (lf 7181393995)) (node (lf 7852679251) (lf 747678909252026388) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 1080971122617221136) (lf 945864780647383110) (lf 13892722831)) (node (lf 25841409253391) (lf 954868686333313078) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 1044949475577888848) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303956283625) (lf 114354578391076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14295474325) (lf 131952334995528) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 115461539487826) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 7674593206973476683784) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 7748515307749944885286) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 963875883037933584) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516151) (lf 891817739512496148) (lf 516151) (lf 516151)) (node (lf 132506789404841) (lf 115457848393736) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162411) (lf 945859281344233520) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 111057922768944) (lf 1335429)) (node (lf 1564823) (lf 105563585478680) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 108864469516324) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 76973061996556) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368171745412) (lf 3260781) (lf 108864268189756) (lf 92368171745412)) (node (lf 57727112224777) (lf 105564391145512) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315431437) (lf 1044940129259290680) (lf 7315431437) (lf 7315431437)) (node (lf 13724918087124272316500) (lf 8560117993903508357140) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 79724190736521) (lf 963877533110681628) (lf 134154378182736) (lf 79724190736521)) (node (lf 1369155862660448272) (lf 116561118134344) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14295916693) (lf 1099005865245966440) (lf 14295916693) (lf 14295916693)) (node (lf 16846250203) (lf 12616957988) (lf 16846250203) (lf 16846250203))) (node (node (lf 31338296188949) (lf 1135039060579942512) (lf 31338296188949) (lf 31338296188949)) (node (lf 1116998273120780456) (lf 891817738707189768) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852597349) (lf 1044909887320358920) (lf 7852597349) (lf 7852597349)) (node (lf 3490055) (lf 11140956198) (lf 3490055) (lf 3490055)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 7231952437086679138354) (lf 4630585349)) (node (lf 1368227) (lf 113262583201816) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768226848834) (lf 12819152934) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943823) (lf 9002839847275296391180) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3449251) (lf 9002902928456405270596) (lf 11476885643)) (node (lf 1400875) (lf 9298275998224501112872) (lf 1400875) (lf 1400875)) (node (lf 936862535504150670) (lf 13154115652) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147479) (lf 7748569341049868779540) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 105565331415094) (lf 5570207763) (lf 5570207763)) (node (lf 12685041813) (lf 1080981571198910550) (lf 12685041813) (lf 12685041813)) (node (lf 118211661586583) (lf 6567707497755597504520) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 111057922768932) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 6198808649475800924176) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 76972189581324) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 7305757404690416893960) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 9002893906963499352106) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 1044932977333436466) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 6715398554930970476572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 107764957872176) (lf 57729796874311) (lf 57729796874311)) (node (lf 111225898279995991730552880) (lf 127552744914956) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1171471) (lf 3441023) (lf 9003056050843736145988) (lf 1171471)) (node (lf 12617859212) (lf 1116988373153153070) (lf 12617859212) (lf 12617859212)) (node (lf 16174948559) (lf 108858899685446) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393785) (lf 936839987327189028) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496389) (lf 117660831973462) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424633258023) (lf 1135043453861691464) (lf 65424633258023) (lf 65424633258023)) (node (lf 137453652033738) (lf 891787497707962376) (lf 137453652033738) (lf 137453652033738)) (node (lf 2105591) (lf 945847186716229670) (lf 2105591) (lf 2105591))) (node (node (lf 10477894764999764770828) (lf 864786795630805008) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16980091067) (lf 1044940126306500620) (lf 16980091067) (lf 16980091067)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1044932977064558640) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133315338247) (lf 3473755) (lf 7748569360841078079544) (lf 40133315338247)) (node (lf 1384489) (lf 8855364982673246896156) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 936853737799548978) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 93468420816916) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 107214866432024) (lf 1044943972449714246) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 1135012671428460598) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605092925651) (lf 14093639762) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114361) (lf 134148203610148) (lf 16712114361) (lf 16712114361))) (node (node (lf 1677910035) (lf 954876383787122766) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 630578720997998600) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 9002758780282980319240) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 7674737338654227218470) (lf 2105597) (lf 2105597))) (node (node (lf 846763051944411276) (lf 1135012668878323728) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564855) (lf 945860935041040404) (lf 1564855) (lf 1564855)) (node (lf 136904835899561) (lf 127552476479496) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457327) (lf 891820483057057840) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 114356457701424) (lf 1335431)) (node (lf 2214830097) (lf 92363808899096) (lf 2214830097) (lf 2214830097)) (node (lf 97926681115941660810297348) (lf 114355585286180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389533805) (lf 882782497342357516) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 3441009) (lf 8560226102284798001212) (lf 2885787659)) (node (lf 57728185999369) (lf 981890283158061096) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 882810542942093372) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 7674728321559367811092) (lf 16980549875) (lf 16980549875))) (node (node (lf 114908697043081) (lf 105564391890984) (lf 127557442535506) (lf 114908697043081)) (node (lf 11289920813158002606098) (lf 136352327729224) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443416725) (lf 630578717843881992) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 936856480001851428) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598996) (lf 783705503086870544) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 32439015923739) (lf 945830694914506760) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 7748434226463977652232) (lf 7315693637) (lf 7315693637)) (node (lf 3457291) (lf 891806189405732906) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 107764085456946) (lf 4630683653)) (node (lf 1315106069458231330) (lf 131954281152536) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 98531217821735768159698950) (lf 860285396771553322) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040714415) (lf 107761535320076) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559947) (lf 3187075) (lf 9002920942854914785348) (lf 15944059559947)) (node (lf 10994736881380318601250) (lf 864793394713935918) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1712209) (lf 107759388057668) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 9002947938064399990804) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 1135014320695902262) (lf 10134659219) (lf 10134659219)) (node (lf 16443220153) (lf 1135026965750710362) (lf 16443220153) (lf 16443220153)) (node (lf 2040023) (lf 7305577260705321746440) (lf 2040023) (lf 2040023)) (node (lf 140754468946108) (lf 14093533220) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14698111123) (lf 6420223621556246741008) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 860288693293219852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 7305793433487435923464) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 7674755355251759988778) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 7674728341350577111096) (lf 9597689991)) (node (lf 100616656707719) (lf 9150368772665060474908) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 111063492804656) (lf 44535120437257) (lf 44535120437257)) (node (lf 140753663541480) (lf 882786895388770324) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154239499) (lf 113262784528419) (lf 909835983628353606) (lf 3154239499)) (node (lf 12617859212) (lf 9150539919346505515054) (lf 12617859212) (lf 12617859212)) (node (lf 1728595) (lf 13556768842) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 936842186350477348) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182981044251920580612) (lf 136352328081528) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 9298140915524447191126) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020317460381850) (lf 1044909887320260616) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056431) (lf 7231925408891845099558) (lf 2056431) (lf 2056431))) (node (node (lf 10478020867438799912972) (lf 9150368766067990708240) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 16980123837) (lf 105013292859412) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642313) (lf 111059801817096) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 909828284765110320) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 115461069619256) (lf 40134926016521)) (node (lf 57727112241189) (lf 9298122869240100470812) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 11946156082) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 936830091722620948) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854093) (lf 117658683621400) (lf 936859780415881290) (lf 26939175854093)) (node (lf 855780147877691534) (lf 1135007169977581622) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 115455969452114) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712016057) (lf 11945787428) (lf 16712016057) (lf 16712016057))) (node (node (lf 3691175943) (lf 1117005970372755534) (lf 3691175943) (lf 3691175943)) (node (lf 66524279021593) (lf 105012487553032) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876131) (lf 93467615510536) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 7674755353052736733222) (lf 17249018049) (lf 17249018049))) (node (node (lf 270351) (lf 1116971880478736400) (lf 270351) (lf 270351)) (node (lf 1153027620231151800) (lf 1044916484390510612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1117020816129425576) (lf 9003056017858387312648) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309873) (lf 13153894448) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p35684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20128a3c5ab228d200e026880286030fe4180430787f20c1a212c4110849108e208842289071054241447d882a11f223dc41508f50dbe1fb836e86e70fdc1b9437587ee0dd227dc41709f50f061fa83c087770fd41dd43b987ea0ee2139c23704e509be11b826e84eb08dc13a4503882e140a27ec41709f909b611b826c889b104c226436d87ee0db21b8c3f706e10cbe11d832e85a708e4169444f8826113a225c4130895111e20984468893104c224447f882a11fa240c4150901140620b850087ff0fcc1ff43fd87e60ff2899c41522650f8e11283e2a2e30fdc8b8524980964522333c2370ccd14860268520a48f04b403382708f7322dc3dc430384da09cc2e683028f9f1f3c1025245807e107a3f6c8b70fd9490e409886f90fe21ba407c8b7101d4906033821aa47f18d432f523d858a0ee291dc697083e20b44565239826a484a91bc7b1115948d6033922f04e148ce2e885c90e010bf63b482fd043548c611d87110e160cba917c0f501e200b220fc409083d48b651a8aed06f22a5a27fc41709fd48ae0d681d8a453142c865522783864896074821a8f9720943e5522383661c24270854aa40348047904429808e10a2910c5c90bfd487e318862f0b2122d645b88b4a43b487450e837d151948761bf837b145d486e06881f6a4332cbc59b84e11679485e76390d30a12448a90ac7570eba1ce2909c409007e057c8ee841e89ff1a2c27f520da41a2902908c1b7019a07ba814c7750e753a268028e890a1240a227fc14f09fd483e20a86170b210ef61fa83bca41b2a8c1bc8af4a417051428052098ba217343b4431f846a0c7a903c30d159d481620b814509fd480e38883bca403398c2848f3ea3ff105c27f489191221e6e43e879aa3fb104c2e3844aa3f742dc85f84a1219147e611b85c904dd0efe1fa83bea3ef088c068812a860b0fe418251f587e608941fe51f38b3217aa8f8c30123df18f431c8590a3db08cc04f82c2880b1e1420251eb9c9a38fc2458e58a3d311842cc841ea3cf124c24490baa3cb123486851e3846602a4161482d90fa20b28f0c137007a142c8b491df8f5e057a3d8c87d0f61477641787b390461eca8edcdef1bf6141c6e351d99bde142c6fd51d78b02160c38e51d58af215ec38e4e4b8ba6392a8e9c0ef097110061f98785045a10028e8c785045a100a8e7c0ed02550f8e1f191cd8ef2100a8e5c2290805472630f85e88e870344066874300ce00b28e3c59d006a45d28e2c5a10c1608cc04f91790582470e3f787d8a35746b43b987688df708ac8d546eb8dd61bec3b451c181520b02400c2c705921202097c8bf100104a6097820b025146fe18589d6a37b03bc09350d9a37a16942d090d8a37b3c942ce8f26a3770a3c1418ed2a3733ba413e8f50a36f053c281435987de0d628dac799105146ce1ae8e4aa36302cc23e51afa28600b40da821a8feb234c3fa47c3918e1f0a8d6c70d0e1616428d5c0ed025944fe7778f5504fa3642138c23704e1394e059847e9c9708dc89f4e3d9c96431c71e90b89c97392c246848b1ca5392e87f84971c9546a6309847f08f6009438985909bbb370c6f5848b1bb9469e1f98404a34b1c3c39f51a3835e153271ec48f091638f28a7c0f9229d46860598480a33f0fa43a0519d9ca2445424b90c2a33708a4096424987de092431382f504060d6a8ccc04922a200b28cbc3f50e3218bc3b4519587ea1c6c3b44427809a109a0fcc22d080907de0fb820703f1464e286813502c1090e2cd8242a32316fc02d843ca31f02dc2c385850b020b4c0de802ca31b09f48c5c241231302148c3c7db0f3323043cc51858c6a198a8c1c22f0fb2090a8c0c7750e7145fe3c48826a2fb0a44120517b8afa15dc2255179845e00ec1225177839205828bac22f048922564588894a2e71ca434c47918f2222ac34c51718d9e06341b8516f8c8613728b6c11f012545ae285813702c145a62d28244a2cf103c337813709e145960b087af8fbe226c3d746e58dca1bbc3b4516382fa1adc8b0c1a322bf1b848aec7bd10fe22ea8adc6330cc5456631a8304a2af0fbc0bd86b906b61b8404dc80b11a622ca04cc09b002202628aac6e90df21da28a9c41522a5199e2e482a506c601ac13946618cc21d6433351538c2e02ec23f5151828204fc10d514f8c7e12e28a6c3f90605380e31f84bc8e8707840f380cd043604fc70147418e821d543a14e03846e035401681e103ce380a3f5c7eb107321f441c48318ea6195c46888d311391e263c488308a43104429047ef917e1fba003c0070006182c160485b8f22216a447c5b708751e363c6888e900f1e4440348338f1a20ca401c4110a3a10923f3c7e71182200a8a5c8c10fcd14862d68520a29310442d584268a43148421442ff87f20bfa8a3c51d228b104421447e5917e1f92402c411084d1fc640288b10fe11e9e45187a6a287061c0c5802ca28306240c2802c88070fcc201513f80de09ca89ec81911a6230a89dc08d011e00b289cce33020636b289bc64f0c9a422289ac209041e07d2899c1b703761202898c7590826105425e50ab846e00842c28274848308bc1204ff592ba2394186892a9fe73fd432686471fe53fd67fa864f215544be0338e0380d6086a215c04b0855347668e912f006200d4701512f9a3a34c401d8d1a9a3b00cc01c803d1a39) (ReplayFast.packedGroup 6 0xfb410f932503aa03fc08187970f72066a992c7c50f821ee43ca810103354c8e02a8256a60f18fc9835321842a0dd298fc07d03454c7626e856aa6371c143975319861a195298bc7bd10254a0e94181dea62b4be40ec53138eba1b2436792050ab54c460228092a61f06141b64adb81ba036c56d530d8a06148a985d22f06094c2620b84150ab14c1e07c8304a60b06e40f953038d7a0d62980d25703a94a86950884ea5ff06fc10d52fd8f0a15aa978c7570eb24bc297dc8cf03b54be63e4881ea4ff06b4383927f03b54bde3dc8796a5eb233c39652f3858e4532976c25906020bfc3b192eca5e30964977c30525db08541b94807879e201a91dc0f924754bae00787f2a5d3089c95252c187ea4b02973c045238200b2972c21102594b8e0238424a5c31f0c0ed52df838a0ef2957d2af09454b760ac81d6a5b70374088529ba536107a96cc61f23714b5e3bb926ca55b1dd48c24807a55a0b14201820704164aaa0bcc17902ee0c7c403878ea5ab0adc953c1ad254d06de0da81b700594a9e1e292a6a5a705ec0d151cd84524732968c21b06ce0c1a3d3c7a70f994b3e43a884ca59b06d40b381f2a5971d5c3ae873ea5931ddc388873ea58f1b1c3b452c588da4b0e31584a2a5831c541de86858d0a1da295fc225257b1e0c20152bb8f1a1f6a95cc06501254ade7ff848d20294ad630a82d2a5671c641df52b18fb245d28dcc0db0c4e46e2957d24d0221119e4208466a55b0b143aa8759077e084494252aba50a1d7c1df52a9835a4a9e38383a8a54b1e042b552a38b5a4512950c86b0a554a7e03e8112a53b012c212529b8fc620ba94cc70908da153294bc08f019e04a294ad14106e54a4e07384a4a5231c6c2af528f82b2067a946c0cf019600b2945c6bd030614aa944c04901a94a1e075812ca50b0b148a652638c3e1dbc0d7870508da1cbc931854ca5071f143dc819ea5031f0c3e7527f8e5e233e3e588cea4fb06cc38483a8a4f7076c3e38110a4f30b4c16d5277856e0b6a93ac0ed23ed49ce0318270a4e31724138526f82fa068a936c2270ad549ae0dd855ca4d313d42ab52678ba61132932c7050a99498e41188cca4c3071438d855c90f705640ec4749833a19663df887a8ca719643a48652a4bf03b48a6525d8b5217fa70fc4911c3d496e387855ca4b3189421784a4a4af1f0c3db5255898211b421790daa4a710bc2335251a38202522a5c4e10a95493e8d48112a49b212c3d0523d8c6a453291dc63f229948d631582f4a447171c2ff520d856e47c605e82daa3d316ac21147c78f4e1f1a8f2c85b105547861458ef2880b0fcc20247d1905a1f428e4c225234d470602f8061043546fe00787d0a377081444251b9822219548d4c7ab114d024600d8090a347168c91d51938e0a22828c6c0dd0225460e77485a31ded45f62838e7aa2d318d418051578b2a47223a1c0490e8523762d1918285fb0fe417e4303846e0c0a46dc3f923e10926185824891b300d48c648d7846e48d246ad1bb2371234e2d2917291a30df48ab48c787ea48f2462c5612445230624791e4917f00dc8f448b7a43a4832458c30f237d22ae11791e0914718348e04801882a2002450c561234507e63c081f8911f102c447487f807a45a2121c22f048521f620a91a890f300fc8c948258b3645f218ec235063908f6117823c857f08cc15f42c384660b0a160c233058111d62068474886f102c21b443d881610f21adc3ef06b5095e118825684a708c4129425584620952128c23104a10bd61f882f4874b0fb41d242f787e20bda11fc22f047d0af611982bc864308d419044ef881e13ba21cc40b087110ee205843a887f102c21f44eb881e13aa279c40f09e513b620784ec8a9b15842a644a38aca128a2a4c5610a911e7e412879e902b209440a47bf904a1efa3d5c8250f55081643f820480bb21fc02e47c990fe1f22424c87f1091214e43f8852904721fc43c47a990fe1ea23dec87f0f791f8e41187e28f3b208c3ce400f90fa003a42ec87d10b902ae45180aa8f27228c3c9489b91462282428c8a310a1210e45188428fef228c3fb45c1916e1702431c8b710c521ae45b886a908322dc4204899918e231243ac8c710e921864638860908f231c423481b918e206a440c8d311011e56469879490e7234c439486791a6219a425c8d31095206646988189017234c405488b913622aa410c89b1041205e44d881690ab22c442a4845916221123fec8b10ff918b6460862c8ff723043fd47d5917e1f523c3c8bf0f0d215e45f88568ea723643a9488991ba1d4a443c8d50ea5221646d87529107235c3a9488191a21d4a316c8990c59170644585c08aeb22142ba47d7910615d23eac8810ae91f4e44485748fa3221c2ba42058faa08123e6c7d304091e7e3eb82048f2f1f4410247958f9a0812055c79f015501763cb805c8f271e5402e400f8f26003a3c7c78f001d1e2e3c5800e8f0f1e1c0074245845e167412243a787da0e9a1d4c3ed0751152e2b0854a8a53158c29445278ac6149a295c5630a5512962b284a489e3103c2784429882210a2202c22d080910ae208842aa41f08e4907520387ea480a905c417241546ce2e991b2a3c718348f151b1882a46c28dbc68b236d468620a91a0a2f316848bc4e53882a394a8c8c40b2321109e2088426a2b30fe48ac524b8096)) (q (ReplayFast.packedGroup 6 0x4f401e8c1b06fa0c7a9f1ccbd0d621c7c9f586210c16310261ed3cf07ee0fe40208c3d1756346466a937d00c6114c13b82750aee160c12187e10fb620b43c6841f2722141436993e30d614fae1fa83f905a60f9c05882e0a7c71d843ad8c4587ce1cfa61ec04127ea4f3c2458cc327de4fac3058b8526fa30f43248c4508a609dc9f19174a7d71f5c334867927ed330e02093f5279e2e6c661937d08a609dc9f553f7972e09dc9be8ba2972f2e8c02093f5279e0fdc1fc806304ea15dc12087dd0fb622543c68b970c9231925cbc5e90bce188422986d30e3e336466485150d611f5e245804108124fd411a87d70fa620cc3f18b9704ee090a5cbd3cf07ee0fe4136826f26fa014400d8581172e2e6c23f8453093e223a9fad3cf07ee0fe42d885b704ea018c5cb443d887a0a5c611443d887a4fce9e78ccc887b10f461152af8b0209d2657c0370922125c24592ae887b16dc22d805708164f3c3b3821907d600d49f98b6d197a090c21e87d90fc21f6c62087890f361e349f7888f010a17a425e80fd0c86132c26e8caea7e700d468493f18922125c2458243255f16dc22d80570fb21f843ed87890f361e344478087010a17a411080dd0c92191495753ef87ea0fe49f6c61701760b4a9f5c2410fb6317c3c693e98c9217a29f3c82f0cef1f8c121443d8b6e015c11a860b04821f643f087db0f121f543cd878d111e10f433c86770cea021c2f485eb0c4a4d4c3b8886f11094f969ee84eea75b00d4121460d8b6e102c3064bb5986e4f3c5da85930b5616b41fc83f70aee09bc13b827500c60fd42bc801b05a615ec00e832f27ca01440088425275a4f9c66653ad984e345c64085130a3a33e49d68bfca7cf0fd41fc82d3189a308c119845b0b6e102c01a93e7190a3464289860b1a02090433c934aa7cf08cc2db840b27ce090c3ec860d8f121f54447860d0c16127c23f8ce2a7cf19c4337851318f54f965d78bab172e2e9c5bf8b851712182c20585b7045e19c43ea87d9047d4f8e95d85e8a7c3182c3ea53d58b0211fa9cbc583065d2ed661b93d508462ed4402516f826e19bc2774c478aca039c1024c1b826a4e5a5dad3cf07ea0fdc1fc801100260054017804d008e012c136827504ee16042c185b10b920cbc5da8ccd18362ff45f98b7b17be166c22d805704821f643f087db0f121e6c3c6843b010a17a424f80fd22dd306e5d183f507ee0cbc1fc82d327a2120460d80a11846311c22d8d02988f08bc02b840b07ea0fdc1978c470f121e1c21e8137026a14942818c7aa7b31f643f087870f62030c0b04bb587ea0fe41698bd7178a2dd45da93d908b6015c23f8243093e1f643c4888ea7bf13c49eec85d0fc14f6e33c87d4988f1f649b84c1b97e2330c6238b9b183631d42058233013e015c09a93d726e14f665eb8bb1178a2ef45e48b75176a2ee42058235026a015c054824327af003c3f053d5897e4f4e3ad820d0ad54f463b082130a26156a9e7c3f707f24f362e9806f04e94f2e01e8199272d4f2604993c7803603529e2c7e322e94f0e296844ca783129c8a953bf87260ab29dec5b7086d4eee29693b980ca11329dbc5ad08454ed6032916ca767204c3de819ea7630fdc1fc83f315720df451453af8cfe1ac29d6c671007a45d43ec812f026a0c7c3ef888b0a1622ac34c86970eda23429d5c3f507ee4ea60a7868b065d4e9e2d59380a74b16ac21553a38f8207729d0d3a115ed451e0269146a7430df4521539f912a18829cec003000a0b0c3f88320a7372d041be8af2a733057c91b8696a487490c9a8539782be1ebc121539588b616dc02b843ca72700f40af87af04814e4622985b723e54e3e2969204a71b14b49c5c5c708994e2633c813d09dd4e1e2d6851b08514e168ba86972707222c3ef5381808e20129bfc6710d2d4df61fb83f926f7018c13653198c4e4c629bcc3ed0e0e22029bbc239046e0c029bac77b0bf2197a342c6890d094dce383872ea5e700b491792f2a6e300f411e536f818e087c0ed536d8b5a492a9b5c7810456136c2b55369a29a0c14164825d0b214d9e31384d3061a195a961c0e725854d963ab87630cbd4d8e35b817d0a554d86043935fa30e09029aec1c50e36156a9adc0e901d600b29acc0c30356076a9abc1ad0e0e0e9a97ec22d25f94d563668374a6a31af40c1835aa65708a40769351265645329a9c17d0d6e14a29a8d33105aa47429a7c81b110d4d3610e927ea6971f8c3e95349a01a11548005347a06237f41478f4687fb08a41fe534585263bca9a1c3910efe469a93fc3c524fd4d069a093431e160a3c7f35343853a0a5c77253419b0e36bc1488d52a67f4504016832506e14cae3ac932aa67b0ca41de5199816208e48cc533b84520e3c1fe533986fa4cde0bd86b906b50ff61ed83fca5b322cc0d683c50e0e4b6255bc5df156d4cd60c68538a6671adc36e533187b60b82997d1eb118242ec24b9104a65b05340a4821aa6570f6c20151cd8026006c04b4b5b87be47325a5c1b907a607ba502c3f50372086a4ffc9ff140a2d4c2658b4a940b13242698b5a93ff283c50284c713fd4ca63aa8662a5a701f496953278c7e03e425d530383064c0a96cc8190751180e10f876f018e4b62300c6010aee180a400c63f247603e4182880104b6097422684bca64b03d413283048f4f1e9c088419b835a) (q (ReplayFast.packedGroup 6 0x1e6c04280870bd217ac18680db044205ec1be86470d7204441ac880f0f494df62db864708ae17a2448c085112217a262dc64f0bd130de1cd939c97732ee49f78bc8982719242f34bdf8b6e17a25dac06326212eae1868a28972f19fc8ff4b938b52146c8a24437986e0fdc1fc8bb5086e47e4153937d17be2e5c5c98bab008200dc5bf4bab9846169c1fb83f90b9209d400e801123f209dc15393cf04821f843ef882d10422eac62d8b8718da115419d841f18a214140b98343182631525d5c5a707ee0fe48fc827704821f743fe87e10f360fdc1fc85c904ea01448fc8277279e4fcc9fb93eb010d2e6e9f78b9b09162eaa9f9d3f327ef0fdc1fc91f9054e2e8a9f9cd0f07ee0fe42e491f904ee16a49f9807d0de617ec3218316a7e70fdc1f986f327e32bb41be8b1e9827072428283c707960e6c38f8c4d0b520fdc1fc85c904ea006c1fa82d30b121bcc3584b93972e2f7c1fb83f90b9209d400e801b002247e413b82a707ea304c5c98cc1006a16a419d8c71047a1f7c410851f0de605cc0e48343193e0f1c1e5839b0e3e31043588ccd8b120b4a5cbcbdf26fa0fdc1fc85c904ea007400d8051002247e413b82a5054e2e5c6098b9318ae33349cbc5a119791e663cc87db04794e4637985fa999b304c5f68199006a09043f087b10f36020c07e8103178603540e483e502b60d1460bc13719992e5e1fb83f923f20a9c10685c904ea006c028801104ee4f3c1098c230b4e010460b8b7b17de2f9422a82410fc21e6c04280fd02062e5c06a91b587ca07ca60bcc1703322e8a666c3f507ee4eac19786811a01305e02085a704821f843cd8ccd174611543064bdfa6fa0fdc1fc85c904ea006c028801123f209dc15282a7279e4fc49f985a32722305c5bf8bdf08aa00dc0cc850d0c1a46d420f53918b461a3c02082410fc220b49c88ba303322fbc22a841f0a0e4e5c5fb53f58da61a5a9cbd3ab06954e462d1804104821f843cd87b1272203f40418b7b0a1a057c09a813717124eac5ce53918b46010412087e10f361ec49c88b7b0a1a058c9cb81c901a94e46043939108aa03545f781c90a1a058a9f9cc131726315c5f685a5006a066412087e10f621e6c04180fd02062f0c06a81c91156056c6598135275631c29f8ccb50d1e0fdc1fc85c904ea0074028801123f209dc15282a7279e168c9f885050a0e308c5d18c65199a33d40208455275609043f0879b02e602141a3810303da2f4a9f8c5a3174600dc9f5841f105e1f8c1208c22a7d7115466653e3806e107c8da8084a72f2dd424b8baaa723021c041845518b6040c5e2537d87ee0fe48fc82a519294cce28a91fea473030c3c34b9797622e5c5e24437976a10dc8b6d16d0b361664609516d9972169c6134437976a10dc61b4cef901e1e5a66cc04322d933561a78c2f068d330e66188ae9127224c661c7e3047d32a609e8786985f0fd41fb8c2b82860cba610c11f2621302e0be9333180f45740cf4bd7861a2b1a3ebc5250a851a4e28692388c1b015c0434519975e1b645c6443d8cfe051428c91fe886f10dc9e7843d195232e46098cbd0b6e18345c9845b052e00d466182408c1b4f3c65485b726fa0a8c13b8c571912192436c823f2576179a21ec4370c1a4fcc6848d03184619c41fa83f707f210f413b829704da09bc9be87d70036160430582d31709183621b8d0308124f3c3068c1718e63354117804127561a4c66482770cde141c12087d90fc21f7c416888b117e1a649fa88dd8c3a1f52306c45318164eac34982770c1a30ac67e80410a0e1f4694d82408c1b1a4c13b93ab08a616dc20483f507ee0fe421e8c210cde141c30682750b02160c197802302860b4c5ef8c07007e08cc30587d1083d1836229840907ea0fdc1fc805100360074031832f16fe162445f82d3104e301c119860c8d270fd41fb83f904da09bc00e9396887b010411784530b6e102412088dd0fc21f6c416878d083e4e442f486930c361f5221bd3cf07ea0fdc1fc843d17ae33bc6058437003a018c19785830d0209bc6608cd9175e30bc68c8277006e4fc221bcc0b07ee0fe4136827504ee16c421b8c13197a08fc661c7db0f1a17a4657c64918ad2e5e02b8199010d10de1fa83f707f209d42c1832f028609b413b93ab279e32bc21b8c1719922e5c5f74caf985633f46008b978082090c284929a89c720b420f443787ea0fdc1fc82750b060cbc0a180230b6216041368277275610dc6108bdf0a1200fc20f88290f1a17a43248c08886f1024117804104861f643f087db195e1e24416878d0916107c2f48cc30c3611fc5cb87d5093e138c21b4c0ba79e0fdc1fc8c7118e6302c641804127c609b413b824304ee16dc3ed878d0bd2192462853e38082018c5c4829727e133be1fa83f707f233bc6608c710d020cbc19c8023003a09d42c08d1385a60b62677d3cf08a6118460b8c7319b233542458339198633469f782d897af0fd41fb8cb919a2309c68b8d13190201049d58681065e0cec67c8335002a04c40118bfd192e14248ba87e10f6220b40b0815f083e125c0e4819908a22f5c06a8ba7023e33ba21ec43d1a0530f605882d2887b0fdc1fc843d18464fd461e8cc1172632f49be82a300c609dc62b8c8904ea19242bb85810b0608fc3ec87dd0fb604bc44a878d0bce1b4c9f185050a2a147c6598bed0cf2) (ReplayFast.packedGroup 6 0x7245ce8bc1065e1a045d781990dfe32725b3c04127560fd41fb850d16ce09043f087df0f62222c34b8669065e04c48bb8b9c96cf010421b823104f209ec5b3887e97d701045b782408cd714243798d008a334eac28c850919e914663358beb0d1e14645fbc3e5069d146621b824707ea0fdc28c4beb96de010421b824707ea0fdc60b82410fc21ec40b081c90a332e7419785830af614645e0c04327912e7600a802301a92dbe5e084368cd719ac19a8d0e8cd70ddc02093ab063210dc1fa83eb07ee2fac2b886690cde19ac1978b6f02620cc46508c2104ee0aa41208c63173a1f643f080550fca1ec412b825502be05840bd835905d606540e68cee97d70fdc1f9839706ee01049d582770482324c3ef888b19fa234c1988ca096d701049d58bfd17ee2dac5f48335180a141c337833117d61bfc610827704821f7c44588d3180130861fb83f3072d2dae1bb8b6b069e0fd41fb8681065e005401180d5041a084c0f94b6ba7560ce421b827b17ee010460285070cde09043ef87dd11161ff434c8be5086e09ec21b82d517c63004172861f062509460048250832f32d432c8b6b032e10dc13d80fd008209043ee87fd17ca30845f8cbe30c374fbc5f8848b1801065e21b8b6b04f603f465a80410cb2021c12087e10fbe1ec43cd888b18922f4c0cb8437008203f413d82410fc21e6c624861a982f04c460b461b8c36047c9e9461b86ee10dc12383f707e62e9c5d786f30c35065e9d583f507ee0fcc2868c4b173a04dc337916b02be1a5c34c81970cdb0df433683c515d5312e286811f189619a434b86d31935312e286868f06ee0fd41fb832f19aa04c46258c8b02bd326e08f80430a1a1a3c1bb93ab04760fd41fb83f3116e02341a78c4b1916057c0988137065e339c2c78485005a02cc66d4c8b8a1a065c6454c4ba75645ac6254c8b87864eac33686970cde312e673849119f919b618c83f507ee0fcc1be8aeb035a076c3e08819074e4d5c336869896d732d40208659010e4eac64f8b6b16c22f345d88bbf19120cd45ee4b6b81fa01049d584371982326c5b58c8b0a1a09043ec87df0fca222c6498b9d00aa2d9c1988cfd1942234c245857119b609549f782e51895324e12087d910ae04dc644866f0ac613ba645c3351a32122c672833119a12dae0208437048e325c5b58c93171a1424644805527c6327422a85a919161bcc2e385189937330408f8cc9191e124464d4cc980824eac19a8cc916e233e468b8c8999120902660ccc117d1332615483f707e61bfc1cb4cc1a7562fdc19a8c050cde141c0208c0104821f7c44588d306622faa657c45f27c5327e21b827917ca10dc13c8c9f18da0cd46294c9f886e09e402093ab22ea2d9e6318b67191319bc2858137081e10dc11883eb0fb21f843ef88570f62222c27784f122d6057c34b86990d6e05f438281af043a1db437091631176015441182050f0e02942a64c4980aa06640414c2f8a1619bc8b94bf386720b6232ccc2f0b120cdc32c8bf317853086172831097e72e1416c4659866610dc0208659115e1f8c1208bc184f209ec6294659866e30bc334833b275619645e68bdd1782141c4698bda8cb30ccc61785890cb22e146268c65192a10dc17293b097970b941894b8587ea0fe461e4659a7560cec5c28c2f0cd219625c2cd0f0a0e33d232cc6971a1d186e15588b68a330aac2ff41118a0e324a043d3ab063210dc118827f0b72322420480410cb20cec61786690666090c3ec87e10fbe1f6c3f287d50f36222c3c68bcb0c36146402a8461010a095c12a808723e617a42688111061a08843b891b88c3710dc2dc8b850bd2186c6844519973a2ebc28c85070d2d2f2e5e68bdd17962efa5c2c45d0bae1d6c3b28701086e091c1568b8497df01946104bcb8a0e2e6e36c8696970b0fdc1f98099023e22dc64746598cb22fe25bdc041081210dc13f8b8516f64f9c45f4b858086010421b827f04861f84416841f08ba114c5f993b517dd19666448041081210dc2dc827f275608c412187d90fc21f7c3d8882d11162e1428688bf083e11742298b9b0cb22e746738cc9178b010c9da465990ae04dc337916b02be1f5427784f10d2e1a6410e817d08de1c1445086d90cb2068a5cdc857086e08c45e68b7517962f1409b866f00ca1f5427784f10a4a11bc22484a717912e16020843704fe090c3f0882d0812175c9d5824707ea0fdc5c28bcd17ba142434088bf065e2dd400a801d066a0ab404b4b85808210dc13f82430fc220b43d884092756327c5c293ef1892142445f8b9a9893336c2458cfc97370fd41fb83f901620b4c2c4832f003a04c400a85d7086e091c0b0841f03922e6c22e80d5012e32cc19a82ac970b10249d583f507ee312c62781370a121a040b088bf083e0cbc0e48b8508ba005401180d5023e312264fc041086e09fc12193ab19ea1f8441687b1081210dc2dc85d707ea0fdc09b850902c222fc20f81c908ba327c1978015004603546598335195d32ce5d7811f19e532be00e8015086e091c1fc83f3055a025c5c382e51505327e3348681081210dc11887d90faa182c68c4c89886e09fc11f87df0fb6222c3c68cbd195e32f421b85b904fe175c12387670eb60fcc2f38c8919820cd432f82ad154132269d58cb30db219bc64483310666327c5f6850b11a504463ed878d0fc2)))) (q (q (ReplayFast.packedGroup 6 0xcc415a47279d8644a42c987268fcf08bc42f87cd8fc621fa393cf410e4719bc09b822f10fe186e3ec87df10ae222c27786970a4a1b4c2a145bd8d561cea2b6c6cf266914662bc8577094e112c1cfc01b08fd0d5616581c107710af609e8321057a45d218dc255062a09463fe87e881bf09e4120400d9846021c0068cb504a20d3465280410b4e45d43f087b10fb21f8c63e8bf90d5a04bc204850507f20fcc09a81610a2a33d433c8321063e0e6c1e28c4d01be2b42177c32110f20f1434c4251996a0034611808705de0d2c2d3804106360b541aa8be704a22f8a1aac39f06aa31f21cfc5a717d50d5609a84370fb204bc64a8353063e19e428a8cf4863710dc5de8bb1177e04d41a9827b04821f64097831f0cf214545e642ef984632d40068505010e0c6c5de8bb105de0f0c2d38041086e0d545ed431b984632d4006808705aa0ddc2d380410812141421b823107d60cfc1cf8be716c62f8c6008c050c1619c48ba831b0fb21f7c3ea888b0b7a16ec34c86970e421c94271c88108e722cc370439f867e0b541e185a700821024282843704620fac63e8135073e313c5b98d1922ea1f643f087b102c2057c0e4821d092211cc02a81910f0e028c053928126b10e7e68483c30b4e010421b8355a2ea19c409a840904621f643f087df025e1ec444588790d3218743ea85b9073e0d5218ec7d9025e0c72006c00d19690f1e2d2867104820c7c15ec12f0fb1094e15e87d9048215bc2b6831f0fce094a15ec7e5025e1462006c00d1846021c15e8bd285df0cfc5ee42bd98fa0bbc1e382bd17f214242868d0f1a0633d42d4867f0de60f9c35842518b4e010421b833f22ea2fa46008be50fb20d4c13d860b05ca1fbc3f2825105810af65fc843704fe169c020850d04821f643f28d0f067e10dc2dc8c9506a60af412942ef85de0f1e16a8c4c86ab19c418f83210d321a5c1a9835725521c9437088b510390bbe2d38041086e0bbc1aa83c71902186c5c4827d04821f84271843705de0f1c640861b171209f45f38c8516d2169c02083f908aa31cc62882e515120d2c1bb83931912150c2968c7a8c37314421b83f904f20b9454482a906950f1e2d38041081210dc13f82410fc220b420f88bf08ba114c5c48c77178a31ca1aac2ef0b4e0104204843704620d5409a83c704fe16e460d82410fb21f843ef812f0f6220b44458161083e22fc0e4821d08ba11cc33886990d2e1f54190876d0c1649fa239cbaf19662f021e3c2ef06aa0f0c1e38d17026a0bbc2d38041086e0fe48ba87e10fba1ec441687fd1a3231b41f3834b02be107c13c82e515c22a2430f82a9062a01f45d743c78b4e010421b823110fe0e7e33881350fb21f843ef812f0f62222c18f832110f2057c34c869706a60d5c1cf821d0eda076c37088b50f890d562d3804108120f0c21b823107ea0fac1fc8b63180a19c48ba8c0117ca1f7c3f1860b05ca222c3e98ac107ca1a642de85bb073e0e8452d872511024e8a18dc5a716f5093609e824c85e3169c020917485df0cfc21b83f707f231f464a835315760af61728c64849b19e4278400d801a3292055cc47110900366118087001a2f0c5de8bb10082169c8ba87d90fbe2f6c09787ef16c202ac2458bb88497122c5ed40df886e08c41fa83f9049a092c3e987870c0a0274169400d9846021c0068bed007a31c45b68437068a0d3406f8cbd0b4245d43ec87df0fb61fbc097878d015631045c285790b12315c35882790da61bd465c85b9182502ae4108135086e0fac1cd860b01560c8418e82bf05861c9c391867506aa0bc417780a7110a0c6c102821d078d037e5f6871f0d561a9465e803d0b4245d43ef87dd104222540558c41170a18142c08c570c42192432185fb197102ae1cd83c8801b0d141a6800d01560adc16c40ab987e4fbc63a848b1905003602085a722ea1f6409787ef0156037c5f8839b08e60afc15e8573001a0c82239c897086d0f1e1cd8821078d037e02085a722ea1f7c41080df07360c6c0ac83c686370fd41f98a3283a31d843ad873e81bf01042d391750fba225462693ef170a18142c085790b1234240e8871f01bd0746310848b0c86317c37b86490bf6338206fc6f70d6102ae2d380410c362d9c8ba8135081210dc11883eb07ee0fe41f987d90fc21ec40b081d1039a2dac5778ac706aa0c6c126824b0faa1e1c302847301be2e140558b650f992dae1fa83f316112d9e1fa83f307362c2230dc43707ea0fe430d8be307362b0444bc2e517c919b644588968cd705140b946598af21624358451984a615c418f4087810e308a0cbc7e504a9021e04385a7272d021e9d5843707ea0fdc0438659196a01040cb8519179a2ec409b85090cd62f743408335065e2efc00a801d04f609043f087b102be06640498b748cd732d432c8087032e14645d893ab179a142409b8b6100820fd41fb83f30cde19ac1208c890fc21f7c3d8888b02be058434b8699043a19b2335c43704f22eea28cd3ab086e2dac28c8cf90cd62d9c13c8c6696cf142409b8b710082090464487e10f62057c0b0819903922f045d3466ba75633e42848137008210dc1fa83f71a2e1a0419a832f192e005400e827b04821f843d8815f0332024c5d34519886e14643698b670cd609e45b7833518d919ae9d5866b182e01041fa83f704821f843d8815f02c2) (ReplayFast.packedGroup 6 0x2f0e41c87e08a4f490c2934bbf8f5e2e9a5dec5e50d2d2eee285869696d3011c5b44bb9807e107c413812f026a0c7c99c921297634e0c1204ba7807a057a3e8c0410fa12e8611982e511452e1644985ea96f7166c1488c5a96f308cc2ca93e086370b9418d48d980aa23625bac03b10492dce09e832096e30f141904b6f8b720154145825496db1ed40d14b6ba5ee06725b4c2a316cf018c04b4b658db622d44414a5b80b616fc21d488f8cde223c8b548978ce21a62415c37f22c51e463c8882a8853144c21440e58b12140a070c0e101ca1e1a447d2370d312176130859090231ad4291480da49604923ffc3e90e7d1f3622484470f2700442bb88048ea70b9412a46bb828a13f235ac417236d18a603284488a9b1c6c0e283be849f0f1451941d3a56e38920e7c2370559072e037926682770f5490140e3a65a4cca02cc29d27d1003e40880e3101a1fcc09d800f0cde1414023801322f21f6442b84f10a8a12042478dde801f00bc09d880d0b4a1fcc282824f03a608bc3378047081e21fc45587d90fc21f7c42b87b1111613c4277916b0d321a5c2b0817d039e072c3b687050d6e1cbc46488cd10d6208c295854d0142003c02c8ba104090e9e02d8254849f011c0268d4483034f1442f413b809a011c09d40e3808e0134071813b826e3512071c7f3101a038c3378505008e01340178011027634c46a0822f0b4a028495885810c0a103c42b87d50f0e13bc29284350ffd04ee40687f3008e04ec0c088110f9a20442d2804702760604302866f0a0a00bc207885f0fa613bc127843527b221fa127c0110b02149422680471ba906061178d608277011c09d822f1ab904ee2ce86050cde103c0c0813b0fa9060602387d910fe357209dc02f01c616043378505008e0044207885709de1494226813b0f0e10d46ea413b81423564061880881c720440c08319005e013402385050c2e1814337840f045e16940719175026e04ec3ec87df16fa2de46a48d330fde1f5444588d3238a47b434c86970c521c1c3b686b5110e206c1d34181808e013440880e3027a04dc69b40e38a0a1694008802f008e19bc30b91750fbe222c34b86990eda08bc302840f0fb21f5442b858109e213bc2b085250e0a113442e8d7f0d7608bc04f91c50f0e0fc4314818101c6093c21a87930ea521766c18dd9013e10d43c34811808e3572406c0471bf520268b291788f5b215c3d647ff889a34fa3fbc85d10111fce21084228faf1c3c2ab41d383a645948ba47b38c2e120230dc59526fa4aec12044218096011c026802f0026004426f85ad084216ac17a861b23b21b560088013005e186c28586d51cb51c9e1f482e08dab0044009802f0c36142c36a8f448e470a7477b46d58022004c017861b0daa142c89546d58022004c017861b0a1644a414b859304821f643ee87890ffa142c2bc872308fe127c2ec84950daa15e439390210c920c54171878f85b60b841e882d28e4f146487a46d582061b5428c90108e47123c88346d582060414810461b9d8635142bc85771c12186c36a85790b26398c758847f052e09043ec8789093e17647548495094e3ae236acecb1cce3acc33782970aea120423f87d90fc2151424f878910ae1e6c2ec8ead089a129c2928ebd09e6118c082800b0109186e2478ec48bbb1ddc39d4575852e4eb217ac02f0026004439382f50aea382476285790b2615dc7318495052e09043ec87890bba3afc2478eb508fe129c24f85d91d5d17762ee848f1d611776337829704821f6442b8789090211fc2a2849f09e213ac0058525089a223c75445758af2164c6a48d311a96346c33791790fb21f7c42b888b0d2e234c36c8d3b1a720cc469b824d0a8a12042478d4085eb164c01780130022296c17a87231ab90bd633781370b262d943d9861b0cde04dc2c98577081e3d0c2ba823505ea1ec442e916b112e015c061800e8aeb12542bc8efd0aea2164419848f1df611fc253849f1df217662db845b00ae10ea2bac4f10a8a12042478efa85eb22b433786970da60bd43d6885716d10bd6456866f0d2e1b5436c86d31e861a643908b6d026e103c8b5815f039606443eb885b1dfe202411a831f06420bd42ee857485eb0bd42dc85758c3a15d217ac7ff0fe60d6c406881110361fdc1d4860b013e15d4160878f0b6617640718075062e0bd25b1c6970da62da23d9c5930aee2d9c3d98277053e0a2c5b58f0d16c63b725b5c28b053e09dc2c98b6d16e22dac5b74b718aee09cc5b7cecf06623b425b6cc2f03a622b43d8916a96d70d749a0489789de14942268f2a8f6715dc2c98b670cde04dc3d988a9115a215c3d884ef22d6057c29281d3112e0664226845b1e0a0cc478847b38b262d9c33786970da61b645b4885f0f6645ac0e98f1706623c225b4c66f026e1f5e3eb84ee96cf19bc09b861a96cb19bc09b8e150c370a5c30d824096c70d741394b4f8b724c8a52dc1370b2615dc017801114b638646978297169e38ac33c82410fb21f6c42b878d09de149422685431c921b4c5b0c5b708b617aa5a7c1371c320a5c9e58e37169b0cc41704a5b94b644aa3c5d14b0f15296e6fd85931e8a04dc017840f045e0a5c52d8240911f116c4474a5b8fc21ec40af8a5b069a4f6403a807913f60f9c0948b4f09b6187c5a64a5b8fc21ec40af93d900f2225e55482e10fd3)) (q (ReplayFast.packedGroup 6 0x21ac4078528a6073cb422a8f2288e7219c23946e3847208dc68145298a524c0c26f83190d191b7e37187470dbd503e35b86e098fb31f414c9340a80b5014568540d8d2a1cb2a05c0fb0435502665092cfa59e3292a03c0e72543060c95048cf919e076258cc76d07e229a458d8b19162a08742b08705035e05f435b80aaa4ab2b145618ac924aa2b2aa02cacf0d2a2b1aa01c81b0f9d500612382ac9d971ae47658d36a54310bc35e92a0a7ff0a4413c8d72a7fb41ec834845320bd305e60b90d708ae42da9fdc7631d5e09d40358538a7ef4fdc79d82791f11491e9399246a7f31fec3ed53f785220a1476b53f3853a0a0c1478edaa7d71db434a8732a7d3106c24e53e780c6024a9f0c17d033907760ac81dc980f301c36e53d98046007407d53cf864645c29e5c18d06e94afe0ac8d429ccb0a3c7324fc787ba4afa7c6cfc705ca3e329e2c1830a514ed603982ae952305ec0be8a90a763096415653ad865e0d2a68bc5df1a2d2c0e2288f2294cb29949af8b02a7471ef445d8d36a73f0c8c1a652a1a54212928aecc1b1e7521c60bd837d22ba34da234c41b08d121b60bd842f0d7a14ac436887110a21efc64f81ff03454e7620d8e3e9f7309641c482ac9f5f3ee42298faea72f305c8644c1b98363c7a9b4c17d26d14e3e791828f1b914df69be829d0522356a9c1c17b18cd4df679d828f1bd14da621786b70a554c0610e9301033d149e2178526a6bf106c0ac8ea2a6b3080c25252678bbe499a9abc46108b63c6a9a7cd5b1e3e118479d51d9871e352a6f5d1d91bd54d1635c837d0dc14cd635785aea5ef4bdc0cf53338296086a8b0c6b902f645828aed15d03454ca618a87fb0fb608fa6bdcd7b1146373a991c5bf087d4bce0e281bd0a014b4e40185131d8604dc88f4d499c022f346a452c5806a15d422d805723114ade0d1915d0db94ac644687e5074d4aa61728f8aa53306341b952838f7232f2940c38f0809499e3b888d0a4b301041204197832e1f62929c01d0125490e34a86e2a46f37ac88c845b21cd47b66fe90d508aa43da8f5d39f0fb94766863845521cd0e9e2df83a69afb3ebc7dc84551af923068f588c1220516f63fd87db048107f6115812483f714fc30041dfa0fa047c6d841dd83ba07ec0ef41a58ebe1d642de41a18dc622ec3de81a503fa06828e2d2a70e0e4d3a8e1c44b01ea0bfa8dcd02100de18fc62451b785360a0476d5137a26e41f4324907aa34f0dfc51f517780d609ca8b9d1731b5e0a146b35173853a0a0c7b5516585320a046a6515f9e8e35842308f24a29742246d8846120c93cde02380929c2f3c9470b848d1e6d43b60308538a15f34cc7a1502180de09c278ecd4d050a357a759c06b1d653c4635c915f197938ae6ad8e2b1e3d2c160be817b16093c366ed8dff08a6373277ec06d0a6a113277dc07d23b53be632490c69d933be4327864d1d913be675e86491d753b7635c817b23753b46031806106e93b2e9bc88b29d6b18fc26e4eb386c609ca679ceb30c9a33ca759cf470c9e3cf26acc48b1ab13abe2568e6780de112a724c53b088d33ce3248f3a909f004c679446788ce213a715c4551e51383e02b93e2907b10bc929852b10ce20f2657c10b195d37c60198d549baf10bc2954dd1842a04926dfc45b08c242d26a5c229234d350610e92829a774cb42814d3984b20dca69bc6b90dc134ce790848b1e6534be03291fc9a3706e41de4d178ee2345a68cc6b909c5345e35c86510dc2343e45a889e9a0703b417f4cfd8dfe180267cc2fb0c8133d667a8f1d091e382a67ac4970916383a679c01b012533be10382110249339e11181ee99cb12a47294ce1807e143433891a299b701942254cd58ce204d41904be3826a2f8a2f4c30d0bd11d0e11b8742857b19e415e480980762022668d37725e533268f7936899831d7c9944b9b8b2e2e6a293c1830a4d01662ca8058997b0884969460389a2180a65cc03b048132ce01e824097bb16645ee4c4787e2311a652c0e7258932860d99298993f131c92c4c73854e31ca64dc783234d30fe0c48c3e969f0a2c5a74c93878a4d5a645c517271d22fe20488be914708cc45141f987e607e243fc22f10fd09261bd86b9049132267e182e51f11321610382110255320e22b845d1e35320600b8019243d223e285888e98fb4d04146829b1abd31d604f860b058131ce2d486f3244131c62e185c50ed1319e35c835898bf0b142a64c5b816202b48a64c578376156a628c7630ebe1a3490f4c4f8b0a15f42fd4c4d989a118c22b8dd2989b43b422c8df0989701b42244c498b96112a620c069043530fe12f837298030a6414f934497fb14347614bf9987e2fe4600845b17f92fe661f8bf91b86115c6e44c3f9882300461f8bfc98832fe46df4c3f9802118c8574c2f87160e4c1374c219e7611647964bfd97fa4312600c45f1801306e229845d1e51305e60b845308a2446a60bd0f908ba43a2609c13517b530162dc82549803118422a90e497fb118c22c90b297f32fe46f484531ba12fe622e84511bad2fc6199833103e52fb621b827f04f6325a5f5d35f01052e1e21b827d04f22e1a480c0ef043523fe47f89010b212fa6848848b21352f9e31b85908d031a043584be58eb21d7c39c488f807a223a5f1c671063d2f76229924497b700f48b28240979b08bc43f91c31145) (q (ReplayFast.packedGroup 6 0xcfc012948309f2006401380d489f318cc311921f18a2137c27c8b19146a28dc5148a3b145e039ca0e4b198c66188c92a94d529be2c6459054df80fa13246f354d5964a535459552558c6618bc7299254a9072b6ca418b2909922c7aa6cc8e511c60cc41f3833f18a2137c4d2837713ea27bc4fb94d58eda11caa54c0b129b2196c2fa862f187a02c411c8759243e2fc619594a9040e15aa532c77113e5067ea44819f0c6e1d7c1f282d9187a06e41de822717e1110e2218070833f0e3c2eb82a928ea067ca668527240e0ddc1c48a6517565354a6ec30d16864e8c579419f871e149c0cf8baa9a370f9416c8239187a346c2c854db85ca2f32a6cc01901a94e8e65e876d27455336a668b1ca9af187c56854d58a4e481ca68cacd0ee22b0c7888ab8833f149c4f4920706ee0e2453289d713e61dc44dd89e313ee08740bd92671a6e0b9445d88b30f7a202c40c819f27064a9c0a9831929a2279aa69c9ef15920c3459b520793ea481c5a04bab947e2eac4d254d187a20d32a67c2d9080602c410394a8a99b0c3456154cb81620352012c017004a0352a64d4c905c14f1e00893c696e719c45b954c987a2527416d801b2845531e0688a6aa98b0f9416b54c387ca05940f74527a6d6149aa60c0e705ed52fe2298bdea97317d433054b7823e0b6aa5ac3e705c151761e182e0a44b0f441918354a3b31d9c0a3c1472665149e3ac91d9296a29ac29347ff8ebe1d643ff4a6b87ca0b82293c527296a2304115862305b60b8453583e707a20e249128175168228fc5668b0d14de2d0c5938af307e208740d6876d297148963b3942329764892535c2db0c2252da460c22b01de13640954527845652d429380730ece188c16d82e1056e18441f383d128464fb4a5d80e9043604ac0ba84d929122beca5b938106ee0e244608a4128ba28d2460d4bf118229ac53448c1843a068c3da88191182177c58392a7164152fe538821d03461ed440c8b45254e2c3aa5ec37105460dd2a5dc0b7284552e638386b90aca02aaa5bd4890c82173415654ad8476052c89d4d17823e04742b54a6b94d629bc53094ad1a2d52d6293811f023a52ce3ac856aa9634284324909ea95f03bc25b44738d6e11cc9a954ad8c3e29caa55c0eb00e152a63af82d5077a508a02cc5b700b1529e02b94a5806a462a8c4c035231208f2a51c06b2901522e3af82d9267a508aa43cc3f267d508e30882d294cb1d7c3ac83e714ca0b640d2873b0472508c34f949d00422f9aa3ac5a9284550c62d59422a7f7088c06881249ba3172c2234b01841237420c4c0eb031201c257dc577290d2be600f801b0022097c8a080708a4f4dac3b3822b0a4e50dc972812d120203aca44949c94cb0f9ca45861105b1149e115936b0ece1d6431184bf09b250c4a4493fb09be522c15782b50b0215e42c68611048e3abc1bb82db05b202f4068811924960f0c996928d00d6097c10d81a723b20f9c19e8a650a762bec5808af915ea2c7c59c852716512be6a3d8a6915f208745769339162a2b0c62388129603290451a8a2f1a2e187c5214afb964e2b34073947494cb2bec5808a7114822cc40ac930102f6299457e4b019602528ca3d8a68a94751ec576817b2602056458b4b01a8f628d257dca3f14de528c5808afaa94705ec9808159165d528630f8d16a93f2d0c53783c516194fee9b584d92912522c15782b50b0215e4308838905b60b649fd924b067e0cf42918542a93b0abc15a838929012be60be817b15f1526e1f3869f205152664bf84c112e5525e4a884c112a5525634a8f8ca86f0824a1b549380360b4aa48c23905b5522e32094892915517ea2f8b1ca91f184416d548d8b86522e2e682aea9131d9c3af875918e2508ca43c5790c8152162459070a8631614a185483963e2ce459492a115e952063b3875f0eb251baa3fc60f08fd51f6869912908a643d2a2fcb2128be29a2a3dc5df28f337dca3bd0f108aa433aa3acb27166e2bcc9508b1ca8e71d7c3ac873ea8e302bc056821aa6b301a4225452b8d6e10bc9ac852aa8df482413a52e5840e4b92a36c20f06e151ae3078e52a8d3008c0b94a6b94d61304534546786fa516249bd429126d4ed62eb93b4a8cb0f348e8513da27a4dca1efc3df23a15156a2a87b4a8c70e3c1ff546182b23502a2fcb1524c62c6aa2ec5df1181516e030818e96034d7c58054598eda08740ac8c078d2a301aa2bc387080951562b29378a51f087494743d387a6346e1958d1aa8a723e41be8938a8a308ec1ba544f8ec630fc8b8818d1892505429c544d87221012a25c75f0ec60c9c3468517069551266b7828f1dad511e2e185fca72f007c2254c17982e4e5aa22c2370555510e2c185890c8151061ee91d0a84f15946508709284d50fe104856a980f05ec35c8c06a87b0e24a0952df86564b7aa1dc37106de0624138543990d64d4aa1bc215025950bea178374978715d45e19394a86b009c90f543384ea0aaaa18c58b0c8150be10783c0a85b06e41e9942b86460ef2a14c23704760dbaa13c875110d509664983c5035a4c52a11c5c30bf52f9e31d8be6a8430cac1de541f8eda1a5436e541d89924a82a0dd15102e5505e1c48259282d13de3af876309ee1a843465419809205caa0bc32706dd505611d84170d161642a09c32706e1504602180968a531af40c1875f0ec6) (ReplayFast.packedGroup 6 0x5154a118661004e175c2c8874706ee0e245398a6927462982239c19b0a4e26ea0cdc19f292214a40cf889f09ee1b7c293874b033618c4317859105c20f4423983770e8f149c0cf889f0c5e0b6c169801b109e0aac3a3948088e711cc1c4874688e7227c293862f07a2067c16d82d3109e006ca2a86610bae0adc3b6821d0ebe1d8ca4082ab067e0cc434684df08e622749538d37103a2bc43dc88b50a76490c640489d95d63c445834747864e45c468d4529804e0b8416d83d12845066e3a586310c5e1d8c4b189650b220b841e183d128aa2c4444e819b06ee0df43a38af6833718cc59580dd0aca06b410e8ad107e21e5c43589650c6218bc4b185910336056459986a10a762cec9a9852909be2bdc1938c50913b05d40bd943d15ed1d2ea5c82e107a2515236fc4f7043a227c31986310c5e067c29386230ec61b7c25f94b90e961db447189d713d623941f880e70aca164417083d113ce06b43838edd13c60e2456d474b913e1b7c2938633140e280236fc4f7043a227c318862f033e149c311876313ee1db43a5856505c20f44a2a94b9113a257c1bb86df06fa24dc4eb88e513ce16441f881ad0e0e2b6ea098175031a08144f786b71109257e293889f04ee067c10e82e107a222742b2876d0c86188c4eb831713ce0fc43fd81ad0e0e1f6c76e89e3071238c4783803b0479227607389d68e9718cc4f544f7968a227427b8377113e149c3198adb12be25840cf82e107a25154a5c921f161e1d1c0d68acf07e218cc5948565043a067c57a817b0f9e0b6c40d92d48e8f0c9ca0e44f7913a227c3198b451652131444f863315b6257c2938b290aca258410e819f28ba0b841e894552972487c59c84f70e8e1d2c5678b0f15ea06b40bd82051026207ca31835a96730e240638e3089ef08743118acf07e22c3c57a81ad0e0e05ec102819b103e22140ac8c930d7a2cc418c84f716715156317865b29920b6c42782d284af016c12b544ba7da0b6a95fc3d105c149de23893d6913f227c58cc19f14d5227e3ac8d85033e52d42938bab2896227c1c4883d24ee0bdca4f8b19161a149c90382210eda2b34a2a881f0f924afa93bc2f716320c341c4883d157e067c93b881f0f9252360d683c526dd512e0cf94b50a4e227c4fb8527289627caa2ac1ad0e0e0fb4311876319264a9c18c82e722e20dc4a6981750ac61adc8dd544b833e0e2441e82db0a4e512c9038a65056e515293bd277254d522e40c92d4a89726ec1e289e6913f1d646c2889ea76b187c9b9489fa76a149c9038bab09f2512c1e183d107ce227c17b8b19161a2b340d6948b0f824dba44fc2210ee22c6417b80c7113d522e40588192672518e17292a6a8ab187c4dd89e7227b44f495353b58a4e512c1f389f707a22eaca2c920714ca13e40cf89bb13ce0b6c69bc17b06fa0adc30882d3254e006c40e94810f7222d40d193b51a6d512e0cf82e089f313e44f1419fa8aa067c2938227019a034ca25802128c5520e02180d4a8db0ad41b182aea8c72fc4a4e544ba8960e241f2876705b208e4a1181b9291600b48e082af291a49025ebcbd7165d516610e89baa8ab149c0cf93c717825272a27c3d1077d512e0e78763290e0ad41568063290147668ec802ca4831d9ca51924104e94f9e02193e69f1b1d7ca4d8f8d243d1f1e3e3810ca87f27a4a19c4c113d550763b18759287e0dc29d6c14f0a014c8e6d9845520cd495686490e908aa37b227cc4f915e542ae9ac8538940f1304503419f8eb2067c6c2c3db28c53506a6582d8987f0f449d64b1994de23e61868a58913f0c346c2927f157d20f63af876307a20c8ca3683bc85ef2d0c1868ad0833f067c2eb876305ee17d43198c3f113e50a458c8d1b243e25444b088f912ae254c03e86b702fa132441e489f85ee18bc2fa819f0b86149c44f4c3f85ee17d40cf85c30a4e1d8c61f94291632346c472921e9a3735042a14c3f8c5e227e3af8c3f1a36227a61fc02121562fc4155489fa78e2f04a19489d8a4e27d217bc19f0b86175c05e85270c461d8c9038bab0bf63e3444e94cd044201f444f8c3f17e20aac1239255159a036c267810d0f421e8c3fa87c305ee0adc16c83c307ca0f445378b0d257f06b49b752559bf2361618694d6913f3614a6694dd29a122762e185fb1f1a149c5d592070bae02f431189e914ca27cc4fb84cd0c3e194444f88a5113a21ac42493e913da14ec4eb83f114ca27bc2b186b726a622049bc84df0e0a279c9ae89f09f1b0f9c0d24d8586fa13e49cd4d7780b64c8a6a0c6a128952fc602180929633170c2fa862f0c66513a51dc9f5134a1b7e1be89e289f30c3455c419f871e13e40cf865b25d113e60cf86330cb60a9415483770bae02f4293862309f214ec58c83c305aa0e241e8833d07ce0cfc51d8d410dbe28d451b8a291472290c26494948dbf495495f86950dbe22ec3de8bf11f1a042c6c282e51aed4afe5908a73165601f426492bea4ab2bbc5848b331646320435c876d28a935065208a7115ea2cc40ac817b1a8128ee1bb838907ce27d451d89a49633067c32d85f50a4e2c6416c4c81962e32f45774bf1958632f455c4b1981622c6464080d4963318bc61e80b10eb22fc251dc9e313ee27b4a2c89ba89f3067c319865b0bea0aa42e185d70a4e111ca5482d929b2150c31983770a4e188c1c4833107ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1674310554387ee1b143b4482b844201ec41547b381761ecaaa0c06f2a7154fe2f985ed0b2154f63618700aa771e04319856b041612eaa9bd12f04e94d5e40181f0a60754dc9ab9302aa73174c22555379abe35542298d56a6df16042bc85fea5f306b495392f926dd4e162d29384a62b06b498a92a6aa5f454ca97847eaa6b40b480a848f1c491a0e34386830ed154ce36387690d0e14e2a98c5071e7d54be078914c8b7b16f4189552d8b9209caa95c67d0cf61da2a94c2a30131549e1529220aa4b108c2d5923eaa471c14395552182ca05ac917551f8ef6461291ac0e7246954763c084db2309546e32b87510dc11afe36086bf0b2154661c982b4aa2f1dfc1c891c8aa2b18942658654aa130f0c8e8531f89ae18cc3c086648a6f088498f408b8a6e01b42264089811600040444e43aa122a825ebcbd713d909fe13f8e43052a0a247665513888e3744a88c5cf0ed1543e63885faaa1b540c30054cda99a27a2991d32320dd542e22a9004aa132a0c18689c4aa0f072c182863f1ba154169bb802d245e018c1824f6b84f20a347b554dd80d2112232bc7710cad1ebea6e8eba82b700f412087af02b5540e15585c90bf554062c185faa72f161c9cb54ff8b064d62a7ecfff205e14347414095812a017c03284ba84ff3f9c13f8ee4a9f73ffc2308d94a9f3409480085091d0953de7ff90230a123a0aa61c20b0422034467394c302d64d6aa7ac04d084953ce309847aa9e31d7c3aa865ea9df30f416c54ed9fe63fb2a75c6a529d30f9c3a04d138036344aa73c5f30bda46b2a72c5ef0bea46b23ccc5a70a12058e09b93928107040c3cc808282bb058c002815ca9c708bc13e805527af4f5c11e489180ae19242ca829d0b6e116c448503d826e04d481e54e18b864e42a6fc3db23a1537674f84531d4d518e5278aa5078a2a4a9fec50d2535343e3288d0f0db52bc69fe8af120c61144836488f8b4a223a301c30d0c0533e63088cf8a8b3169ca315417844251629c1c6c9282d4b7e1be9382a5a31c6c96f52938c564a4a65cc5a119710f4e38a83d2a5331b3c94c50218ba64082672c60f19c946e61fc92d082f305ec0bc50ed80ca43b2721cf5b04f63bca71ec5cd237138ee2568c4884ff09fc7a74e1d9fd23f6c24b8e1c9c6b38f47218491092a121c71d4e319c6a38c424884951c5938c6718849720bd38d683e9065092638d282ec48720b94fde115856a9c9f005400e80969c87390c24484932179390e72184851c9d3d569fb8f54a9b302dc1d9814b038d007e00b801f012d53560328c48a87b3bbc94d8ffaa75b2a5c58e830b1585438654e940715193a26228845d213122b6031943c907320e4456495fa75a257c7444f559dde407413f8f54989b313488690e108b637928dec22b09b246f2a68c0ed0249532e2e6826ea9930b14a2751e195e60de451f4f1d9e3a4782a5dc513228933e62e68cf88517361c7f3828b1e9d52a619a83749d5f173475792d49a573f9c7ed84611b0d349669284531a554ffe230845521f14fce11c82d89e3b4fcc9ff8f1ca5370bc42d380412535526ea4d8396a3130a3c8c44d6585263592909c1370a12484aa51c34f11c60d1aa4ec34f29370d741a6541d9b1e2f3469a4edb8b4a40d26b9c59b2259353676d8d731abe35341448d529ae7507414a827b1ae55076a0e8dae9db7526c14f828705263b6aa4dd49b1d9e0a2c785549b852e09f47b554959bba12142488de2a8c7167c2cc8f46a8ab166c2d085a721a9514e2428f84a87b17341384f319e7a122c7985435a06a1434743541d84fe359a9d1c5170cd5460e8c185a50b4e40126cfc66f0ce2367a8f0d1e11b2e4e8c6a851e1a83a4784766541d852e09f47ad54139b2e0a546a84e0f9dd6383c77453ad9d12142c2868ffca7470a5c13f8d64a01f19bc34c4d8d84fa403a594cb291ff64e8c6c54b2996524e8c2288d8c96532ca46c853a388b2117c7fb4c458ebe1d646225349861628a296ed43725ca04b44809358a5ab4b546cb8d8d08a6362a96ad34908b611847fb4eed890a3bb2921caad09862a9a8ecc6ab23b106963af87590e7606948ecc69f243d47161cb83312795468e82f8dab08c241ea8bed17d1b7a36d422e8db8a2fb45f42318461211d45f6849845f213d403e02a8f778b425292740c23b23b1391e01f850d234538de70584551c1934de34593ac9a3700f469e4c818b42090261fc59f21b12ce602b80551eed2ca622a90089633400c80784551b312bd624384911ff124de57a8937200211448064af59ff64024229901c815302a49eb4af1a7fa117422b905a95b71d9c51bd32d09f9195e2ef8656940f514c4b049639d82141c751495fa2fa3a0249bc45708ba3fda471c14302e5233e22a8e46913f21ac3e2489d843a4b7242ec6a50e011ee61c49429031a4a64a09885c8e970cdc0274747858e032c16d46df8e0e06b436f472f858a0f5c16c46df919e1cba294c2c507a20b62293cc3f069d13de1f491a488e736cc0818e36833f1d9c30882d3297602d410d419b9632067ca5a819b0eb2361450b819f113e066c95f87591b0a29042398763071250a4293819f113e1d2c16d8747286a508a239ca430eda18cc31182db056e28dc5148a2f146615941f886b92389066e3ac8d85033611cc5388527033e227c3a586310c5e524416d82e107a2) (ReplayFast.packedGroup 6 0x25e04b809893b30c2c4ec51118d061402332c32306e9025e032801f2822025cad58073085a104c94994df238a230422585770b06199455193ad15324444550466589b61e0433251118bbe4442949c06528224cc454191c580ca504404b95ab20423dac8e288c10c5147161cb86cf238a0b82888c4c708cf119c9494ebf9d7e14248884097ab5601949b7809699c7125c2468ce2a36f18541d882d29ed73dac8db93de90832104232c41b08c9025e04b9411257e49e2ad5d5ab00ca504446055ab8a7e18a2a05d471281556a650e830f134955261629548ab4f0f940fb55a58d4e16baacfd30728fe567aad1c1652b430f941a6559fa2a60c02a2cc67f0a014316a2a94591e4a16547914ef9a18a193c77c50c5a18a193486a559d845604aaaccd30722a552c61878a9a9fe73fcca5855518472019420980432aa10026172860b180a00241604f83958e0c2c5974f35958e0c244f64ed39e6a3b4c1428f229e6b0a4413c8f729dab3b5414882791f053b5679a82851da93eae2c48faa916322c4566830913e547d61ee91f4ab2f03bc074847ea7bf3dac76782851e153dae1488f6aa79718d40cd531985c202c416c4a39a9be28e23e8c5a70fa14a4607683048fe71fcc212504989a24c62823c6cf27950f06166871907813eae16488da912300c44484eff894e55025e1c5830af617ea17ac49705ea40fa404c61705b51b5613991f900ce453217ac2f510063a3a28cc519094e2014008801327aa112a17ac48f092a1b5400982f5100a2f0c82442f585ea202428d905490131b54247904701763eac20582f510124f7c2d58eff20a221fc2db87d916f219bc948480985ea141402b8eff10124a4236ac2f50a26566482795970daa015c17a85050a3641544048efe8dab410c36a8579100a004424785810896129c823559b894e112aaccc4952091565e36a857927bf4e046d046d58daa0bd4948c513209d1b5617a850509be04dc28d86d49787411c28c9042901304dc2078039045e21fc40492390fb11b5624790471dfe415482784810cde21fc2a293de85eb0bd400a842485eb1b54948959702a602f403995991786175c21193b7084a0bd482746d5a522565c0398153017a2f0c82795990bae108c9db86d508492f0e8ff852d178656668f49050978747fc2928eff1786410aacbd2e31b41522eaca87c129160b62acac1ad078a076a93cc013008649e2962c2972589564e552830f13ed31d61728c74ab23148465a558f8b0615ec2ff558d87c24af2ac5c685065d562616482d8ab0f537c520554987a20b5a9ccc7812309317e337813727310eb61d6832e83ff0f4462f4115808a5522087c10f03fe04523cfc3ef02f61e7a3bfc43716fe0a0c60443bd841e0ef21ffc48b1ffd0e563bf839507b60ffaa10c78307fd4d0e38a94208ef30f843bc422984524d0a9dac76f27693d3e2cc846127c509f613d827d1b0d35966b28f4eab0b1044997431f827a0c7aac1c59b047d5606849908f08ae422aabfc5f10bee1642abec5870afe17eaab5c4912ad555ee2d3859b20c544b62cf85990b4644b2abcc577089955de2c085790bf555d61fc87810c6a1da2999c3f7030a4cccab9c6c506e155c6192836ca44716ac911556fa43e197a3c5c4d725d109563c58254aadb1db41c1556b883246742498e58a4bb1bcc92e54078c56501aab4c233013e1e1a448c10311212ec62d28bb1201d13c609b850b0cde13c25b0c59b052e15d495d8b60832f065c12055678f06197aab2d02101f25502ab1c1bb2ab3089c0f947a781b61e9a434c87510d1554e1fc863d0ed1530e11180d103e9199690f866488030e3c20051f7a98647daa34c33922e13c462e384468387070c78852fb8086554a396d2fb0e591086210955928d1477e9b8803d026a477aa34d4690841556628d9558a83f232445a941eaac30e1c200555f838a1c6c1de555b8b8e4ee297ad2f510f551a69db9558a78716a435844418c76110425d52918af6108a788c1bf005933fe1be8f108abf08442af4cd7838a4a4204dd34501364b7a389c7130e2e1642635c0ef0975300e05c8480977b005c014817296eb004ca3446c78b8a1b1c2c84b5180ca2fc2210cd0b092232dc6858421092a20140258bd49153012c05980d48cef15d461244d585c64f32210cd110aee55642d584d508423454616845708c6335c5d693bb008e019467f92e30a0a1474aab8c03012e217c01e82770ced10865ba846308ae15dc5a884211152144c24a8bce9733144c5cf48a9884a4b8c0088b9927862e7a210c593084210944548c2496a3164c94e8c2511524a742898cf691531414337955710be215c3f188a916a214745fd4b51807a2ef226ad5592ab616ac26a8c6b097e19843238b5098d713542d584bf18d619843278b518ac62d4429d929caabb00740b944d589aa30b424a8bb689ab2f5426a849518d5556eaac8b758b56341226ac5650c9e2dd408384d4aab332dc2488d0aaaaf15842b1866f09d52ef65de82428f5b1eb48b55555823a2402aa9c0b300595546058802ca77b15942b193bcaa9f0a5465951e5a3ca552aaa6c5050849552e2b08563026e13b2aa4c1450059551e3c4939490ab015c21c44d589aa21543ee41b18fde029c16181b10f0d0c7e33c831e8ef31de41ff40df8b4e037a8c5c03501aa03f48c555458e52)) (q (ReplayFast.packedGroup 6 0x24ba1eed5c30dba0f7446f846f0d1e151c475841d16ca23b447785df11cd23b606d913d1262177c49648eb91e225fc06d892a8a8f570c36e88e9034e0f7446f854707ca07dc05e841d120e25cc4c588f1132a05f403e84d30f2a04363d0810c883b008400c8093189e1adc20e896a91d3089c8da43dd87da0fc489e84a107ba249246fc5630ac2261a36ec7030e0e1c144ac942d11ee25b4476898f132224f42c2c5df19fd151eae1846f004200640498c4f0d1e089c2c28881116646d40d382112376151cae69131094247241c38377071e09d436e8f1d1245151e47e817d12f111be01080190126313c2b2846f11f625cc4b8896b11ce25b40be876d0d6e189426580dd04421c142748885237621bc42993530a8e128a274c3f1127111be2088413083a10bc23784e900fa23bca3d88f089d31044209890709cf51ec482446f8826375220ec4110826262ca3d8988880f104c20a8c9f080e4dac47088e711d2570c29d88ed083a23aa203cc9f0b1e15f42c585850826105420388f511f623f429d95c311fe240c20ec42f08da4372203c0fd193e008420384110032104c20a8417012614ec479891312f2237c4b395c302de01f44bd8ddf1bde37546a28dc708e211bc27484e7086210cc01f841d237d23ce2828411082a23cc48895c312da11b485d8ddf00f61f4479948f3882601f4479842f1ba923ce29d8415122e570c4c3846d1bbd22ee8c98021082200642098415082e24244cc891d2b8605bc4c985230d1e14ec4ba898d1176265c64f936b130223cc049842f00fa11b46e748bb8d6e104c20a87710bbe1b6c45d88b910de226c9b489812b9a24d49b3895711e523de20a841711ed464e25081c90f0a009c00c841507b6472cac24ff5878a48aa43bc6b910ed243620984170d6e1ae448640ab8c5602aa1eec1b907b93f7e7518eb109163b124b2c76f24fd25867ed8fdf09163fa23f8c6790fe1257607784bc92b31c1c382894692ab11b48c949538b4e49624a8c6c506dd1fc609e839b06421fc48f144f38ac61584279494187de0e0249fc22f0b4218249a59174927344f4496493386460dbc1b6875d077924aeae6893284af16fc12b490f84b20aaa43bc93f0ada263213fcf6b04fd1286250896510ee1ddc9fb84a112ca1f5c4ac88770eee1364ae8895290ef25444878955227a21dc7fa841108363ffa487c90f10ee25740108411082615045f88961189e51ec4a8490fa27a21dc7fa8411082a074a43bd5b909422594013801901aa0fa443b895511cb1ab43a0487789422594428c3e90f151286428890f094223944ae861f10ed2396aec8c9f12a521deadc80bd097e214448795c312b244f44958415220a11b44a98c9f09b225744728ff512a21dbc82495d72b9d1286428890f044e104c20a856b25d21d644ae84b50c3e43cc4a9911509424412428d13d1256104c20a841712720f144a08cd710a2254c64f895d0c06255c472485192b244f4495849f08da464c43b8851292e329249cc1c9004e104400c8415127225749848e3526d60352984c1c9004e104400c841509b6576a64fc413082a18cc26b84b4927344f44958413082a180c472893912a6255e26c94ae927344f449586270ede105420b856501ce498c4ac8cd712824ed446688c310a64de449c896112a2327c29f8956a27b5734aef95ef2be24cac4a9890f12ca54744ae876f2be657d44a0861f24c644f44ac82b7261157d6af995f12bbe57bc99589652a3a2574ae68953121e105420b8cd724c62562af9d5df2bde57c49958965121e0f142948940abe3577c99595cd12a6577c3bb87d712b25746236841108261054adc93f72176437408f95d11bbd57beaef95ed81a256e2a8ed51d2bbd561606a9584abd70d9413955dfa9be577a47bc90319ae23daaf4c415082e250c66b896cabcf445486195e5891643f2af1c0d52b712436486856d122d4c2620a84172612155c108875f22991f5e20a84170fad36163c18d84abc3396c6fd8103205d577eae689532b72009c00c95d901a957760138411003210540e495db81aa4cbaaecc41108261054ae1895912a211b485d90dd083610bc4aa853b12ad24e620984170d721adc49c856d12ad575e208841321e6115486855d586460d1aae9c2c505ad574622a8950ab9f22943d4810eab9b18fc209841501f212f2ae5d06120fe141c84355c9841e08240f955c78822105cae390cb0a163a8aae3c413082e571c22990eb0a123aa2ae3d11f0a123b0aae2d5b700560084208801926d61e2c4708911012623d40b9807d2b8a371c2848d44ab8b105c6f7478ba6d6008400c80932b86089c9b592bd0f16281c20d95c511da10446e3807d1205571620d8411082a371c85d846d11d201f447e4a078822104c20a841712ce25b423691012176141c28484e1220e3ac44b5853f0ada281c1a09072ab8706ec98455c18836104420995bfa19e56f66e395bb88b642c2adcc411082a4cbaadbd1d112a9380e07c8e02ab6b15dc2c185ed2add56ce362836f246650eaad8c1b502ca07caad7c68709f553d694e94f503e10f7611283dd03e5385e1ed8387284133d667a8e16aacb55948a655ad86fe290a04bc09700ca0264a0880ed2b562304aa055aba60e312418253df8ed2153c8885293867e0b828e2c3c5227942061c595729d2f3a5c83185092101) (q (ReplayFast.packedGroup 6 0x24f625f956a84fb09e413e493b8e1e1ce206fc04101bd24e62d494e08eff2e1c3bf43ad82960eb249ac783230924c62cd954e925f146c9db492d830a55c2495c4d72a75249e2108bf4924b10846304923884232c248ec42119e1246e2108cea9233108461a4917884231e248ac4211921244e2108c1e92231084674490d8842331a485c01905c6219c917490987de3b7236fc3c50dbd05e611a8178920f1064a4a487b843a21ea482cc831835038e33f80e28b9b1734920490386fa32f247fc02b1d9a3b941438d5085eb410417a8e2891fb219c185895a91f71ddc8d248f7806a538a0d9c6b902f60fc42b081b3040a3b7440982ed06b523d633c8c37057923ce823854291e3085418348518afe08dc2c385fd0dfe0aaa35ec6bd10a1219e11c823710ce0bfc9bb820b22d24c1c37188ed8eb24c72012c8ed004a5242476c3e527e5219e49383db27e51d1600c80ef07ee063436794bd120252b4057812a8e670fa490d47318e661d1439844a5885e212c43384a50ea2375a473d5991a05237e00c91f690d318fca3f485d8a5a072a378c6e70de21da2418c0b325111f5e284907e8f171b042ea46dda03640542428ffe8b1f448472a848f220115f600c87150e3254fa274cd9f1b4a19e46fa44e19162390a26dcb2f296227b2250d5a9147d107626884c31351105e20b8db508b6424a20bc45508a636f200cc4a1289a006220ac5a3083d104e22d905a882336a42298dae87c31154230906c87bb047c99743d98ef648fa1eac77310b900ae13e8d64804f1b141b940218f2a1f040ea401990620084015858f0afa0f741ec86b1097e009c2088019082a479c1ea936b25d2121406a8e3e87b300ac25f8021004e104400c841523ce4b5c9b580d51c9a121471f43d58822105420b90bb2202141c883422580ae4622015c3d9082a0f8487e8411082a104c85d8831044a106c01583d51285104e20a8417220100ae0108c9f1062106c4b384db11ce037411295e90ac213a401583dd0826105c270850912d615b449d88fb044205ec1be92f7035e57121f0c3d9004220c4112802b07ba163c2be8415082e1ac41f086951296335c4c98c9f11d90f8620a910687b30084418822500560f742c7857d004e104400c8415082e0f642a28cd70fae570c358894b0d2a0f8406a84db083a43221ecc021193e20c401583dd0b1e15f420883d90d621b7434a886887c310441f046dd932611b44c043d9844a008464f83d9128e11b44a243d9804e0064010936b1062578c1ec878a883b106caf443e1a1a6123472d43d78e220f5c8144021883a237c4be83e11062008400c8971189e1b7246fc41d082e1054112894919ae263c41888df12e10f8624f841508260f84a5748efa05e408c2838ffe91d740b42eec3ff202911be38883d50bb91076418802b07ba163c2be88eb08de1ac4477841c91d711bc47584a091df1a5430f912a91db260446f897491d720c4112802b23a210141e1837711d60f3c4a548eb8c3e507c9f548e987ae4b22470c7770e7d0896112883187ba464c48a83e52b6d0896418802b0d2a163c2be83dd044a1ac42088415220e21a6869848b2255214647488691189162e1f687710b1520c61129193123a510425040ab8aca02aa2c2cbe9214d08963eb822487c71dc42c2422590a20f8c41882252bba0f8601583dd08221364627896712fa0f844bb42259062089442883dd093e11b462784dd0822104c20a90bb21ba440c2298b5b140e25a2418c4a1045a56321f1c851097e0894384856107da00ac89e84a107c6243448594091226136464f88e1123224443b8830d0bbe189c4184851a5ae104420a84a11c6a009c00c8b5b01a9162e3129426844b08944c783dd130600ac2088c4f12da0f8620d85df219d08961ee83e1255a009c1cc858b05a6089425043e19306009c2088019082a136c997885101a90896013801916b656341f0822501aa0b72474c4e1278921de71f8e550a0e396a015c3dd130a23a443b88eb09b6327c4bf83dd130a163c015857d082200642098415082e23b44c887d72b861ac48fd94992182142c0b98e9e91db21dc47584db193e25fc208841508da526485c48eb90ee327c4bf83dd130a25cc47595c311be2642475c3dd130a25cc47880270822006448d80d5018e4e72474c41b12e521de43b8995004e0064474877725ae4fdc48d80d511e2031c2688e5091d30f742c7857d0d6226541ee89850822105c4cc861f22424344283912a90ef0f744c2858f0afa25cc62788e90d6221dc4c895c30056104400c841328fa05ccae3487787ba25cc4c2887711be25fa474c87712fe1f5c4c8897307ba261446fc411082a11b420d90ba9177371c6ea84531bed21de627897307ba2614010801909b21b7604995c08a8f311494844e7a796197a1eec3dd08df0f7c250441d8826105c35b8876880f0f44191834487bb464c45d840707ba313caf6891b122224642ef89190c3e449a1eed193080e008400c8c4f012611bc1ee88f51222238448c85df00fa37da1eec46f00420064049853b232622ec2038c4f083a1044209841702de148c1ee84e7044223bca3d88e689cf104420984e711f511be29d88bb2326101c20e8411082e241c48d88f102de08841ee8522883b1dbc3b6899487bb570c2378413082a23a410883dd0c4612f44be8627227a) (ReplayFast.packedGroup 6 0x4c869909158a5f754ac97d5469a8d20aaaa4cc28f05063b62a4bd22126a941163b886e0a083045c8a887509b47368c8228455208130fe2d185a7187e3d2aa4ac5a90e6a543aa43c0b3097951f6924800ca8d31724a9b542b83321e62849d0930ed1509e17d82aaa83f0cc419e8150822b0454006932ca32f1b3c4c4471587ea1da48cb8714a82705a40164f2d8eba3cb2919c3251301457691987010d8a09d2796c6190d992c0e9d48522920b24148ae8b031e5950363ba865ea557006c95553eb8d0647fa61bc77b186d4f5e106821902494f16620844ca74344bc136539ba6ce51c40e35379a41254da9b3c1210232086a9adc6cd0ed1487e1c58cd10e0138e603382729a4b006c90f48cf9c72349423088cea6a714fc6208448a69f0dcc1988374a697230499fd153265d4cde0238b669c8348241394e399c72390422d8d22a6373c2c89552c792c6143490b47158e2a164290fc011243d1b2e96386cb0b214c2e9d08b44a6132bb458f933714694bee3418522a5ef1a0c979d32d23fd3aae34186d09d37306c2254d3d9a7a3a946a384551d5534f669e846108a634fa69ecd3d08b63a6a754cea91d4611546a250699b5641ec22d90688d9b1b343648590a5d7070c2ae52e78c261da296ec77d0ad54b3e668834aa573372c96290b49e1714348684f059e063c2c2298f04a557008c0c74db9a2a20d2a6dbc6ed0dfa1da2344c6890e3936d66dc92ab1b6e11446da52ab88b2117c845522f93da1cfa717d3f312d648ba716cd211c5a115471752a9825a086496e5295816a03ea8f6c44919b614d48c7821aa13f1d6c3b3865ea12b32d45c88461194d3a26ac08e89213e114c84a509992ce312a7d7cfaf1f8536fe8f68dbf1b96114c6ec46bf8d7e1c0220bc4172132422a673ccef19cd4a368a98e34a4b348bc927c75d07a9265e362870083df4fcc108820b132e07ba922c5d12bd506969f98775034a197a920c247086e086c4b49536a45f1a943b9873aa45709cc0db89690435487e00e8a06a43714f40e552038422082c0f951fb8a661da28fbc75d0eaa1c028f7d34f23de35542318f22a3df117422f8d5ea3cf0194aa095aaa3c754ac342834c9c27141c70951dd831e086a84cd09908c236da847c3f905f617248ee4db9a12a36e422a908ea3bb17ec35f8970a3b314d422451c9808e4ae28dfc389279946ee1ae93cca36b050c01651afa552407a39cc96b0e71120e3898482a35b0fd4194947100592efe5df9370a357070c2ad412b841a086409551a58e26155a8ccc7570ec6198a8c9d39b147d45ee16d83af05c11bd637a85ff072e1714a5451438b4a32ca8a0d35d27d944f61858ad08907184c24145538aa6250a89dc7130ab90ede1db82d2a2630c2456450a78bfe4dbc63883f505a5424e3898d3a8afb0fd42be8768a0ff06f401645e78ae21a442f3505b890a400a5b5c18502a1157e2e38efc812b31ac04a447788ee1c5c2af84bc85a30fbc0bd8b6a83830b440e092aa9d033a0414782911bfd41263b48c411c7540ce3378cc6a053144c9714fab8b4649127c6c50d10f2477420a4e3d9c7a55948104edd83c2086a4b1c9631d8d3b3605b821a9d033bdc81982971b3526261c489889c8711fc23e86130ab538a617d94228cf71ac4714867b0cfa196c32e87689c5354043584df58b4208fa600c377180231f4a094dd78eda50324f7c30913dd34ee3418d3a9b9f31042254dbd82761ac26d2c5830af617f26cfc5bf0fa92f7e3ed878d17bd1a4e2d186929acb19bc5bc409f813e08cc02a92eb18e933c61a9831e889f171c22748f58b9217f21cdc39b11e903960728482912f169444b4ceb87ea1ddc3888c1a97db1094211801122f50436110810c85132fb4144424f849e285a674c33f28d1335e4bc8bf499a31a9c34e859099931dd466448df87ca237a664c98d0cc5317e0cc8c5e998f04dc28484ee9987144c8f44cbd889a2fe2658c76f0c3e412264fc6f7055932469678954988301b4620471b838a1c6c1e8942a990706dc0f84c798902184c39f4c6181ee00b2628c3e711c9313e06980cd12cd2e6e979920282bf169414a8cc317350006000800b02bd18ae31594c0986f309c32f4c358ede187c98d4c278ec61d643804c21845e4f5a086c0dd02fa01f4252810c8caf088403e924f0cad307e1f481f69837172ca8847eb8b7e016c172843f0fd60e9a00cc0192b692fd600c930a97cf00647d54115803204525c3c0192afd2d9600c92fa8e27006438946c780321b1a57cc0192add070e00c81c2940f0064a8241b7803206da4f6c01929c9266600c94e68d7f006435f4997803254824cac0192529264e00c953e93230064740498f803247620d2c01903491ee600c87b8931b00647c6498b80322be24c4c019290d261e00c8be6930b00646284983803233424c0c01926b525fe00c8cc892fb006499f497b803246624bcc01923dd25de00c92e692eb006494648d78032235a4b9c019243d236e00c88da8e8700643a14971803246aa4b6c019235d25ae00c91ac92d300648a049678032450a3a8c019227500b600c802c8b2300642c846db8ca21d4436d495b85f60b6a4acc2371e3a09dc00f4957807a252e33893848ceb19d40bc49499842357a4a3c23b046e0e2c4a84945a08e0e5a144c437184e0a24607494384261da247ec8fd123d)))) (q (q (ReplayFast.packedGroup 6 0x2ef239ac73518e1590e323902cac8307ac0f2821aa61f0fdc0a3930eac7f00f449f4f2d8ec63cb2b1ed1f501a94d2650e9349147d58ee0a3802c84ff09fc3e88ee4ac731d943ad8700a4134824b1c5621a67e0b6ab0dc2910fa157b6307847a837f06fc2ac55538aa657b2a8ac60f09014b9e8d49514a03f3ffc81684971c492ff65fe90cea0271724948460f8c1e4b9a670d47f19c136de30786131b6d18ee31493b90c76474a17ed5531d660bf2720d5431c81389ea119626896f12dc25a9327041608540cf4e23a60e1e3a710d63b270215ec2bc80471c9e4734971851d270e588417093310f1e586c1cb85268913388c71084891c4d388624a84871c41388e7119013091e407a244c489202d4d2e9a582daac7758ec8e6878f05b6185c997563b8132473416d82c9118211fc9974ab3899a130455952098bca48245a05639a4122a825fecbfd2251472e1cb8f8d23954f5625393d519b54d6e1fb935aac6f567cb0f5635a57e4fb2670c87d0ed1255e4ab929b1cba3b8c6708ef686170c2c5375633a26e2bc455643b387663336666832ea1330b2484c563187ce4962b17c6c512f9469e55091a7168117f62c085790bf94da654e9369153158b68a9925eac5747345b38994ac530cf417056278ed24a448db4f839f062a6ab12d1cd1c9e281c9d656238372485ab10c54125c5587e3d9955f27d958763b1875f0d1a261ab0dce4f239a1b8c5038763269d21b654e8aa1143a2a644368a8c9fc72a6c5778379147139e67ed8e790a123f8aa9fc987097550a64bc8304a72f0d9c1a55377aa7e2a5a97ad325130548262f185df15450c2e527830b14b1426613385909f1b0f6c1cb45e78b2e179a2bec77b0af9317e2858c5e821b132408642338eda08ca041c28f01053d9e9cb909897eb00fc7c64be7a6ee2fd24bfc57917cd1ee636787b891b71b8c4bf44778dc6236a13dc27b1ecd070631b847681e303c40e047098eee4fda371c6e300490956123920883671c240d9423184620952603c21d25e902ae1f880aa84670df460341b1846606c2041c03501052146428957ca62b0f1498a52f9878a4be24bed42912f9586628a93aeac2f0dfc4fa5485ac2e1244a425617a0ea121483e561582de4a22b09cf351535255e8028fd11dd2255c73d561193d20c245614e1f86960eb41a740918026024254fca9f15062a4c70f8a98ac1f2a7454c8a83085e1304233560d83361b72b05ca9d085e2a623fbc24d0fee0c7ab04d01b1bce0a3c79c560786e250a44b454b1a96208dc1b65497a92e17fab02c61505b519b633686209c3f1304a0444938926389c70f8e228927124c7fd8497203d124e24a84932005580e33293ed05b118ae3fa884b0c5557c6af88fe08c5718ac96182b708d61862b00cdab051e3c1aaffc47b08fa1604afec01b04e157ee16d83ab05c157e68a982da932b50a44ca415f8cde057aafbd249056957d600e91fcabe7418483584551b5957c67f484911fb5560686990f508aa37ea16ec3e705b941ce8309085091641ca604d08520c2124483c427b886e09ec1408c089ecf3d9c21b4f039e063f6a18dc0550b720c6a6d8cda7092e36c28b9ce33210a123c839428ba2e60a2a7becfe708ba3f6a7aad58114853b4e4828f55052209e476984511ef93b567aa8ed5090a3b4aa3ec1bd12e94b1e19483b8a453508c00d9480a12f02f4a3e909e9a5b2c0c1a64a81a12e36ea53cc5890c2a539c3b44a6794ce29e4a048a809a4f48a4693848b1a5948a624b848d1bc5485e05b82d292c7485c963922912c557be9968974a12f429478b8b61212d57b69969110abd70a3c7a055e99bce578e861846122254a1e8fe8d2f250d577e1938972abbb048c08d821aabb70c9c4a846cb8d961da200cc77b00313b3e123843700c64b948974d67a4660dd26a9c02b1dca354c1418ece84fb18d4a65402b805609f4147828d1acd3d9e6298279181d3c0e78182791ecd576605c847cabaf1c5419755d1a25e09c2a4cc4871b8135c6a4c8d7104f23572ae7c16502d600b2ae6c4571bb5571e0be81a3094a1ed278dc4591e3537166e2831f1b3957160228e4f02e5570e8f59174ab83091c1379209886e48229aacc4b26a956e62c091a0a78b306c9e25355a0424d54223493f881a24faa9fd53f146956de22d8d5a824f08ac09355b583861562ad4cf171b760a5c852558d87ee25a4016821b02960dd2601c1c318055606552837915ed4d06ac0902aa3bb47048ee4c0198024d02ac2d52b0d6156066ca845b201522b631a88acaaff23546c54beb806a2faa8d1d1a32afe118c22f9062aaff369c22e8daeaae325a41cb534f96ce4d3aab7c5770b061ac2863d0e7218e114c88c556b88c6355a91bc45708b2357a6ecd2372ad643dc2318dd8aad7115c22c8dfc98bf00cc62f54539f16514c7ba556586fe29c2aa7cf6d09163dfaa9fc37f163d4d3e8e68969269d54f623f8e34aa770e2c4a395218ef600649b2865f0e0218bc668551d8b5a20128eccc4123b2086aa88d1f72a7a544a3c9c26f0f2609b2a82c4611b3154060c686cf0cc9539e2e286d0a9cb11546c754e39aa2117c7744eeb9aa23bac22a8ee8a7e34fc451a54e186521d42a60c03f1cb952f68cc83709db7168476d5041823a4102a58c6cd06e14ece0bd93b3267152b610a8667060952a64db807d14a1) (q (ReplayFast.packedGroup 6 0x3b32209d2c11e0d10462088f1b1aa91046228845f1aad0e7e36c859718bd0dbe1be8aea856736fc46784972b7d0a0622384490b020e7a086c10d05660a02145c53f08910a06086936b004a54840869365080a0a043c0936b004a22dcb07836f064e58aa140c10d26d60a048d183e109ae59248398e53236216043098447089614b462b93c68503043415982810ad2326c1458a9687c3104c1f0841085031984086c78126d600942028a250bf217b42f9925d0a7e15043748e31021a135c32d857d05020fdc4a895430e2646e4a798d6f09fe24b478886bd2c4a50644b1961307fd1af649696112c4a5064143d4fd162d0a0692e80251fc648b420d8cb5050e45544e287132b5e3bec35e410d9c6228942fc853f0be610143c0936b004a198c8ad89731ba2588405e95db245a0a0450e89c51532043454e4dd3ac9e141c6f284511ba5593e6ed8deca3734dac01291b89c63289437485410a7e17b42f98e3109ae196cb248781017a41cc0598e5310fa46c467085891286156c902800c9c6359447184a25880a2894b2782ab2c1d5766aec89c4ac9f593cb24522fa6d60094917564f944a1014155960f2c9e59463c086630c5e456c729905cac1f22dc94c8542a9cb0df457753df8a5e4f7a803c1031b8d2896512900726df135cb1050078556594451284d7005610142eb936b26de22dc9bb853b1ca624b48039169058a4e7c16a88e50b0a034ca315007938a287403e960e87ff2c641ff8ff929ca401ab28ca250556593e26b936f2c9b394c8394a258556289469fc78122b65882512c40500564dbc3c0936b22b6394c82e9377138a133cb1b8ddc9447114469f46bd9432286c51286bd1445592e519837915d558167219072a39b0ed48e64d6f8ef64dac01286852c0a264a221c18b088535ae1e8944a85032ca41438299050235bc2288d6aac6f01f450e4ddb88a2376a8dcc951004e1a141078209042a264c30a91b8a90f125c6e34db1815a521a6d3c0bb2c6d34860f69288888703dc2214a719b623482530ca61142e0df45384413a0c6104c6d343498d0a54ac1a45649a0c2591e7198497210959163ae85d4ac6707e49bb562ba66a2be2b12c0d3019a2652b0bd47101a95846b088a96ac071a0c27d55f1aa564f0aaecd617134957165b3837f049d513e166944eaaa70b3c06a5485859a1642615c34718560d3a143c28705020a646b442879b160a1c7a8541382ca1d0a30cc3e505b10b3e05982cf0c314eae14682991ab54e7e31a8be6a69f004422651eb86d20d2a832d1eb04814176a42906520ba417a96ec0fb22a1093e1278a42a567007476a51cd8c2a1c728c1cab124c62aaa8b2c2552ba1173eaa085ce8dcb08e43728cd09ed754b40154d539aa24a6c6c54c4baaa6086a47fceef1b220a4c7f0402b91fe354c01591648b9f4a642238c4b0b9e0dca557c63f155d2a3e5478a1e95fb0de41bf8afc955f03e41834a8f951e0df45574f07a5661642781c7d11aa11b562e486d4948f3bc41498d94946328c41bd8a469dab006c0e3912e9da71b341b74ed1a87647e2372c6110c2a1b92727c211060d38860a3832e998b4544a0c417182e2504a647d07b1b560a5c7834c77a25e49c225ac98709692d9e5388b0f078a2d1252dc679127d24f658f85e1163921b65368b33078a2c2213dc27b089910ee8ce893d087520e61e8939e8877434424a8e3e877b070caec427f8f12296a13dd1d71835025619183bd0cc9007e710941100ca026408f8043003e1d9c04a843707ee1d941fc83f300c24dac13f93ad087609ec5598cc5191e2a642178a8d153a0d4c29c93ab18ed10ee04c801f07e6388408f83f7023a4b741cb427f98ca007e00f8e2101320474a0891c103c2571428e809908760ff400f8e2101320474a0891c103c257142a0809926d609fc71094110876019408f860110723b4c45b8af0887702647109411003e047443691c103c21504ae2427f803e388404c811d282247040f095c50a8210ec00f8e2101320474a0891c103c25714282804300ca047c9b58b670c0224dc13f83fd26ed09fe13f8fda887721b437f8e212822010c04c801f023a21b48e081e100ca5714369834123060ccc2828051023e2d9c8e689370dba36dc23f849f08764a6c778486d803e0cf48e88099003e3884a088333023a047c1cb8e4f1da1007e7108099023a047c96e801e90730264710936b023e010c5b393ad11ce3b5454b401f803e388404c811f25f9007e04c936b0c023884a088065023a047c0218b6700e620e400f929d1e063dac29d856b0eae1d64b1580952c4a22dc4364f039c42007c92585792be1007e41c80991c424dac300941100ca047c0218b67003e3b4c45b8af1275a239ca428f032c653b4e7108099023e0474021962b1c9f1d5c2b5401f9c42504404c936b023e04743008839072e0344030806500862d9c00f95f10ad625fc3ab8777275a4d3c3328e891da6518a41cc0991c42047408f80431c9e20e4925936d0af215ecaf8856b0eae58ac29355f18132388408e94112382018408f804316ce393c8e6801f072e15ac3ab8759269e1994503921705b120e604c8e2126d61804a088065023e24dc9bb95f11c425044030804316ce0e5c04c811f023a473400f86dd2b3e15ac3ab934f2c0510ee7fb8f51200a3f442df843b10724dfa5ded3f303da) (ReplayFast.packedGroup 6 0x3e0a1dbc4a9017215544a140b7816e250c30a83b6a9431894a5054698836371a749ce9320be142483b5451a8d20ad286cd1131bce438c9628f38987f30fc86c50fb846e01bc0164f4ba95651422cbc5970b3a3d04a528df69c033d2c70092c521f532766fc8f4321e64b14893411182223272a23cafb288d1f5e83087d71d2915562aa8480ab1b4c6c76246cb8d9614e2a28d4512b195a7e16a8344aceb051c1a24ea788aa3a9ab38cedf1dae0b94777523383963c44157497d92fa16421b6d23306da0dc42e89246a46708ec9194bafa51a0b6a5c4d3ef05b52dfe5c48baf12962dfa183c1cb060e2abc6e847918b461e42b22ce57224e125c86756398e5236fa072c0b90aa203927bbd0831b5a116c8354ef38b4a52926add6791ab5165e6fd8f451eee44aa2cac59b0b2e16547a54edb9db63bd42ca8ef28737182c1cd562f9cae449c2479102ac032c9c5668af3280e2cda49ed209127955fe4ba8b00a83b2ab430f8ab09b370b545804d799af23544a0e8d9aa307086c0a383b292b32a9c556918314a1247e4ac891ea933400c3e88ef4a71f0b3416c4dcb80f6364269dcd3b27b2140a6b4c55108f91cee39d964514493556a4c8dca91ab55fc46a8d5504f235a26e0d671271d348e6e58dc1091e348aaf5c259260d56fe7ff87d11de14eae7218558a5bb48f471c8300a52b5a7c29151ad8812102c856507f97ae0bdc34a920691ff23fc9d596009bd30c245674d5babd637da698c25504e925f63ab95be87731db4395426b84d625f216bce5305ad0d561dc835520fd276e4f789da8bab1da42ea871282cf059c3a14105acea5a74082429d85220a746984c8f85f24a5214fcb611fcd0a56647829f1bd20a546ad429f853e0a4c79d4b858b362e12715cb7525ba05ca18dc28306350a164a391ac80130a140044411882238aa5b2d3c716c90ece05b83b2aa230e2cb1754298dc650a2a27c719289d00662c3801892ff1b8c4bf54958712007a8dac23b236925be012936b12dd47b603291ec822b00a408a522b846e48aa0d9c37d03654c269f89308a73704849cd508f846e423a37ac5a90de949ee10f927a94f3184453c431b8c920c6a920d6392a21487e39b9494a35b1b1490f4c79847646b233dc2372481027e2d4867a806300c404f465789a6195a478c0b318f11aee35d857b24091b3619386cd06e625e44785007a00e38fa0b6c16d02ce00b2b4fc1f3036a06ec281569d8216041c694543b84b24a62364c5830d9250eab4dd32504ca1d8c4ca5059861a279a3a1c247086e1d0a365c7570d953c06780929b20b15a660638a58ad2f28ec0638a60ad2b1dc432856938a82108a630ce4b1c063182b48cd351d0a116c73e568f92f20c945f34e11ad1e00e401e8e10ad1f398401d8e06ab27564c5a1568da22e442c2858eb8ad1743f479c8fc1222e2f3475c41059b2a04147125689a0463a0c285902ead0b5a1481546bb8d7606ecb2c566f84b659bab43c25b13055a166ca8ef116c2402a929c98304e944b6154801ea1db07a40f191c0a1af067c25e4f27802a494a53bd0ed0a85298e86b912d1e4e165c7914a03899a13042678a0294bb29745318a7d280e29da625c5310a5e312a118c0a1046112ee07984baa00340043e88ef29ff714247fd56838726066a95bc6b902f64adaa85c2c72cf553561c9801e96cb00945ce8b64a09f025ca6a930703354046808950b1b35403e2d2823f0fbe222c8078897209d5a0623b93ccacff42ec881845321b956669598270aa0f411c9aa42f785ee27da23bd23b08ed53eea8380f501f211228e1d4fb205511de23b95410aee470a986c3f50efe518a7a4c53b26193a0614182791ab512de9f684b69ac756649f647239d023d243918d62acfb54dc157567b92160bfab37c2fb130534b6b378e82902334b49308810acf30a741488d5cacef11dc81042d7a2a60b5ab3ad01b2ce739440818de6ace30a741488d549e073c0c6c5566f9a8a040c704566d8666557ab35c22b29a159a6983929109b953fe54b94ff13d1599e91d87b31c0559964fc84c313f9598e01b803f1a6159867749001052e362ab1dc247086e08e417c825b058e58eab2fc0cd2cbb034c0165413848e10dca0951bfa37e4082b2dd0b1258a371a70cc1031c31596690286bb0b0644eaa7fc30f163911de91d954108ee53fc17f565784b20abab2ac247086d4df69be8eef203a0a5c6c8565392164532b28cef120560a5c6ca564f96422c1c1e28a6898c3408413694cb00ce12f2079c0f318c158ae03384baac1f261c26e55db828e562a408c811069956fe3ac85d4950f189c3128a8693a3133426789d091e723cc1cb55af8b72065a86bd12d0b4a166c86b555d940213445aa5531946a29a458f946715d953ce3419204956f36ec848846121491fc66f78da11b7635fc3f88dde956b2adc55a54859e8a54c47904a81a8c62a029ffd129219e141c88f52c1849e518c040807b13d129165228aa900f627ea8dcc0112ab91e9e1f887a69e37031c08746cb8eba1d8c3b286ca8c27184c7294f0d9e1a4ffc85b845b21ad3c1e20d96129df7263c8c04ecd931a197a718c41b2b7d104e9609485082537962578dce8e6b1cd492e4d6fa6324a226abcfff1b2a11548054c9b9ea2095c7fb4a2592d61cea496cc410436373c079802c8d7b1dd4917457d816a))) (q (ReplayFast.packedGroup 6 0x4d9c0728a6325aa4a6c8574a63a75a5aa46df495da6d603f464e93ad06164d2469e815514c50d7616a86e32d56340c92f836506ba25e2408c0cb019e08947c683db07ce0f4419883c31022257248fd39b123e25a24aec22512ba297681084e92a0d2576112924b0afe55c49b385790aee0d441bb8a5d12ba492c2bf81c300a22dccb288eaa96e74dac9d6934916e60204b3c8df696e74dac9a4830b034e02f4904905102ee0554980495d82420d449b591a1273656644ae81311e3a25649b58a63a412414252ed36b09d22bea408c2d50196033c1128f8d07b60f9c1e186e31a0655c413293670386497c672923b05c64daca2f936b24123b0c89491031e822f347e445979ee231d47d9422587260892188d505200508960c596290622165c11282d926d655dc40845978622089416c838914ba16044084311831604640909151071e0ccc1c4822527e601249b580d112ea05cc2cb92492aee30fc27480d100920b648a9850500a209dc07e93a30a760c446a790ae862313a49198c3f22a612fc13b8311187a0e64857823f0fb204bc531936b2c01298e531861f2256368c5b9912094c7403cac0431184ee03f417190af047e1f743fe83111aad165e27480d10092032c16c9153023204848a881730a0a4fcc4ba805104ee0abc87d936b01fa200c9d18a630b2e35e458e8d591b9135e620b8f0d1b7e4c0c394900e844b0cf40c541bf88aa438a0c5c1bf0dfe062c11282e09203148c436418b837e08949b582d92aee062c408d2e5019e4fcc11586fb27ee04b461e8755267a26020c5c1bf26d655dc2748e5302420464112924905b22f0c9f98389069a051c4ba832f0a52460c0c588110a850f0616d936b2bf60b2c16283c10c82589a451c76f269906ce17581b2844b0f9c11244e9845603bc26c812c844b06fc1c9822526d655dc1ffc1fd2cd63fca112c2d507ca0ffc0df943725ca4dac1c9957724920e3c1c482a5045604b44809597250e089436e84e9164254c458b44e9a6d62c146f58d7d2a9e0b94b4542258dba30fc13b80fd114613a485890af044a371a451c27726d6104411f87d90fde1f944518b058982133459348a384ee37ac6be954f05ca228c1d390da87ff06fc1c7839307120a941bb83e505aa046417f83ff26d6136425f92491af253f45828b169af3150c2b3936b09b2048408c84bf2492066c6258f2512c62c165998b3116462cbca508aee87ff4dacabb84d91ca6046417f80cb019e048425f9249187e55f413b80fd0a76148c788932d12ea01446bc83ff160935e613b80fd1af242bc27491891b8d35e613b936b01fa42bc11f87dd0ffa58041888d790c3e3e5c1728fca9af32bdc59594071675357eabc880498f3193cb214a5d84561beca7641bf94ba06fc37d8c789a9f1f44a528dc698f30cc41c482d9045650dc09482af252e53b47678c790b0230f26a4cd4908c657326a4d0f908b237fa69bcded2236116c8744c9da9fa298c2cb4a5d869a06fc37d8a5c97db121c80a4b799dde364480e92c52011297615791bf037e08dca1b92e5252e0e3c1c48277045653b409685771302507c07e94bb14c62fe47a390d914ba03f43268c9c94bb53f42cb47cd97da14ec3e6468d8a7634da0dfc38f037d03c6078802c8b2f4b548008f031c1e1f449628ff689d314143e890ae837f5a8c0908119055e08dc13b80d1019e032c26c9541037e0b8c12d8975265a051c1a682d52d56497c3b18ce50d1a25e42c980fd09d235e49a08ef1294a015c80544e981fa165c6af84e914ba3524b5387f90ff61fbc3ed8d7b047e102c2db8b791a9d357e859823f0fba1ff4188459781fa3d1c2cb8a5d0c9235266c08d5f1bc2351c5e68dfe94bb35846f18d491b05165e52e918b1e8619242cb4a5d80ae43c43248e011e5e437c7568bcd1f7906fe15796a307260e24090811906ee06fc131c2370662051c79182d8837f159c15784d92a82032c06780d10242046413b834d07860f9c1e881bf00a2007489782631daa2974755d3411db636548c58ef0960b53f478193e323163ba252ec5450ace136413b80fd03363d3c7558a5d0a764a7453193031e1a34f44b1823f0fb2215c8b3944894bb069c05e84bf01fa150c28285232496164c95c823f0fb2215c52e9449049a368252ec23f0fb2215c07e8beb193a2974a24912922ce3b0a52ed36b01fa192422d8a5d160a4c04a24916721e94ae66ae90b39e82116c7954eab8aa614bc7554f4f81fa2c847a3861f19393d1e9b58b1c9d573aac2a94f258ace048408c929d162e150c6258962837f08dc4ba827528de4cb48eb8613037d3c8e8c1806b12e935663e893e31ab23d1c7978d6100ae3d3a6e4cf250c9242cc6e494a71e453c9686a92b91e49414689490511bee3b0c7a08033078d5aae3af82d524bd5aa6245967ead4f192418a56a5891e3852b51d66b2d454fe69fc8314ad470abc1c48cef04560494a9b80e90b021e3ab50c6491bed59f629892f2abdf40b4394902ea39b1a148e68768aa7f183cacb54eda5ca59f2a24d0eb1bde447c9628f3e9d033a04a244ff381d21e3a78cc5792a7d3c4e78984871e313cc67f994ec9837306c2264f1f99ea0a3c6914d279e623c7a691cd271a450d76371835d04ca57bc34656619b825982718cfff219e192486848919b8e42c471f90cf112243422aad2d51c62) (q (ReplayFast.packedGroup 6 0x380653187610eb60fe459291470de61a6c3004a63886e091c70083411c423804379851f068216a421b82470eca01241558e0f14c605ac9d74e2180520aaa700c3411c01383e02481731e4e00a46f64e01a80210da6ffd261256a49aa5bdd2af05a5224e2cd889316f537960148de52bb937b608e8117198a3796b2a89c29bc714749714a7387ce0f941ed8a729bc32fc46e7c063138537267938bf12832018402f82271db9360ea3a85a90cfe25ca6c0c0ed025935f6a7d93269af710dc6078b8d1af345b446c4d6f844a0ad23ffc1471c421ffc1b394709acb0c9c36449718c2a3bf44b88713239a52c25ddd2ab0af9274e3378bba8e93274c92c454b82fa08742a581590e9126363b986a5131a46044cc865e9ab320e41cb4d4f8bde0ad2697c50d1f55271e15289c699df0a4ca154ce7a3fa0a9491d927099c703f44ba80512949022614b89310332022266bc5a92721327628b9204990b1804910810c8113461c0444c7580660a5c5d843a387460c825b9c10b16e52dbe1e88d628bd316e406f87db0f1a1f643f285a704f211845b785e911b1318602293a2983f01bc53b438183320e025efc2a7003d2f262cd82970aea116c5ef4b7388b2529259ac1cb22e25a02592c02901312c66151801e83d707ac6f2964096170cf46b74a25ac4a44d41b94727a33e1c9c2d6851b0d4527b617c82d893a74fcc3b985f10bee28923ffc02d04be0cba351c0d322891a6e1fb83412b820432222c34102190fa69b59221036b0264086416b8eee11149b5802502d6467c37986a30d362be20b5d2d7036a05ac2b4877707d21ffc0f992cb016e0b620dac44526d6009496b816b0ad21ddc1f48c1f01a648fc0f98741245e16a492e958f0b9206d466b45dd8bba2c64a4c49cf8b424192478c5ab244111160b58445183d1cce21184250aee4d3a27bc3071c05111696b873309b200940b585690eee467c27b83e90ffe034c0f9873f11e208440db84bd088a1aac4b549cd8a664f124e3c5ab11e91cce96b84dd02d61cca4e0c043023e4942221ce03155e18fc8fd81ca83a359f410d416b87d20b841f492d70ad256c40b7816b29d627049f980d103c20334a09929d005a07444bb810d0a86110c26e49c3855a007a4e0c341233d26fe09f93669303173c2b6489184ee007c600473d8eb61d8439e488582d6013a43ac5a90ed227b4ac24865881e3592429c63f229e1ecc8a647cb89ae456a3aace81227d152e0d7854a8caf036c313830d0cad152606e95c6894b03748c684a50f4114ae046801e825b007c09643cf87e60fdc45b424b99c6092c5e443c18b4a169c83341a786a60f1a095c6ad127504565928ac91616502459a4029805213649d3811f267e52dc014c02902560b6a014c0cb003e0aa49b580290ea208ecabe85410de62ef41a540298456007c15482a7022e4c3c01480bd02561014046808f04ee4dac9d381150ad61d543ac877d235655dc8d091d31a5e4dac83990af27e2464c26690c312a61f643f295e521ce3f14a2991af074d04ae095875b27ed04ae00f812b022e08ac11c81a705aa0aa48a896748257007c11c81a7004608ac15388c1190a473c09583cf0be21df437482e10782389a1e7d36b2aee08ac8e78ff32b39069e04789810ea202c4ace40e78922122c86d4091a6d6039c4e680910a7e274a048c7810cbe18bc318862326d64d94a789575137e198426b89c901ce273484f852b13aa069c04889ce834f1db41f88565097e11b46528705109a214c44288750d7249944aa85491382069c4db84df0ada089c8244091938e14ec4e5841b079e26dc0dd822724d6373c672847f29ea3ffc0488890879f271c20d8695079e14440ac899c879f21943e5899d043a05644e28ff523a20f3c4e1452ba6d6009477d40e7a6d6009407389d50eea3b32073c0e70e3e14ac142c7810cbd039e9b5877b247e26fc32f86331392039c31786230032198425f89c725420a144e0452ba6d618d44df83f10c4627542b1866113a61db435b852b110a1c1c4e1946516e514ae9b589d30c662724311852a96e74dac4e2452b897e21bc429852b138d29de2e3959a94c729dc0494a5d806a4d824bec6f3013d257619e966c92b34f34b158274923f3c1cb08490392064c5c96f481180ca4c423c2c541072d15561f78aec801f37bc0078d288807392c63093df0a710ffe10f80c703ad0d76897924481cb039406883e519cd098ea4c94352005039613180e505c1098e072835d07fe04640908555070e100c06593f3069a16bc16c814704c625d41d98ccd18824e3c9a1897c8aab032c06780e506ba0ffc9f982252ae24d9c06793f3019655c41cb8121069a0b6441c8361033e159c05b43ff844a4cac1cb82e1019e4fcc1a685af293a0c9cb47435d81ca0d341ae8b4d044a492c16c8579187a20e48e58785072d0d761a6822501da14a43a3932b05b20b841cb80cf02424a74a4e832506be0d846b1929127363d2c3af926929f50a1e16d93ed265d039614380e5044a0b6c1e893ed07b60f9c1e18cef29224dac11591bd07fe16042bc95d11e3a44ec4ac92092c5d0a1eb3580e5844a3e341ed83d10662033c08c8121019620442d7835d044a4dac072828714ba1552143d3ad050d13d6810950681cb048408c8351044a4dac2828523265a247c27a84d926aa257478e966106c6) (ReplayFast.packedGroup 6 0x28c3cf85b31211028e02980a30f0d038635c83ef02f604d411a803f0812207440f881b101e22d4102888717724d1407085b30c8a181c179862c944706b49b9927f238a2334ab4805304090bbe28682ee937f2ad4558424f849e05644364989ab1e4884a4b8157042a50a23cfc79f117a4d122d1cad1154a0c244fb42ef8b4604d433882ee8f231e4420a497b92f6117c753497b9446350a336c59d0cda1a624aec40b1b3d0d8e1b193a084931fd44058248929f19ac6e384971a5110a621485772775253644588d2928f395c24a84352226146487841818b4206021cdc5a1073511c60a0941885270a4c9c944359e8216841179103091e122c304840d219e395c025929d10061414289851b25a63b0c88f9129007a21fc3f3866f0fb211c43ea88570f0e13bc0288525086a357c878493ba726002c5f54141828226fc5ce48c382de2f023f3c7e709e12306043904091333604923462b8d4a18aa203c947080d0a2620782888b331664a5f44f781f213da3b2c4912bc90d763b2835c91130864a9f484d810e25ea40ac77712751f2e3c087ca85f70bec91441bd837a4b1a05cc0b91ad10ece0338c8e8297052c1d94737881a46b239ac1e7010e3b72366c23b0d991c269ef93ea8ceb1cdc39a4413a7e6104a2a6c087212d0b2e1be93b2838b08e484c418b89a213145a441578316055c119936b15864eb417080d1163629a40d780bd146a4dac58e81c50e122c542618ca5109a1f0c472889d162d071658d82e101a229a40d78a35043a032c05e856126d62c74313894d16421dbca458705160e0fd42a68b1509d20b2c82083d5038915362618c9085971df411584d90ad5071657683f1146a2c7c35c890911120bac40a9308831708cc1158157146a4dac9d682e1017a0344534821d11f62c84a458b0707ea1534aaf81c50e360b2ca28833512ba062a0abc3e502ae0f9c590415794d208cc9b58b1d0c3e1dbc51a821d07862b0c31383f1129e0f4458393b50e0e06b436f927f119a230c44c8157017a030c40c8c9311822c542b28c470cea221a315c39307ce1d22203c6c5131108cea66961118a61e04273840714d208cc59083e7245d08cea66961118a64f2c3c08663097e1f2c58a8ac30466324458d4407a99a584462993cb0f02198c25f87cb162a139c2f785f5158600940b583e5164208cc58d9409160e06e420943d58712101a119d611299a1e04012823307ca0f444f48ac314d22c1c97c948d05ca1f143e0880f18a64f2c27387cb0cc64c242fa85ef162a12fc389862b26b508cea66961118aa27a411983d50d8f088451a423393d25334b088c55163e00941c48aed146a08841198a69018e522c3638b068467558c0a9816f04662c5a1eac02505c202f43638b07291629a4ab1816f07aa504c6e482aa8d8f4f2c3c09195038a1c6c968944f09ce17d436394e698ab17e41c982b51bc20b82629d611299a228601285f907265482251c3e711f511b633094b90bde16421ffc0dd035e11b41ff87c1109621cc251874f1141308e02481ed2c2d30463b8876f16ad1a3634686b4981f087410f89a49817352469b49499292302c91b956a981756dc7944b91972241b422c8dae9723115c2318da8971b00a44e1470989b21c225c2c53329f50b2e11c82cb29c12d86a8182b495ab00d401e8d42955f27f456a8309155909fe01a824111b21f64265827e94c715043004a5d84ee007a50cc6ff069523e6020859b0522090c95d94be90230a5c02b803514ba0904a528b61179208843ec87711816551a3bfc2190ece12f239ec52d1ca9139e3c084e68d4708541b88e388d372c344f38657157d0c1e0e58aaf29ba0c1a181d23d0606353c13a466ba1a237e422a90f28bd33eec6bf84551f650d4eb0e84bc851308d46544217abde3fc20d3d24b25a9044653788f91375021e6118803051210dc123821704321d6c10683f3009204449f9869b010e069c1c994d50a7e1bfc2a0835302ca15ac54d85e9193a1aec2c480b31ca600b425380708bd332d421b877f23b617a49ff4353900632d40888087034e535437f835307260a241f9873d26190d4e21b8b91194e17a462a41a787ea0fe41ea83f3010e0fdc1cb8437048e069c1579577187a044416c41a787aa1d9c10c875b041a15ac08f881109ba0d4c25e4087822202f4401808705120d1a088c1ed017a200c0438cb5051210dc12383f707e6012434d89530fb204bc08881a70a820cf464a88b7055a1a8c15541a7809207b440193a3086e091c10983f707e62dd419e92891c1e0aac2748fe32c09044621b85050cd605cc19e81110262069c82a8cf11a01069e02084370a0e069c63d477f98da141c63146a380522f0234dc277003e1dfa1eac7670eb6197c9b59249196a0d4c66e848b1a110d4e41893ef03da0b62144ce2106a60d0c14443538682380464b8c0f086e2e3462985e92b210a2619d8a631c0235e41a0835305121d841fa875b0eca0fe41f983cf07aa1a9c35494630d46007c34d84e118c90d4e144843707ee0fcc6088ca7190e31bc2dc921d138a0d4c5c28a1900fa02645c84d7994c635ec1e786a9068238043b283d506860a2407e843707ea0fcc06894631bda148460890951af22e426bdc3431c02298c1a0828901fa0fd41f98c97190e0344a3185210d5a32d46f68d7b08c22e32710ca63003d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43b20f5c00d03d515f6006857c939b00344e649c1801a2702700c00d26a521d60068874888700342214225801a08924bec00d12f9306e0068c1a998b00346624403801a100a072c00d01c937b6006967c9ba700348e64d3b801a34ea6e5c00d2305370e0068e2a8bab00342ea4c4b801a312a6dcc00d2c2d36de00694f29b5f0034aed4709801a1c226d5c00d2c0519d600686749b530034af8492d801a24b21a4c00d0691367e006916498ef003463b427b801a09ea6bfc00d27d535ee00692b28dcb00343724d79801a54520a3c00d028d35a60068db69a9f00349794d49801a5902670c00d19c1183e006860e9a8f0034af64d43801a390253cc00d14f134de00695dc9a330034ac24d09801a4772680c00d23c533c6006921e99bb003497d4ccd801a424a65ac00d26cd32a60068e9a994f00349bc4c9d801a4e8264bc00d225d32560069048991f00349154c8b801a47b204fc00d013d31060068c408de300343784c87801a502a63dc00d222131c6006958a98df0034aaa4a37801a28da636c00d2a653196006950e98c70034a384683801a1a0a62ac00d2a55314e0069512988f0034a9b4bf5801a4bfa5f5c00d18e1038e00680e28d0b00343424bd3801a4cb24bbc00d12ed2e8e0069226972300348e046eb801a1baa4b6c00d12d92dfe00691508ed300343b4421b801a086a5b1c00d25ed278e5c8906883a300340e8470f801a1dd43878c7086f34dac3bd915b06f2119ea1f84cf098a2c521bcc6610bf2007c4f1936b004a19842f9877b0cc625cca8f85f916c6119c541807f145217e454186ff1b560de46b28ab888cf2d8c4f1936b004a19842f9877b0cc625cc317915b2a3e17e42eb919916fe2a6450e807d08ce1bcc37f842d085e2a7429e8a9b1746370c8a293a51773004c3c74ba38bf210646e981b50d161a4a5b1c9e30cc2547c2fc815716c62a5a5c4c07b14692dfe184807f1b21278e9b586610bf2547c01285f30ef6198c4b989e9138a007c4d280810dfe36ac1bc8d6513c52d8e6e58a34969300340f095cf03ce310259fd1ff16230034a21868290235a4472e8e7d1d0a34d40d98810956b08548554ab3801a15f4169486f84424a7a3ded351102621bc3de928b08b649ba2e8cf0d2c72105a135c5d104d52abe89e8aa4927b24f49048a96948300348aa4a3d9182007a238c00d08e1286600980231051221e009888693e3166cad749d987a20efa3a3d36b0c7e33e4a138029055918e61c986388c7b1a7c3558590877f03b437183be8c73003407682ff04b6497c31c863d0dc6334416d8747019e25d44c88db89287378453541f7844e4844966965d03ed2426a098a6a910f008ca854829ad0e2f9a40dd4df072d153600693f31182045c08e854c815705f405543d387a20b8498c938f0b221a8419583d325120d32406c00d19ca129c140861323b214cc2b389428503129c140479f9cca351a3c8d3ed21ad1dfe13b801f1e391d9e13b8aaf061e2762004c7ef0fca00223b0c53f29f51d6e08684e08dc31154a53469b8b56492c170454d8ea2051c1a644e3a562166221bc86924bd0efe162914d05fe096c3af95d328fa0efa1fcc66f0a162d8a1fbcb330c3e2cba1fac00d0096585a1f9c25b2cf50fae98c83cfa9060b8210ccab32485084e6cc9031206a409c1cf8e86841b2cc4a728a38836716842cd9030810f1f7c44589d2801b0f3c0068437048e0fd41fc8087055e492416d93ed079e10dc123808705560e4c1bb800d055e49242d585d7041a009410982db296a29ac15b82190bde44ec1f9820d001a10dc12383cf010e0abc9248a6b04960aac1c994b505b60adc170833d1a3a0cfc5a68c650366138c1e1843707ea0fac1fb83f907e62bdc5888a73167e2b440bd81ad0ac249f4175940289c70fcc521424b981e505c50b41b3886e091c1e782ab06ee0abc2eb8c6507ea0fac1fb83f907e606cc125876d145228bc5198a3d05da1ae4383856109c5092e1f98a408367092c21b8247079e0abc2eb820d07e60fe463281570a0a06cc5bf807d13e906ce3b681b307ee0fcc4f1807d174506ce21b83f507f20fcc67f89e713e206cc4eb4219841a0fcc1fc8c6502ae0fd41fb84f91756481c17b86b90eda1b8408892d90d35021e10693d3001a1d9c10c91c90eb6021c925854d178215e426e83e52ac6468425e475b801a08348e493d30ece1d6c5c4877f274e146e32f84dc841b003410693811a120034125820d27a215e49e984d908f6047c66e848f17a508361e7800d086e091c10c820d055e16ac40643cf879e31941f983f909c21534006876107ea1d9c3ad83f70cbe0b6c2d59149228e004c00a90a7199a092c006851b14310f3e00f83f907e631940ab824b001a086410683f7025a4f5c924854109b21e141e787cd1eed092e632800d07f20fcc3c8824b09c2007c94e93d68497092c0068437048e4b8c1574791a13e092e8f4800d849602f4006424b996a0fd41fc944b04950036043800c836b4dac0da47538cfe322a364c19912751a4e2e48ed08c8b08dc4b986350d9209f2316c52d172d181e1f78d1881c3167433880330f2234bc72387250e42209c07088288b7f129c72942f3a6d61804072428380ae16fc1418752846b13a406a40e197ea1a4c10e812f19aa06b45f18671026a08d4286803f081203841d4860b0faa) (ReplayFast.packedGroup 6 0x216090851509d613b42b893af0b32246c39388370ace05ac5d280370872015c41d879d0fc602144a980fd004a2e746c18709215d1666090851509d613b42b893af085a15942b082770b324974300870f12562d1a2ccc4ed175230a41478c688ae3048437b86f3193210545d4883b0fc615bc14c8c688adf254c61444ed8ade2cc43c4888d0b6e13ac09085150cfe246c21688370086047c52e802509d915be5d28b3110761f8c33b44ed8b3247cc32186d309ba4ebc0b589871b620352275c4eb024216a468244eb966220ec3f184eb05e230b2275cb3110761f8c24584eb05e23072275c1210af2145433f891b106e46847298551095615a40e84005906e0014025951d024110fe6bb8c31106e159465d85d9172a54a46f04005800a32da0e0c5a1197d00160028509038213cc42f88590fc620cc505400b801604820e0cbfb02420cec63f400b8676245a002c005104e20bc3c488570fc6552c5054005824215942b085630382552c27984ed09d60014005856f0ae2107c21f845510761f8c5068b7d06762e2a506cbfb0242007c19d827712a630320e0c85f10b21f8c41981c114172cc46bb88370242282c5068c7300522f8428f8dc8941b20dc5ff891d1876047c5da4a0b9aee10e45c18a0b1752114c20a4a0b824216a43799221175a2e0413b80411901070642c88331aee10e442f87e3024207045058ba9170616a43799221175a09dc2cf8cb31701282e0e088591066217c3f18a0b1852007c2d382771965282e09084391aee2e946398c3894131424aa5497788a6345242dc5650ac2158c26b8b5890ab183c23f48378e6a2f5424b8d0a8f5b483c16d41f18376089c0f847358e4e32da20ad3bd082a2ea2279c679027a13ca393c92f024107062298b7317b904862b285611a22070409087270e6a2ecc3d691e925c62edc5ec8b770aea1f643c488570bb22f1c2128423002215dc22684f10a5a2f3a3d6c1c10e4e048462981c10e4e1cd45d98d110ac220da393c1210e4e0484924929d0a261eb467b8d112aae217c3f186771a091eb639a8bfb02424a7442a8c251236047c090929d0a26344467b803d0f5a07245e04855824234442b0885b17311cd64018120882b15942b18854824332dc20a8121123634442838d0b19ee30948e387d90f1210e42458a0c882b32dc0908c251a22342c8e387d92536215c22a8ccf2aae246c6858cf70916310466f4121996e04846888a09082a141c5ad8ba519ee4c44630806100be1cd220aca09024200946858ba5082a2fec2458cdf016620c40f081e702ca25da20acd0b1236344401f848b19be02cc9ea8ccf179234145ef8c391aee20ec3f1887f184904865058cb700e6246c0e08d111a1604842838b5b17aa33dc024811914f9048601b891b1a22282424581210232337c4068ccf08aa10e48bf841494fb4fec9d14a7b8dfe0f32506ccdf1882333a505c91b1412047c5d24a0983822f5242dc7e7170120de3f38bb68e4f141494e41c19236342c24b8d0b196e07042898e7c83833a6c66f8cb71d02342c6888519106e1c9c42d853b0381216e2b191e925c61fcc67d8e65173d070640a8d0b017a57e428c80bd0ac6070426b84d910b62824506861f141528262b180c714fe187c53e485ba266089c9ab47278aca15842b1885b16b2135c26c8b5d1412187c0638b5f0e4e29ea42dccf70a761fca41bc83710b6555c67b4e9b891e342a6bbc5650ac635da740ce811a16125c65b4e7d8aca309473e91789d0314146888d0b0aca200c6128bfb10fe39f624787d919be1e2428c91e925c6333c68285d9174939969ca8cca8f5b1eb4aab4e479976116c5ca4c538a262f3a620c52d05012f26229841516e745fc9de4b5b8a1a2fea598c453277910e62b2856300ae115421c4b2d851e090247cc64911f11dce30a8a408d7f1dcc91d82c9260e423c35f4aefa6d64782570c05716e52b7e999898b12e92b765928c84958f10d488c4a378af2162453c8af8896328dc6d584b109ba18d45634adb8ab212ac9d54ad98ebe3394935454f895633942a784dd190e1da4142916904b2539a563cadb27b213f2560cac1088e314c0dc91d68f23380c3c84ac19882112226dcf8309b60b8c1bf4abbac2617e45eb4a89a796198a4ecd4df158d06961f386bd034922e61ed834e8e8f1e0433146398bae1dfa312cdf92d4236522a3c6ab0d3e236a17fc0ed25221d1c17f44c78bbe449a1e6d36b00520894300437fa6d60dfc56f8229158e2cbc26384d90799131ea63822b239e360437d862b13b218e401482d510da3cc21e6c37f15be08a45638b17164614fc596842f29f64daca7583f721e50dfe51c84c726564cec544837f26d62b742f08771003e2d6c570840523a213a41c383cd15b22aec56085650c4a3b2a263c6d314724dac5638b2f0ee22c5c2ef8b3117922bbc9a292671172091c44d93072522151c5918623098e0fdcb4a4bc981da09641c48fb925220bfc0149426966328e458b8a9b01024dac300801f1bed2b7e598932b15bd191e7ee8fe91fc2361c7f38ee50c8e2f22720cd871fce116c7ee4e2b98f614e21b1c2af237e0ad2010c19303320082006c00d06c50bce00682f2828300340a04c23801a308a4b8c00d12e1389e006941a977700345dd4303801a0c0a3ffc00d0ffd37260068dc89adf00346b74e21801a)) (q (ReplayFast.packedGroup 6 0x9dc20287cb27e209644848157274626042a185052b7d1a068a382db0f964cfa15ec2bd0bf2451c2fa95272c910af615e93190cef4daca099288857b451c2fc85f52a4e0af4316c0b320e50af69b58d20813f0af4316809f0bde09dc28f85150a0a4e1c9b585a905c20b6498c948303924ba432e865b1a02483c7ef90af007a08f43f087b102c204dc89090cb09164402316d36b0c5a213c1f294828c5b0af49c386298de60e6e16d85ef0b52407c21d932f2796197462a920e857b1bcc2d49387225a0fa204fd12d270e1bcc2d483e90de61e043148da90bf24f0c33e86690b524ebc340809f04ee1d649e586330c6a19dc31682a9067e0d042a18525125e10e4351870f165232a400d8727057a254c3a987d920321cf473f42bda0063f447fe85a107360af47ce839928451d4e4a9845f0fb2364c69a873d90ae331a393d4e31ddd1c3e21c87270e1e1cd677a84911dd11c9e80c8e7f1ff650f2387c7350e1e1c9c6c54735a04e12447fe4727881e1c3c8018fd11ea2168409e839b057a23dc7ce8399013a508a387c7d10a12124474346a39dce3fac74c8d891fde3fb4284845f0fa118b633b82ab274e18b233bc5f90b5218d432c86770c5a52040088b928cef1ee42a1462d8c661bcc9e5897d0dba51ac2494629a6d600944c787750d7a1bcc2d483e71a31181e6f48aa28b330d841b482aa8887110c26e425584aa09c22b8c4ad088d15be9b5802512e51596171886712f1008615682b500c634c2001c0030041158e001860681c3000c07045618006288a280c0030f4d0b4600182d089e7000c44144ed80061e5a275c0030f9d0816001820488eb000c3ca443f8006220221cc43929823ba221cc041007a39ea210d02d1ffe124480d4415a36a581a1c0c2ad176a0ad2158c2f9191d0a56257821a83d714545cb400d801a325c64341218d46453434940df81be135c78840df8562022406f81eb1ffe19743048f21265e04842d0936b178a371c14782410fba22543ec88570c86273c38f85c71dfa196c292852d21960a541c090d32a8a42440a482d5278e4a247d98ce71d46536c7b843818b52315435883350a0a4e2481f42958cb6197429987690a5a0ac404480df03d63ffc3048f21265e04842d0936b178a371c14782410fba22543ef881711161f6442b85c7004a41cc0868381029a1854b408351052a45c21c0d0cb0b423bf49b5864321a65514848814925123a8c29183f88563022406f81eb265e171c77e856918c50a5619d83811d4500c66ae8ee11e7e3bc476c8e631c2a04dc01841eba74e16ac9259147125e45248f48d1d002214149c58525091e382439e8e151cb604dc0f2c66f030213ba06fc08901be4cbc2d59147125e4e048a491e92446330c68e80110a0a09dc9c585251e66168412087d910ae056e883910122de3ac20a6c5a918aa16420a4c1e503d5048601a803d1b8e2fbc7ef40df8112492485d40898cba29dc253801b1e2214cc42a400b8a660a02001c91b0016000c09085a90b8e1bcc2fd936b004a20dc0a6865d0cb631542c88089234a1c4c53b8c570022554a044c00b000604842d485c70de617ec92e865b0cba4dac012885b0a6614ec43a40038006333a005c003199e0ac448e80df0e4e248c23089130b36052448a807308420a5441b8121001624443a98439124e04c40cc808902b603f4276400b882a249c005895327ba13ca158cd05184a1cd40a480df00e6159423082970562337c2458d0a8563129c77f82b1154d10e628a862c8293052439a414d824219fc28a852d0c5a310427d801d029a496cab7844c8293341409083410dee037c0a48cf7082a2fea0a4c5010241037e21c843f02922e9409080df09d611d448886f70a031454296854289d7037c41b8043000604844868c191996047c37b8a5d0082145404c95290126150c619805100be15a42b38c5d1896066c17189f081bf000c66788370242019423a891328220d041518927124a246450493dd01bd0526001883702922e3c48a8bc5191905265d28837008610fc21c8003024213ac486891300ca140449389310fb2215c50489110a2a14b431686290292053463780928a0320dc00f81210a3e4c445de8e0f01922302275c837023e378223acbc5106d10fe001883719a624745e28ba88873000c41b812108724e1c4918bc5195510e641b812126da2e5220ac50923ca22fa0e0c01b004a4a24042c06d003a01240f081e7125900160a287432511000e090891b010a001428a80030e6a11545d288370242010c08f884f08720352001c08500061c9c20a4003923620dc04284eb023e07043938475195a10fc41d88350fc6211400144ed83922e7223ac0850382114c21a41c1800a021448d81c108ea13ae275845308aa2ea2275c7271c8d11d641b81210a2a1bcc4be847526d633c4abb88fb234111d6090851512fa19fc41b843907ce2e7447d8500882b25dc65f41c1906e246c05980050242145408f8b6508721c9c2b285630382297462c84151862567c3f58c4305aa587c19a8de0882b20dc08f93e6838320dc48d8121000a145408f8b65087202142298d04810b0214002c00519ed000e2b285610c1211d40018c15038245d2042c727196e048428a891b106e0214021811f109e035420a843982d625f220ac4ed1a0902162768599010a105441d87e30add) (q (ReplayFast.packedGroup 6 0x37c31441a9801e434206fc00f01be4342084c78100e9037e2fc868d2796042406f81630a2a09dc2f780df0d02142c01e85f90d1a4f2c0848163066a14142d08cb30fc21ec43ec812f001e17d49b580250c8606a419f86a102c2164430289cf219640fc848867916e106a619a903c82c71a4419f86bc82bb0094b0c851502d62e7403a40df801e3c84007868d0bf24f2c28581530bea17bc06f89630f0214149b5802500ea2e740a795a281bf142c13b800f187e32cc3ee88950fb21f9408482a50d1a0b043218dc702ba18742a98f712122037c14182d51f65037e00785f92162037c071415d8a1609dc0078c3f19661f7c445803d02120a942fa85ef26d6009432189cf0ae61814304860b0d32164485f8fb70166567c16a8d630656587a084c00f20c2003c790815d001e058c61f82c1021a1a342fc93cb0a16054c2fa85ef04ee4dac0128dc70212258c42e90b115c2430c1a5865d029e01d2084c50b0c8609dc160800f02c630fc6598dc703321f843d8868d017a17d42f78109174e04dc865415d801e058c61f82c10d1a02f428581530bea17bc13b86430a0a148c3408dc7021332cc3ee88950fbe205c44587e10f6200f40cc8ba723be24ec4a0815d026606a4084810108ea1f04351861d0aa6076a351c9cf0ae6181434c941520a9058e0b183e70d79058e34685f92796003c348850502c616847904163801e41840078f210bf217d4b0c850b001e0b0413b8dc7219606640b146918bf21e046d4468d801e3ffa285c50b0d03003c7904677867a1f2c2a7450b801e0b043e5850b013a04341a090d10cee04322cbcfff0b2e38fa33bc33d187e09dc321854f17d2371c01a82410fba22542a986092175154eaa290d28a9f454c16c450b801e3a8a23ec0351a3510c686490b708b237321b5c0d3009d0c0e3e58e4881b3009466440bf9bce121c6ef40758e1235fc63d913b0a5e154a018ce191ded003e8f485052492451c1608d1d125e330c8a482770bae003c01895e11a5a10c428585a52286103c09b866f11562ec45ed93850fb208840cc807503221db442b8c2109de06ac05f80d9281e2f4445a84ec806347a41b587cb198624bc8a480110a0a153c92482c1001e1974009914700623b14704848f2bf23ac2018c7cb0582347413b80312256396c8918f4521ea123c20781370b4232cc02b91070fb2454cab48fcc806311f416085f50bf217bc33b8e151e863cfc247840f1e6633847219153042200c4a9391eb060519de13b8643228617063ee87fd062d11f68178e8320463bc4a9a87e70a8a11f22a7d147083217e413b938b01be14947a1912122563b148a181370cde4f92285d02302063952218ce1502063bc21b5d149002649242fa85f90bde1f2c3c091991512338424442c1a6d617d442782c1233217e42f787810f962a249d386dd0f023382189c539095e2ad2161c05f1a910b069b58f270cb6197404f82a7055217e41608b5117e20184161929918da149c167c8c31b910b0e9b58bf100c2010c2a185691b72230c5fb42c1a74e4dba15ed5fb18e10a4e7db8fb10a1639ca0e3ca890cc651ac36e41158bea17e415395270172038e3c08a88817317e49e5810d2a8202742fa85ef26d6009432e82332be6045434180e30172164208ac2770bf217d4086809d27961974aa085ef046657cc2b4840526d6009408a825904be26042a1850519ba148c2c880b91fbe469414983d5038d0a4e12c80d3019a0a4a071c6630ad21a0c0714293804a097c4b481b7190d071e9b887df102e1f843d887d90fde00f4302868f06a202f49b58643173a092c33585a1139e55b40e3861505260b640ae8bdb0672066409a8da0838f1da4167836b038e321a149c6050e06185416c85e907861cb40d681ab058504562fc85f5054e549c04e93cb0cba550408a85ef046657cc202936b004a0694149897d0a760534119827726d6009432180b91fbe4dc43ee87fd146e0b641f293c704ea0b8c189429392c6148c10640e38bf217d4a9393cb013a038c0d296190696053c29340e38bf217d4a9385ef26d6009412c80e30ed21c4c34691711a75038e04e85f90bea549c9b580251e5a14bc1b483b301c60d2a05cc5890ad2550413b936b016621f48a98ce123620a4c29780b90da2325c12c836b190d0a4e2a280b326d6156c62b8211278e0354181802f06a21b3c1b485430a0a0a4c6d187f7219a37cc22a90ee852715142d082410fb204bc42b82931d520af46d0824d1bdd0af622a8cef21d50a4e6e282931d1609347504293833240f41494233a7964dac202856904660af4839825904b6316c8a98ce108fe46c418185890422085456d852f0a9d0af6202823304b24fc208ac65d0bf24f2c2f7936b004a4cbc08a880902990456997865d0bf24f2c04e85f52a4e17bc1a586850f59027615e8681228e17e42fa9527054e17bc2eb87cb2c4202740668676813b01243e595410f0210140a9824704ee4dac01286432746092c9e38b9d10624a243519419234a1cdc04e80b12632489412c89810a0a147c7968337187e26143b486630e0612fc6ab90af045e08fc3ec87df0fba1f8c3f7888b112a56042f4866b0c160b0c31082c107da1c94174811514ce4dfca1241158dae1a4427981150fa610c42e046a3a6d609d431a8b9d24a51a068a385f90bea549c15e86810092) (ReplayFast.packedGroup 6 0x574067811901a208ac3ac936b1a9605043008da5036a150429f84db1c4e353c4b1414183524dac014885102ba032c067811909b2034411585c3055606dc12d8163132205041a541b782ba033c9b584d901a206a40658029055633e416c8851023208ac2e19443291219ec56f8541075a389c1a541b582ba033c08c80d1035213649b58601288e1504171822b1c4e53f41bf415d845613642e1802926d605720d4d36b1271058e9b5897502bb5344a47864082a350c42d5969280d301a49b588a081bf4f1c03082c280d3037c9b580252a420544034865b1b6249242f980190ef64dac0128a410dd21c4c0419667097a084410589c118ee04320a8d36b004a037ca90865b249217cc00c81f90a8201a43bd8a410de614fc43e8713036a2c946d5815108e2258c0b1815d1535058e6ab8a451aa50576839828d215d05461f29413069d037e2a080df1006037c238936b004a0d0419986ff0ef6569429f84d702a2261414241519b6e51ac35d411595b236da071c3d106560d3206fd36b07221bfc3bd865f0c660f6400c8c2f0efe024494e86f728d6007c03480df123e055c50e807d1b8d037ea7e85dc810b0994a88406d8b6e3752034d36b0ef601a440182cf00da02140f381e1192a1d7c06f810d0396550429a829481bf1dec37f865e810b01a43bd936b00da038c1678803009200949e380d508e24e8c05880af0a7a53ac2ac81cb04f604341e8833306a901b601286c101be02149e340698a824dac94e8069003a2e745e28e3b26ea1dec00e80df0ed24dac0128015036e00640b5865f1dfa17cc37f938d0e2604340a88dd32ced01a6034929d0ef64dac0128e3b01be1da45e2806d001617b42f991fd0dfe4e2c77e810d080625c4b3b406d8ef601a471d865e80d34a749b5806d00d2019403793c71a9204343bd86f70e8214fc2b484d72ac62b02084d36b004a25ccaeb40fb989247f432f40e38c1e16fa06fc75d0d86306a04ecf8d05b1022602f84bc81071da43898d78801f369c16c400b8bf2003c044839b01c6002c044809d001e037c0b1808304ee14143e8800f058217bc181866a81c709dc041800b0112027419a800f058217e42f7936b004a122c06f81630a0a14543e887470cba053462a833f07120c0c29d94e714f2183c17787f081bf17e43ac865b0c66071a005cf430106002c05cc4911e71002e160800f013a0a9404485ef04ee4dac01286430cba196c0a690af1aba183c30b800b1dc2038c795409d81be3d0c06f85f9013a02e49e582c1001e043404480830bea17bc9b5859f1aba398c7848199092242bc79c865d1dfe05747958f3f08aa484a06fc0b90582003c08687cb022902e6160809d0112020c2fa85f90bde09dc9b580250c863bc42d389530fba22546ca902d1d063f9467790232c32360c38f8775029a1814310409d8112003c160809d08890226044800f0bea17bc3c087cb215e02e479580df088d02e600787cb1de242bc7a18083092e38548a98ee10f020b046ae82770c86115405c80e39de23b641418251179502e62fc8a89001e0b042fa85ef2a4e08ca044c08304ee06a44a98089092e1f44084848b0fb2215c3f2800f058217d42fc85ef0172148c2a187810f9614940ad915301be3aa4ac08d57038217a481981151f1e37bc14190ea81bf14cc8fe801b19c102e600785f90172038c21040b9810609dc0d489530112125c3e881090c861f640978041045e003c61f8409058217d42f7936b004a175c32e865b0d06164430289cf01f61f2c06f83031d5256040e087250e420f4c6ab80b90ce2252c5f191df06ee1f5446885bb0ac50f4e6d08455208503ee9b580250bde17d432d865d0d061644041800f058217e42a180750f9615a4296852f004600745e98d5703821da407d81150c2a45a20d4c109001e17d42fc85ef26d6009428294fd12c64f2c2a187810f9614bc54480750d061da42b48023003a2f4c2c8887d0c2a03ec997811522d10426160800f013a043404180890916042433b910682130b04007809d021a09dc0418089091617d42f78491092e06a43e885070f021f2c19e83d31ca221dc32d810887a7003c2fa85f90bde071c32d854f021244020d4c2c1001e0274086808303520cf43e5854f1bbe0bbe22a90dc8383391422a894e835317d42f781c11ca2393432e81a88113003c61f8083058217d42fc85ef04ee02248168ec51bf244ac9e5809d02123e5c89080550a0e32bc3e891150cd619740e0932f035329dc14084a7003606a20e0c5ef26d607043e591fc82134dac0128517028a0422044c2770106003c160931b0112254c3ef888b0fc21ec43ec812f008210246fc8d072256414c17788791296225c5f18cd5026a477c10e876d02f61582044c2770106254c3ef888b0fb2215c0078c3f0bea17bc044878107a644ac1fc912087a74dac012814f282a18bc03a41a98a66338206fc5f50bde003c29194150c5e1a2c0a782c10bf24dac01287810a763d2438987690b32539a044c08304ee14143e8800f02a6148c16080890a5a19aa044c00f02a6148c16085f50bde4dac01286b50e265054317878107a61da42cc93a88107003c06f901f001e154c61f80df08764cbc04481a90a160b0413b86431e42371c71f9007216232cc02b87d90fba020c3f787fd03320c54b2482e3054a58d42cb4553801e)))) (q (q (ReplayFast.packedGroup 6 0x8bc01e8137015215d200dc053249615dc77e8579253a14ec3e6844d01ee006c26c8569278e28140a482d929f630f200dc7cd00a6492c2bb929d0a76113407b801b0b323bf42bc804b100608d46a482272ac615ac8d0829080a7049c029892f1cb23d0c89591210fe619bc282851d0aa63b14893813700aa1494277885f0fc615d48a18a5d1bf1015609b840f1e8600ec11781cb0b323e5c78e8df900aa450c3ec88572ad21e1c2788fcb014215143d99104824f14b4289873280a724bc093805327024b8c6f18065085216648e485770af215fc282844b0a4a14d429e81af039a081c28c81e5091e158c0ad8eb1007a0602103c0531bc64b8c8e48065270215fc4978127085216642bc8577089614d429e81cd035e14942828e111e72445c728848f0cde060429941cd803e01940238bc518de300c8a791d30336406a0d7c05325c610a40938597178a1582029c12700a64a743f984230aee1094008844d0a5a165a029c92f00a63d1409380530ac618242a98f410a263cfc33785051de219240d78f170e5219b20d7c0531de2049c79c87cd095e35742a98f410b2a492c2bb8efd125e052414b820707ea0b5407e8d6f1dc238f418d8ed880a724bc09385050a2614742a98595249615dc77e81af00a61f3425782970292073214bcefd0149073610384d907e902962b4821a80a724bc28e80a500a60d32052c92f0a3a0d3a029c92f024e1414289851d0aa6165492581af0f9a12b428c8593009616742078377063208bc282842d0b3e3b1c6fd91071a1a44a48548137007a182414b939317b645d40ca8191039207343ec87e50b6619cc02984ed101e0d645a78f9900de46cc8dd8225173a260a029c053014a30822d9c857081e1f5427785b90a4a072c7cc459f881e08bc337859f1d3236ec84d95a9214a328c09b85750c1231d43ec87df0faa1c943908857111616cc2da84ef09e621ac9c9936313a5167e46988af0fc6471c43f8d448b3b447c76091231bde44048518297007a182439489cf0c92408a0d7d10b2496164c05e842d15aa444c6f391171d720a5c1208c750cde04dc5ed87d90fbe1ca49c9821d10ae222c27884ef13a606bc9b1889f03b5165628981270b2a165e72a910b091e14648804595925e10b42a989470b2a147468e8505024e103c29d81cb1e3a165c2478563045e32e43ec87e10fc61ec42ce85b90b3e14646f391171d7245ac02a81372471167e117840f1d62377c8838c750cde18743e9459d9f0e14647c04597881e34747288d291c12396c70a8e1b0a3215d409b822f0fce015493b8e4c8ac73ce428c8f328a67056c2778519026e3ae20f2ce151c12396c09b803d03c9088e1118c82824f165c29984bf0a761f342b180ef024e16669c085772771158e299853b0396154c8e482af0a6612fc29d85530ac61f3497e8597097e35f427084951c49165e0c485330aa6147425f892f0096492c2bb8efd0cc214ec97e87cd03964ee46af8d7d055e13a407b93c709c207246a48ef1205e3a0c10b888e8ac74c7c3e642918eb212e20c4c5330aa6144c25f892f0312158479f84bf0cc2408c326911f1bde0a44231810b155a35bc4fe4561a49615dc77e857f0af2012c2898065003e4ee466d853d2392045c637811d0e8a070c601885323a64f348279022831314cc28981888aa716ac2e391490a16004429e938a8a674a7421184250fe615dc008844d0a5a062624a8e54830b06240c2957e8a1717fc00585fa84f709ec58744eb9ed242147848d8d1b5912de0258d40894b16942ce8f42883b107452584c51361111699384b68863167434b866f2215100e0e582aa87f3173c4c543e980860b821d4c2d50e9508160d68205103e0ea21e9c3ef07da2baa1d6ca13133a289c97c8a1a873735ec139436f81b6044c92692c286d7381c74f84971d79008e0119387210d008e3478047274e270c03180930246007c9c0857f0af215dc1b584d906de008c23f917286df270c031809326d61d4416d8cf906dd0dfe324843486df0b6c92993970af90dae08f92491bc10d562e383028693221cacf430399ae002c92e42ef88ea2db2161c5d708d10b0621a9346853b0a743cf42b18862117c6ed423384660ddc12882b504a20ddc9b5894284f70dbc519423386ee09449b580252a4208cc1bb827b04a24d94b128a6a84f708cc12894f1285a09ec1f2931905b20a0ea11828484f70ddc119826526d600941f282d9058e573c1a283252cbe29aa128c00b06ee0a0c1f2823304f6007c128810d293a16a41f44295ab5a2a92141c2c304f6002c00f837704a204342e4816b05060bbc1608265052a0b1c1b582b0852b1decaa1829519810b06362800b05821a4a177c2830be60ddc005801f04a204349b5802512e60c9c32242c38be6002c00f837704a204349b5802502d6082414195732bbe0b0636285f30ef617249b580252a861c4c6608dd3052b01a4a6242838be61dec13d83770016007c128810d0b924dac012826f04fa1b5416483e50692164213dc00b003e0ddc1288909021909468a392492b4d08ce1bb91f5116d06de0be822100fa06da0fdd2e109d5071e00586608383266452041b7899212920dac01f1b2d06a600582ae82c71dcc5c3415192b6066a0a0d36b02a213642e1936b03520504aa0844703f600a40aec225055505060d48a7b0352) (ReplayFast.packedGroup 6 0x1bfc1ec44ef9ac64cba276c6171c69139e7b58c7c896f138415a82ab0b9209d2256c2c502ad11ce6e982da8777002c04c438180162c92166c2cd0775058e3c782db0b1218dc0b1403b8702007a01cc039007a00ec70440399c2a00e4731446d8236048c5c6814729b237941b38d08879b18d431886332bfa51fa1dfc0ed07860efcb278393188a151c17083cd143215346b74467a6d62a845438a99097e22dc916853f21c22a0a225d4c9058a393a0c2c185004d10b6362899488532dfc42687510249109e00584e687eb1d64a6743c18ede187c36f439f8c1e2e8c23f4373936a0204500436da9aa52543684359897e012a18dc0991e6e018c15642c1801a0b82043c08722850ac62d4850a811301940444297856a002c148c6f30b52543212ac7550dfe23c211ad1470841084e20c8420840f171c28541e98a0a53f490588ee83cb194c8d48f1a83c7599c0ab41cd8ea2045c0a3413f8b92142a035c06b0092199c8a3964880d7199c035813f0386451c9388237005a0b1c31682da83870a9c33391470386079453841c38cce3c2411b8209042a199c03582a7038609dc2e483031dfa451c0f181cd03d23bcc02b906a83d30a9c33385c91dfa451caf941cd846e082410a866700d609dc15381c30b923bf48a38103039a38b40f2c237027e01ac024802d0166199c8a39072839b418408187d10a0a073471941e39e1e36cc833932320de0f043e886e10a0a11cc0e6ccc5019a573a0e1c6671fc906be7728fdb1cf21f420c0c1e303d2086a0adc0412cc500fe01f803d1be1052600487d8825b16042bc850a81ef0ac492a40afa026142a054d2490b56109c40284230026005405780a9125e196c32e800b05c20b6c07b8541025a1d749108305042a0dcc15e834a825b2904093cbeb0a1503de8db8a41214d02a62d584230a8202a2072cbb91009032637c86e9010502fe5268b5300fa283a054c0a9015f16ac402801324921bfc28595270b8602bcb34869b05b646dc2b38c64815f1a6c2d586ff0a1619745f5800b0b8a549c40280130846492419882db236e4c84a6f8784815316ac9c0950c80f3133c2668a108097012c9b5807925fa119a052cb15098a27a2050c4cf286501e6025801b1255015612a877e8097006c97e804b27ee1d646358b05163a130c58a404ba5fa012c4f484d11639012e26784cd13e5003600d804b249254740068de325c6492c28985790afe015403c80a126d6007c08f80a527ee4bf43ac80a9015e055c62d925f05aa1532057cb1d18f240aa054c00d0142047c971801b0096144c92585790afe015403c94af249254746f180a525fa4dac58240a5958e442c87190fd222a3ce488b8eb90cde16dcb1f40a180aa003402593c880f32d948d0801f023e01e404681c280ab0034924805526d6378402a800d26d6492c2bc8de3009654a479b8f2701be4e7c04ec2d92c46556202ac0d1001a492c2bc8de30096006c4278f371e4e017c03080df05b2089cab18b91140a4684b11879111da281a006c055001a012ca8e880317ed0156006924918020ad42028055009622a406a84b7015e02c4056809d263e53c491e855d152e0f4454f409da53a492c02a88a90096035405785130ab2147428280b1096e00349248c01056a1014029951d003653a41e880a123aa02742b3844309c2390410980a9234d02766ec8c4d1292302c4f1815f08690156924804b2a3a35bc00684050456014c00d80a500aa50dc096809d06da22da04ec40513c6055c3234055814a027400692491802012ca8e8d6f080a014c274936b0036200c925929d023215e42bf8513069e394c02a908501523ddc5564055980235bc9b5804b017a22dc8d3834b00aa0c8c054821326922abc18588a3152502a630f89bf08690296006804b2a3a08ac274880324964a742bc85131ca602942ab834f01da012c06880cb05aa497c6818529069635ec4c840a5ad560d3a04ec04b2a3a53a203cc55b0ab21d7c0598c6b1c850036025951d001a08940298079286e4bf41cb822b025a012c92593f70aee15fc3ab88991acd01e6006804b2a3a492440180e480ab03244b48d4880a7150494e400d801a012ca8e92490036015403c82d511522e7406a93c7015e02b419e929d0a2614ec92585770af215ec02980a528da063a029c2af004a4bf4236838904ea0b8c04e968b00a602fc326810b13e5027680d8bed205901e61f28055896e089c006802500965474924880324960abcae492030af628143ff834c801b012ca8e801b10064a7492585790a82003425b91d12b92480c113949b259a281402a400d87ca4a742a0853b249615dc2898803004a012ca8e924900360b5445480d5278e02bc05695b5001a01e43bf8eb304e2029427b937d13fe0b042f285e1031627f203cc0d5015e02b401293c72b6a003416a807905c613dc26e82192d1501e600682d500f212f45f2809d01432ac4556861f00a502761ed84e1268101e626e821925fa138454b8a1d1b2201f45bc400d85aa0274a7893650cc24c7caba9181097e02942b4800d06be1dfca17807914a22aac5588a8519222a9a03cc3db153d01c621a912680ab0094631802d05b201c407a8c3c80673ae483c910b1bce444c1cf9116800308bc01991750fb21f843c387b100f20002029d0f31e86448476291271bf244147e5840b00ae)) (q (ReplayFast.packedGroup 6 0x2cc0b082a32b3e0b0c0a494df02ae03f413b822f00e60d0c8868f8919da446475d8c89081e04dc33c85a10c1600f465982530fb21f741ab87ef10ae25743ea87fd057e43942dd8315074206bc325884109e50d0e0bb8b65003e02cc0b082a32b3e0b0c16c82770b3608fc0bb8b65023e007c0b082a30fb20d0c75e80091cd90d0e3ee87fd0b3605dc5b2801f01660584a6f82a32b3e055c08f80fd04ee0d0c8d7910f062a177c043833f22390d0e3ee87fd05a3192418b41499d1a412c7b1904d1f5200f40a4882485870b54b0f41afa712093429285452b724ee20b0c11d023e023408b802901fa02cc13b8043039e0ab401681cd1182091c0988bd3035e0034161907b20be3a4c83b90391d2a55ec65987d910ae4e24b0d87e10f6204bc01e879902c20c7c10e87bc85873a54abd8cb30fba1ff41618af1099a072c2e9954109660c548b882e312b10b0e74a957b19661f743fe83170c9e418c74b87d0835f09dc80d800d1efa06ba0bbcbc1001a05dc08f8029033909b6a6f8d0302ad06765638179886a442424290d482ef175c00681771782007c08f817904ee077c863819d0fb237d20efc45d08ae42b424390b4833b032c08f85d7126e04740ce82a3011a045c07e859b04ee431caa7864900123ebc11c84290f5e07662e08cb282f3007c5e085d7001a05dc08f811d033a07648e98cdb011a0a8c08b95ab023e047407e82770086032c7b3821b231e560c3ec87dd0ffa05e40ef901b1ff2121c80141df8bae09dc77c831682f31fbc22e901b02f2553c24580091f7d076600f8bc10bae00340bb811f023a06740468117023e0a8cad5863b0a7e58320cec08d15e20ab431d954123a6453c3a2948082f33e2c7e28ba121fd05de5e0800d003e05dc0bc819d20b6007c006817702f2067408f8277090a41741518f750b72224a0cec11f00e6406c0ef811f0546537c0ab8d03077e0b54850417982ee047c87f8177003e00340bc82a320e905e600f808d022e09dca6f90170c9e055c17195ab217a3e1427190de82ef047c08b800d003e05dc0bc905d09222bd415194df02ae340c1df82d5211905e604690712172406c15194df11f2055cad580e682ef047408f801f011a045c00684872036192482e848b12de25d41518bd316fe051c7b690c11d3e40ec2dc803d14b5030e1108a3e809b159c8be40458092000c026901e8063173c45b40178c22185437540038a66004400b80132b9e05c4022804d009200bc0a9800326d60b8458083370686030c13b8c7d006255cc30040c385c20f441e18b0107fa4dacb358157033a0c2c54984db269208740d683ed03fa106c06b81d921a61f143e0886308ea143c207866f018640dc0c98d9c818705ec0bb83c702f2030c705419d85560ad42e482752ae601ae096878e800714cc022804d0092000c0ce806a83af092c136959280d7012402280110026005c0b885330906000c95f806b06a2573c026802f002a054c170833706860f6c1f3917103ae09dc15582b504c2243c0ab8bd70a861df436986c52ae617dc1078209042a0e0c40b87df047a1044a428ded199a59642548b1083af092c8b884db2b26075c6d291ff05b60adc136829923b509b65499315149d075e2a181c38efa265a035c04905c2075c00184830a660114026833707b6070ca7f83e10c0255cc0358950838714cc19b91710022004c00b8171008a0aac15a81c32ae6150a0ebc0030a6601140268049033b0674a7d847722e20ea4170419d8006120c299804500920b8419b83db22e2100c2704003809200440228533090609b4a2684b72a92000c89c8011090609b4a268049008a14cc25b9549000627a402687612be500c613b84e68007054c0228011002e004c0b895cf0a66120c136944d0586092c0248003137627cc1e094b513ed000e0a980450022005c00981712b9e14cc241826d289a0b0c1258003163a28fc5378af300fa075a001c04504da5134369802f061e000c517838315da01f42ad4003861e054c0228011002e004c0b895cf0a66120c136944d096e0b0c125804d009200bc2a985570bee000c51c8b1714da01f40bd81ad033a0b443db80d701ba03fc3e188db1646075434e86bf10d9000ea2684b70586154c187855707a651341258031146a29a40d6945d03ae04040818002806317c418786d30ab201f40818385102e1f7c11e8e371c160c0c9c68e13006115662eb830f0da615641c2855b902e1f7c11e8d5c8ab3134c0bd819d0f76210c23441d782f606743db87c3035a0b4407f81d68aaf092ca9694ff0942293c983807d035a2a6406e82d08aa70c3c12582b529fe1284527807d035a0b4407f853f29f6233a161d44d0496154c5838b0913ce2bac5868a3302f601f40ce87bb10860ad45838a3300fa134c1614553ac962a4a136c4830a66004400b80132b9e05c4022804d0092054c13682b5025a1e3c99882db296a14a412582b70aa62984985931504f5154e0248533009a5922136c60104da1014a7f84b7116e4c1c26e91a284db09cc725826d0b06154c3bc880707b655bc61545538c0253fc45b83e0890714cc0088017002605c4022804d009207e4086853505c20b6c1e88337068638a424184e72a5a392ca908552890745c42a18c37003217cc52087cb09064cba2a9c8b707c22a5a29ac00b056914ce024962889e3) (q (ReplayFast.packedGroup 6 0x458460282eb05da0bbc21f813907450afe3b5876d05ee0f9c15f437d97f2297400f90c5120a08fc3ef8821071e2eac1c484f902f60fbc793802506ee01cc60b833f1d120fa416c84bb08ba0df40d1876d0ee229943da83c9159a240c06d839d08e9117611089f3099a1172240cbf9003e066c635890508fb0ddc5d7847b81a2001a22ed1532bcd116e276953c885f0cf41c182e08853526c8ac440785c20b6409681272a4e1c449838c3c802f005c09643fd85aa0d3a1cfc5a11ae500ce1fe800d006647a4211842525c615e400991bd08fe101c2144033900624bc9b583590a261504300842f073e4cdc019439f885e003400f966b0f26159c26c936b0a821804401892f07fa08ac21495ff06960da41b3839e885f4dac2a086010a260d64401892f07fa006c22d8579270200cc2b38d4d030e16342bc858126d603f439c842e88b74dac2a08601125e003400d801f02520ff49b580fd003e13646a68187085211ec40a842f885e4ddc8d382950c3e131a217cf7709d510a69b5893d00e1101e2128015084615ec3f9800d0a7e47fc2c743ffa9862a021bec37d256d0fce5ba8003080d0f1e10f83c1818e04f21d4c4bf075226dc26b8a512952152452943bda6d228721dbc77727ee007c2a086ad11ca0cf417943a98a7629521d0c33916050e168a087b28707003c5854353a30a49c2041d19906e9003e007816f01064ba40348542810705bc007854301a2020a08ac4af09b9020e37b86ff001a16bc06686ed0dfa01240b78333001e07b49f981e70ad613740b29413169203cc041811509f9020eb0e83530f16020a1b8c38b255506a60348660801f034416781e703c207b49f98c4f0436033402483710a2e05140028333121614fca2088f303520abc5e182d9001e37fc905437181a20b3c0f381e103da4fcc627821b019a012429f944106e20e5c5a48165282606a429c80f30eae4c721b8c3332826411a1aecd29290e37e21adc5b70b723dea1abc2d903da0b6a1a1c02d04b62f9a0d7cbab00fa06ba191ce2123710ae61ae82b882ef0f440bb401180225a6a190c38f1171016622d8058863f00441f942fd898a0ffa0c5c4cf03150a4e3ae829280bb017400f42cd8e320b3206fc52b01bd0b962e5857085a300d45964041808211f20d9c21503650afe9f9873a84ff116413f423b84761ffa15dd1b91b850ae617e8d9e85271d5c4e642898c1e0eda129c63525b9093689889da83bf312c5b1407980f255720ecc28f15c106ce1048dec835f481c5d582f709f21db4438419dab8a518a0c4c5150e11061ea6f8aa282ff1a7435388da82f30d3c02294a282ef06e419188c68097012c80d4161885e438a0a4c5a50b42447209ec61f12c904de00f800706ee00a40e7813d026e032c460413d86ee00a40e7811d011a045c0a38974826f032c00383772d3e007c00383770052073c021813712d20dc43ab8d16826f047c00f800706ee022c01482ad166a52bc09b8043011a4dac07e827704ea15dc2d88805218a4cec11f87dd0fb61ff43c6813d02921b4c0b085eb033905860ef817882932c149f8413d84ee406c563815705a2431a09bc007023a047c08b81372966453209bc3772d3d022e02180b316ca00a408b808d023e047402e81cf055a00b4460808b0f66454c1618bf5030e35f2045cb35011621a48a6408b811616042c4867b1e320ef2045c02d08fe300c6358b6b0b99001e00f804302ee02cc5b28117011a047c08e81610546567c02e82c305b2022c19e8006811702cc5e989750b0e16342bf848108fe20142a8821b011631acb41842080bb047411d81cc800f05dc5b280b3003e0584151959f023e00a413b82c305b2001c80d81b300ba04dc7388fa51f363e8401e8cb30922186c3ec814905263e7a09bc1b3008604dc7ae8e691e9a3d5c01e8cb30c361f647a98857092206bcaa68f50826f06cc2dc813d196604dc3ec8fd31fb22194248905526da3f4209ece870922003473d41378b7202cc1178cb30fb2215c09b9027081e19e43ea86050902151412685050a124b8c801413799661f642dc822f0c1612440068ffd081e4f6a02ec1b3045e40c47d18f5b1fae409474293710c1619e43ec895d10ae40340d7850525c653e2003c17701662d9400f81610546567c16194df00524dac07e827702ae04dc266800700ba415c7488f651f5a168465982e527f10176266845d00ba0afc0068fa680bb00347af400782ee2d9400f80b302c2537c151959f02ae04dc266802926d603f413b822f00e60764129859b08ae117415f8189081e04f433c800705ce0d0c01e8cb30fb204bc18f832105720aec14487d502fe01742da881306b50d0e0068e6a800f0c543fc87fb0fde1f6c1208cb3000e39ba15fc2e5159906267bc8f9303123dba129c0b32b3e055c2668253224a3e442d082e52651094e059959f02ae094c4a984510922106c3ec90f70527215c0d7425382ae1334129800d1d49094e01e823d0fba1ff418a82e5001a3dca0ecc17716ca007c05981610546567c09b82c3005207647e78491001a3ed20ecc17716ca007c059816129be0a8cacf8157099a03f413b845d03b2003473941d98b3607620a4c50525c60cfc149413782ee02cc5b2811f003e0584151959f058600a407e8277026e3f147e18e750b4219240ec413782ee2d94014811f003e) (ReplayFast.packedGroup 6 0xe4112833f05b2454c1c9954126da01dc068811929be0d5429485470b0a0efc5b3947b293d0d569b694df007203f44758157215e36fc21a967f0916596a158c34f05b21b94158423b807257dca2280cf0196034408c822b29be13649b58567056a0aac0a080772a8253a41aa8541178604b4729823b02e20fe4839919327e24c2c1adc61f0cd508ee1a7834b07a208ea1aac47102f20d2c1e8868504750c7640190c2827f16ac09f43178b56142a181c28f2035095613b90c314ba4df412a88fe85e34ad43b442eba3ae0baa130c0452369025e04b90210eb508e61ed82d8801300243fc4223938a58dc54b400786ee001a0aec0d1005202340e78136824748b467183252101047e014807702b9046e26292da811f3e2c2478f7e80b718d41424039a96e016c01c880309b2454c1ee405b8246046c00f808f09b20c0c8a9856704720bc4046802926d62f4c3a8857d0a62516c02d850327062c4202dc23925d61d743af86150d0e077c28985af0b2209842ea4039823e08e400f808d011e088c26c91530236048cada805b0a7600e40a394d908da34241af8d3680730bc408f801f011e13648a9805b0a46201411c808d2b6a0c7401c91d507620d3202dc425265d00e626c801f011e159c178936b0a76148c40285770af60d5458c838906da1da457d82e30472007c047808d02462eec0168131023e046c26c830322a609dc01480fd007254d4038805b062a1fec3ed823d04633cccb528f4280b70d6c18b864921e6441472c805b04610d56178834a863b047ca5a43179f2e19247ca4303a3ce322a178d387023e1364b1042d7957e41645864231881a08c2148d23f242d078e21e84ff068d06be0209174824f1684ae14121807e397a057ca4f061226ea04fd199024101de379807726d6180404f833529be0d0409382770606170c2d480af005203f409685c906aa24bc17082d91b4e30f4474956f0a0a1774857858502ae010411e87df0fba20843fe83990cd60c5c30f83c8813f1bcc04f41278de6049a03bc6f300ee049e19f809f877a16a4035950c80ef0c0c2e4892f0de616a403b834115ba0ef404ec06b055501de18185c30de60d5449780770e8e1724096806b0c0210ec16c82ab013a161c2c185a903b612d419a961e813b394caf3818b1406599203bc077013a01ac148409d8de6159c18185c306aa01dc26e860104ee1724b34806b0b52049c8e8809d125e175c16c9319080e4ad4ab783352abe0f54282809f049619ac6ab82f7035e187c4f9409f83c656fa03bd1d10606170c2e4800b077a01dca5686f480ef0ef4379812d09ae0b5c98c82d9066a027c00585a90ace049c8e883030b86160c2e2892f256a02dc1cc8dbd0a0a1e1403b8351215e3f7c6e38da105e204d418e409d8de60c0c096858308ba17242d4846f28520272237c3030de6480c22ec51f02d655ba1dec3030b920ef2128c2511811116e27682da88071b148fc43ef88060fbc15283e70e920b8416c812d08de30f2201c0d907de0a9412c872f08062f0c1f38c2a880718ac1f7c0d929d61802139cddd120e355206cd36b04e603621dec09f125e0432139d4e904e602a4005801f021a070433a88e5066a47444794273a96a1724181800b02d6196c9b593c704e649c462d928907ce52720e0c65b26d600940e043a9a3f202a4086439d8a1a25ea080d2e702010e0ea6f8b2e840f06b4102920d03f5076e12e930683572ff47868d3d0a1a56f20b1cd5b2ca105562d5820682671c343858b8723ed0406265918c80ef537c1ce8541025a180426b83a32c42394c857828f0a763c44ac78569164a0e0c03b85a9190a549c1cb86f506be262450e807d138901de85784d72c420e7461f807707ca4a5203bc2d11fbe0a3c0c38737017a135c1ce8b9d04963d2493088152582161416a8077143a0ea40aa8101035606b40008a948203076c3e28a9710d60ef203bc24b0fbe205c3ec828f030e00d41bb96332bb2066414a81630cd617a403b8101177e250430e81b1026607ea1c1c38320e658ccb1b95d8874723ac729901e873b29141bec37d010201fc4d5437d939601f4510414d829a1bbc15842efa44247e43bd8d650ade550a05ac0b5017612f2153c00b00d506e6aad840282c7285cab28a4e80d72c940dc93a700520bbc153930702c600a442781b90a7e01aa0b1c2a7260e00a442781b902c6150403541638a860a9c9838029109e06e40128162837344b49d3802900862f7c42780d5044e47d45f88b9100c2019402f80df03720b646b1879109ba15acaf387570efa062c4ca8a3b20b90d0e0968c3c8113010c0128f2717e22f0407980610112089c899821a85df0b6c26e928c85db537c55042eb8de21ac215fc9370273068c5fc82bf17e204e46e78bf8857f0b6c17083d1088a4a320d1c93717f2007c09c81cf011a237c482843b026f045c08e897517a604da09ccbf929aa2fe44828139264e11f409c932717f2213c0d1845b05b5068e5fc81a30eb224141bb926d000d068e5fc884f1e4e04e499386e3003e2c641a183010086116a09cc66117f2007c0cd8905163229741bb8481109e43141c4838f047e13e49038bab0fb21f94097837d0d1e16bc15f813905b613b43c741399e4e0094039804317e212ec0288139282e117430c413982f61ae41f781a30f6a202c63393390ce2))))) (q (q (q (ReplayFast.packedGroup 6 0xc484e8007001201cc01c82d90062579c30b84e91ca500e69b692491add002601c800d05b2034401894df26d60bb40049463058a2abc30f911480134daca6f8031152e430c20d88e509b5001e01880072186002407592e30a2600c486193810b5a164c9718505274e006c88a803104aa0c747088f3904821f64117910b2226445c871840f176219bc2db88dc801300c40748007883203ac0928043023a007c08b852b01a2032c0038009046e0a8c0168bd30115002620c8a5d024a001c065805d0062406c00f802901fa567c16182ad06ee11ec79d8ed72ce23b7c79e80092d4d001e01880d1003e00a40a08d27000e0ab20a0c0d10a5600c411b81371a4d049620c934a8233465c0e540eb8062379a074c00d218502de01880fd1e721b848714053806238d201cc031203500de01b841e8067420c7f28649210900c605b8031007200cc0fe944501d203ac0a080530bee17c405480c9265d014e01c803101d607f4096959700a503ae01c8185006700c411584d926d600cc30080a90efa03ac374853f02324cba075d36b0066180401c822b00621df436280eb11120492075c0330062014e054932e806702dc01980eb00a602dc01894df09b200e40d388b70b9e0aca0d3c053006200e4159853f00620a0499740eb816e00c4019964880a703ac11280390062537c0298157034e04b40fe959703a508960d380eb016e00c4a6f8039056a4ddcb2441a7816e00cc01c80a9030b02dc15a40eb8da6537c0298157016e00c426c803903fa03ac14581851c3a3b946c38fdd01520a7a0c2c03109b200e40fe80eb16021df4a6f805302ae02dcafc81d3015224bc8ae82b5004e48b205bc031007202dc94982248233351c307847f25562e8a05bc0b70efa014c01884d926d614fc2a0811908461fcc21285790026005423f8b3f0b1d046605b86ed0a7e1df4018822b09b24cbc6b48d4708fe0dc45d140b7816e00c417040b7867a0cfc1794053806208ac01c94d08063003411d8053019e032c9b594df11fa00c408c822b007202dc65a89692ae21df40c2829b1b36069c9489285192e36bc42686f70699069e05b8cb50476014c01c829b1b36061401881a7019e537c9b588fd019655c44b495a50efa1b4c26c8f67045632743bf878b082638bc1ff429b830a00c4a6f823b00a6033c9b588fd019602dc65a957101a2497c16c815726920c2c19e935f04db150426d41858476014c06794df26d623f401880cb016e32d4ab8877d09b23d9c0d3822b00721d7c62282b90efe0bb414d8d03030a09b214dc23b26d6069c02980cf29be23f401880cb016e32d4ab8877d04561d7c15c877f05da311426c8f6700720a6c25682c503090a6e05b8cb50476014c01c8d9b034e033ca6f936b11fa00c406595710efa08ac3af82b90efe311436984d91ece0ffa05bc23b01a24daca6f803109b2083c14d833d066611c416c8541072e02dc3b18354816f08ec01894df00a64dac47e80d10456046414d8b7f08e2136419e82d90a820e5c4ba8333041e033c01c92f509ea52ac2b38365016d0a6e14d8311041e0a6c1ad823b0062069c02994df09b200e49b586a9072e1a8419f83350d5e0b648a9835f02ae13d46df84350c92058c176435f838a4a421adc23b29be00c426c83110a821d8c9b58397067e0cd416c835599f20dd2188c541006208ec179c03905e50a6e14d823b29be069c01c8163152d0a6e9b5805329be08ec26d81a70072106c6e08e3105d9069e11d936b19fa00c20c2c35b155d014e018823b26d633f401c816300a501c630f902c80a700e4038829900620ddc11d94df26d6287c029941d02d60edc528929d08e22aa4a7e81590d1e2042038c4d929be08ec01895410efe00e49b582ed00a62a5c30f8aa5076e4a748e14053a0622a5c0068310806308eca6f803926d600c403885d700a6069c47e80cb019e0d7c1aa829b05da19246df8157245a02140c2435586be069ca6f803100e2175c029803907c2055c1aa907286bf08ec0d3803100e2175c029853f29be136401c936b0b9e5504a7d877f02ae0bb423386492295069e01c84d929be08ec01880710bae3f943be81a7053248b4362800d0746183c4754299801a4b520d3c53f0efa4904223936d0b020e8a038c031034e01c414c843520610a660388031034e02a447540718062069c03880a920e6136411d803106be050406780cb29be4dac14c8157245a0214b34435f8a7e3c4214cc0a926d608ec6d280cf01960344a6f8031023208ac29f8299085a23d435385411a9e136c2388962853302a49b5823b0062537c01c835f06b62bbc14c828d0c3e35821adc35b05d90d7ea758f54834f1df411d94df09b200e49b58ce50166184c23f83550c1e550c2bc85fd0a821b0cae0842b05021dfc0d3815708ce0f820d3c1a7245a3f9a018c23b29be136401c936b0c02032c067835f08fe15e4402836d06fe00c49bb8fe686ff00e426c94df04764dac300835f06aa033c065847f0af220141b6837f22a604641158157076220341f043b1a6d6469c30f82d907ce2aba1bfd0312112055c45b85cf1b7d0db69b5823b29be24f21afc00d26d608ec30094df09b200e41af9073116e4ddc8d385cf06fe36fa1afd36b0c0200c49bb896086ab1364672962c80634b540188d2a847700e411d822500ee0abc26c936b0476) (ReplayFast.packedGroup 6 0x46c56189e90d8e0a145358ad9017a046458d40bb81764cba045cb1d07b6474458e405d88c6371a014c12700a604dc00f80cb00ba022c01480d1039e28f41a540d1801a014c1bb847b0e6a001a045c00700a6055c9b6808b06ee11ec39a408b82ae007c9b6852b022e0474068800700a600a40ae81cf1dd225d45e9808b1dd9055e9c3934a826f00c4249412780a600c402540e9951e2bf451840e3824e4dac04c800b109e038c26b87810cbe3784a3f932e81c74dac054831a81733afc283850d1d6d005e33080770172198434d9199198202e4330919d026e0b640719575002e30f2071c1c726d6198405c80e9028204dc012938f1072038c4c98396828308b495e413781720d3c074c0b905c2198407490c3222a1d94059804926d60354007825081d3451c33040b98172394488a848f21fa02e49cc8d6a8173071c32182d5203603a405c85a71f82049c6f3960905a21f743fe808908aa438c23b902117963e1a05cc0e901723cf2093d36b07761982092c00b021a32148fc877b2b6500de12280370fbe15cc4a64123854e2c9208fc7071bad046e005923e82332c5404480a5194a493408d40ff917603f6a3b84612b7503be06d80dd15a503b615f8088819f291c7f240878b4a021a046c5a5073d014e0298031011a03b4ace408d80a600c437180cb019e0234983923b229e4c9c6be806f0592259c6018c6f0df5023602980ed0062022437d802923ce003409c4053811a001c16d963506b2014a066c00308290236a6f80cd09d203349b5808d000e022426682ed01a202f4018811d147e29bc566821d07e203bc1e883e7161a2d0c0d695950f82206495382e708ea05ec0be8af30e8a2cda077c0cb00ba00a4077803101124fcc2a68a3d26da0d140d18b190726413c16c8da7097103369b58007160a0222046d36b011209dc00f800709821334a6f84e9164d022604494df02ad02260448031011a09dc00f86fa811b03341708089019a537c0ab803101fa03fc003803124ea537c9f9936b260e0d2410c86fb077e023409b8f1281fb0224a6f8157000e4dac07e930705fe086207ec0fd01120334a6f8157058e4fcc076803104561bec6c08ecf109a07341a240ff96321bea066d4df019a03f604494df02ae00c492f875927ed0336044815701da00c416a959c8113537c044815701fe13c42948635019a048c08f964f025a1e043e580fd230a02a4a97858481fb022407e815701fe047c31a94ad09e20e5c19894970b56164c19e812d00ee04643e5952f1fbe42bc0d787e1105a04941478a96824b371c6978dfa82470f9404480fd02ae03fc31a82e1001e0a1490186ff00ee10a2066c635255a503403b80cd260e45a409182d50e81048e0549620823f022402d81568233022407e801e81ff022407e80ff003e00ac54b40ff811203f40ab8635004a1e0407f853f0a822c5ca92805b0bda17cc03b8a410dd21c4c6d595cb0c6a08cc916932512c601145ba841481ff055c04480fd26ee18d402d812d11e21f2ca979072819b18d4a06807707dd02761f389ed0a8d022606694df29fe055c044816b023252d2044d4df02ae14a45838a3513d2088408f8b2101120f9407f4089a9be2c84a7f81570a522c1c4f48a350442048c04e93f1019a047c04480ff878229a2044d58905c2134430f907d09ba4c1c31f81db0112504c15882b4819b537c0918aed013a2c7c35c94ff02ae047c0128529160e03fc5348a6b07ca034c00780cd044e558c58d858b162a03e4983880104b625b207fd4df02462bb451a817b02ae14a4583837713d2047c0d680ff16420f9ca5a80bd11ca2c5c9479257113903fe11083c0813b537ca7f839329be027407f8b210d4a0fbcb1840ffa9be049c534812315da28d40bd89e9044204945838555023e1c1c1e2820701fe04f2093d4df29fe055c04e825b04ba00941f2812728260d3cac48cd0824f0f940f794c502fe0b1cae78bf6824b537c2948156813b537ca7f93bf29be53fc1c9809c8247537c0ab94ff04b23ee41c4809c823f2c7411c8b1d023e0f7c5aa411f93fa2c749408aad0ece201c58982b728824be453a41198232151c35586a501ea2fc45b0411987ce0d3c0018d4081e30b141e881bd063e03c207ed28102ae03ae31a800b050902dea0981652cde531201cc7570a5e35fa01bc729024d00261ce80f6800f00c40038073025200c480d80090196001c039936b006e0b5405b937d19e60bb401c91ef1a4e537c21b8156816f0024018800700e600dc16a901b01964924693843701d602dc0ab40eb8062466c114812d2b2d00de01b80770062406ca6f80eb02ae49240048f1501a20b6469382c511ce0fbcb2740eb806200dc9248009000e01cc05bc4110b8e08ac9544037a9be00c40048f1520360344003807326fa00dc00691ee806f055c54b83bf0569002600380310606032c067800700e600c407e800905aa00dc01c90c30b4e1b8407580b7023e08dc08c93cc823f047c15740b7800e01cc01880370072430c2d380b681d700c423b925f2476439ca3580e6806f00c480d936b006e492430094df218603ac20d826c81d700c4a6f800700e6406c37d8156806f4dac176800700e600c400494372036034400690c328aa254c3f0882d01d6287c4908a51006e0564764833d226e0f6c091937681d700c4af180068013)) (q (ReplayFast.packedGroup 6 0x5d408882e728c20c0a014c53b070600a44b185310112318c20d84cf0ad2430a01fcffd12be45ba017c50d01c20cc47714001803e0b5417e83c3001a0cc419f833d07b6049c18d801f05fa0034000802f007e058c6b8927105c648ec8fe8089025a17a4ac08e53215e2f341478dde807f007c00682fd000200bc01f8c3f0112028c05381350c8603ec171916924764914aba86130b7a42ba07dc01f001a028c05381350c86061c01f8c3f05fa1f2c3c080fb01fe17a4ac0812d24e2182c72990af22ea273c3ec87dd0d2a04bc3fe83710a761e141a88be31796582c7b04135826e48ec18e40a7802e33f4af440a38762130426787cb046d00be0068c3f05fa3f7c76380b301aa00bc7318d451cee3a8c747822f22ea1244147860b081219c43ec8eb9030e1f5404485db1d5229dc7614001801a30fc8958ec5001a00fc05e8f0b1e86414c7e58df91a0e4344117917527fa04d414784090fb200048ef8c130146029c185819103f50c6e1e188eb0842365481694fd205e3a0c7ff8fd501c2355c53b91c2824f1bfc0d4833f29d20f6c19e800d003e049c1f0854109b62ff4b3c82ed0c3e5632093c6d3067a0cfc198800d003e53f46ca89570a820df2014c029024d03c6014831a804b009407842238052088a04bc029012d10b60148d40815f00a405742d780520b5a215c02914050df6014837c829b00940a64133804a04ca214c029085d108e014907e822b00a408a441f804a18f20ebc02903ad0dce01483728193009406440a1805202821d6c029075902fe01480be859f00a4167441d8052110a20cc0252cbd10560149614800b00a40024413805212c2207c02915751036014841c83ef00940fb4407804a4b3a125c0290495100e01295ce87ff00a42d143f98052303a1f5c02918450446014811087c300a4ac943df80523cda1eec02513190f5e014891e879f00a48e443c9804a1b2a15dc029057505b6012816c878300948cb43bf804a3b4a1d9c02907650936014824c877b00a479342f780520bda1ddc0292d2d0ede014948281e700940794079805201e21d8c02913a105c60128170873f00a4960439d805220c21bfc0292bb10dd6014963c86e300a4b09436f804a1c521b6c02913dd0d960128cd086bf00a4944435b805222c21aac0291e690d0601484a0863f0094389431d80521382188c02909f10c2e0149416860700a45eb42ff8052299217ec029278d0bce01494d285cf00a45d542c380522fc215cc029240d0ac6014884e854f00a45ce42a180524c4214fc02512d90a6e012896a81ab00a406a4291805226aa145c029136100b6012802c850300a44e2426d8052279a128c0291345091601489b8847700a44f042398052275a11bc029139108b601489a8845700a44f54229805226d2112c02913f5087601489e8843300a450041fd8052269a0f7c02913f107ae01489f283bb00a44ce41cf8052267a0e6c02913bd06f601489ac835f00a44d041a7805226ca0d2c02913a9068e01489ba830b00a44cd417f8052283a0bbc02913c9059601489dc82bb00a44d24157805227d209bc02909b904a601489f680a700a44d7402580520092018c695180d00a60148031025200340298031084104aea6b8acc824f26c40ac89bc807700a401d409980523782049c0291781008603a9293004201d403b9387023a00a404c89c302a2407a010c075270e4cbc014856700ee024c692931118aa01d40109387023a026416d87b303e2049c98380f92bd62c6446d8405266a04aca7b87d701125a5c9ce412b841a5922093c0290ace01dc28d409380ea00841c282da80eb00840148f270132010c66c807519ca20a406f838505b101d603b856919b22e4402f8061178a159c0148bc101be281416c879109ba0a1431782908043159c03b80291e4e009428a867f004216042bc807515f2583a010c0770052026401082ad06823c9c28a9459109e0cfcab183ce804300a4793851528b215a40f5852f0ace01dc04c8b1900c6038c6f080930042077c8ca84dd01f249e2010c0770ebe0b846748eb5004104760148099023a14fc79381eb0dce049c02380430efa213c997860f1af24d7402182db24f20be40bf4127805202640498063023b01dc64f411b814a022a08cc4030d250156a788054822f0f9c077c74128e601dca0640cb886a37f2003d457014a001c00b809909ae022454b89e9146a2c54363807b01ba044c3d287a10fda1fd406580ef022e02a46cc8d8b092e122c68f836f1b1e2b0c8d88e5308f2567a08bc007002e029426b8b15152e27a451a807b01ba022436381130f4a1fb43d087f501961dfc077c377014a2a5c0448247246a0a8456185d700b5032e00389e9002e135c58a80dd01121b1c0528a97146a01ec08987a30f861e84439884b0196034458d8ca519422b0c0bb8b0681a30f9411381bb01a207cc0b7931281a30f940fa81f32b621d0c51240cb93d229a40658b2112aa523458d871b160d032e534878101962c5c356812b07ae2c6c6508b068197031c0ac81dd05fa0f0c47d8b1a814b36140528a6926d627a4063800b0112071ca789365097e032c1e183d1160e06b498f957501de49ea065c00b29e206946c280a514d24dac4f480c70d8e2c841f582e129160ad415793c7160e0e2429487811a610296005931f26d6361405280170f02) (q (ReplayFast.packedGroup 6 0x4a0c40e4027801a29aa008c011004e1a7435385650de1004601380110ebe00ac4bf80330f160d92019c02b260e1d7c182821104163802015c541006600ac00c8136805714a40428027002200ac01986a70cfa1d7c1758e6700d5021600880270e2e0d942e9806b925e03b2019d23b05920b14013867d00561c74163803306ca0f9413484032ac500ce202923b058a00ac15b801f002200641a0889105da075c3128199006500ae008924e804f00446138027068e0d3c001814325ea594c162877d18e1009e00c80111122009ca2683412c620f8461391f707860f441f28a93149e06b4015914d056e0214953402b81ea1df46a14027803251341a080112c620f8461391f7110e1dfc180830508960adc06b821501ea2a4c01383ed0e0e00ac1e183e5149e092c102853f152100ae1a38261069d0046015806b066e0b64015806b066e0cec00c82c7058a09840088da5185501ae035811902370b5403b834e823300ac5f9944d005601ac924853f0032150426d80e789fe258a048c0b9218501ae00c944d00ee0d3c1f383e107862fdcaa4802b06320d0416d82b700d602445868707074a207c3e48a6f035a21ec2a083828123006418781a304da324c0d68085903e15043e4887b09b501aea268a4f289a006454981ad0e0e0d0418c83a5103e1f2443d8a6309b500ae0158077069500ae03b806b00560d1c1f282a7000615040b9406b8d4a0f9c1a3402b803201ac16d82b714d655240a9944d0032021401581d6810b0b6c1638a6b00060214a96801914c646e200cc77b0032039c03480910be6070432d8381023213c437480a914820dbc086831f05b60b1c1648dd314d6101c00180850ad20e6a08cc0e700d2024432d8077070207042f980190ef61bfc37480a91482049418f8472812304d49b2877b02361c0408c809107b2039c03483dd289a54ec53582db169a0d345418a1d07fe2a341258a4f056e0f0c1e883f101b605ec5498707040904d63bd865f0c660f640738069000604d45358569057504d63bd865f003e18cc29e851d0112374407f411b8ef6197c317801906c9046608c811a824f34f4044412182ba0c24514411981ce01a400c877b0be6070432d83810dfe04643748077015229041b7810d063e0b6c1638dd314d60d2c2b480451af654441cd41198dfe039c1c0865b0ef60464aa183a8823301a41c0865b038217cc00c877b0eba0c7c16d802b1ba6046208dc77b0cbe1dfca9d827c81cf51341bc40878f82523201ec0e71e72444c52e811b2d1a445c01e82430fbe222c0438431221d046eb468e951d8e3aec75b815f1cc1039e88991170db241e204fc00105b101b60368df68107027cb14809f0dfe002c00780490106238c3c094df01ce23ca041d2fd013e048408d800b0dfe0e5c19992a50412020a090c00b00921bfc31a8935072e05a497a411b813e1724005800f05fa09c207dca49156201ec10c40e7801646e41a9409fa28e027c2f986f900162c9408686630ebe18d4177409fa28e34fc0058b25228e04342e4804901ce05a446b81f902ce045c28280770f0214ec952918503960824137809f2baa03ec1cf819d1b5903ee6da93771e01039e0058b25228e043403b854301ce03ec02492e9294503ee3c085c9025a002c073918505be09bc13893cf2925039e2e4833722e254b48bb8e39030246e204fc5c900160cdc16a94bd247a532c04f40df8bc2411204ec2f911b500fe35686a50a8605ac01f404182b6010409040578316130c0f7403f80020b6405883b7007e0cd4352869f0d5601dc00088e1256a474402b81c5013a0e5a02bc2af128900fe35683350d3e1aac000813b17360b3410783c919d6107a017c383099a1344112402981be0b0a000c3e5001a0cfc000802f023600a413b833d04c60f6c1f3861f164100be014802f0126000415782d505320e24b40402f867a00a4049800105fa01dc0178d572716002c9c6853b12be0e0c266901b14ee23aa017c029000201dc61f82a5067a10e4049827705aa0bf41e180bd023600fc77a8e5d1dd23bdc0178d50807f01dc12087d910ae029c73d900500ae4e2c9c68525007d029ea7e87d080af09043f0879b0fb21f943c490031f3a39ec7fb8f511b16326c305840b00ae18348c883a711b209fc0c181b1032a1402014c3e707b600a2050c1370856430a014c0a70052010c009800d00020b5417e83c3017a0f441c98389084e049c91d80a1026a0aba050c3930712109c093923b054a113cacf813704e6022405080e6814f00a4021800d00020b5417e80bd07a20e4c1c48427014e0abc07d8174826b0224b40813482eb54e40448135826e2fe207dd23b06c6035607f8088814f109c12585d7054a035491d82e705ee0ae418880a701121db467f81ea81ab03ec173811105ee0ae4188946701a903ee1a483010eb21d7c8fe841d011209cc21580e79bd6430c22a80e681c306a4213402987a200a206ac53b060500a606a800d00020bf41e180bd072600a407083892556318c2138127110e0a8c15280fa824f0f4c12582f3014e044417b82d705ce05f456681eb0e0e036c10340fb84ba15a465e808881c30fec1c692ab18c500a606a833f07b600340008393067a0b541e184270051029e08882f7027a0b5a014c0b31fbe14ec01480b3017a0ddc04484cd2bce15a409b8c632476) (ReplayFast.packedGroup 6 0x57e2019c00b003d001e005801f007a10a401e803300ee00040418069069a0b6409680a50cba196c92484bf022e002c26b91d11ca60e5c003883906c2374cab1858510da0e7ca3440a58066020c32e865b00d201dc005958f025a035405282d9187a03741a68839076a1da429d94e681bb10a401e40d5807a00040418033007a01a403b9249025a002cac7811709ae15a48e887850a7614a402f8e53293a4a541d18585215e0e7ca3182791b8e35d42458d6c810700cc01e86ff025a330405291992aea0b6461e808300ee20e40058141072d0296000803c806719842b480a5007a000498f87810066035400792032ac65724502923f007a000495e800b153d03563308569014a00f4000931f00d2003408b800b05fa4af41cb80ff156e5504224950128c500ce3c0923f007a002c0008032814b00f403484bf0016001c40d403d814a01a43bd8663014a00f42f9800b0ebe18d4177924902190336a09839c814b033400580a526ee385c07440a5814a03346ca800b03f20dfc03f8222819b3f94052c00d021a00f42e4800b002e01dc052825305aa0b14ac78c2a814b002c00b863518b600f403b800d021a029411980cd06d20d7c1a540cd807a002c052800d021a48842c9812d00ee002c00b863518b6043413280cd00820b8c32183fd2476394c857828d0b790296006810d0016005c132863518b600f403b80892be6005c23b8b8505aa03341a7403da6ca53c4005803d00b755d400b403d8cc212fc006810d00161f2c142954104fa4b54003402d8016016c00b400b807a00b406a81c70016037415780a5253a0a140708eae81bb035404982a30086017c000800b05620ef404f92032b924e7c077405f801e012419e842c805b035406e804301d60ac40168063273e017c03080e30016024c04f80ef850a089c502942281d70ef406ec0d5001a03740e3800b014a4b54142853b05c903760e380d500d2109a06ac0eb001653c40e382850f024c7c31780d505621e3a06ac2db05c20abc1d9856901aa51b410d917b033d035617d83af194d00f60718534804736b40918023007a36b2065c2e32d4d00f604c9648804736b40119029007902be9d380f0807b378c9c393a706b200f2011cdad1006008a055c5df0ee202ac45388bd2a3502ae3d587bf10de080c29b409783d2451cb444095878a047a043c0d3110900e63b18038810b066c00b406b878630aa033c1c9049d015e36683be808b0e244874031842a0c4a012c045004900ae21580570115006619182a080130024861401780ce00c49b294f100320b6498c806b002e0254141401780ce005c015806b292a408406a4033a63200cc16c406b8032005c0158067006201ac008839680d70b8498c82d926ca1e0cab38e170c620fd4a11833506520cac2d7810880cf01ac00c931905c20d7c00c91d1010a005c03b801100320b6403382e0810b0044096406b802e0064008805505b23f1c535800f00ee04b4033cd5918790156008860080570064160401780320b840068055002e00ac184830d01c60bb202ac01700560c2400c830d05da508402a8089012e03fa02ac011002e00ac184818700320c34176942100aa4e3c0338a8d01b22a943b685d7011233fc50e4067907a575449985c90299015600c82d92632004409682d2805700648e880110056006418e8077164a1a6c096810d23f249c4aea8d128057006401591d1050100ae3bf8019263231f41f4927304d64dea00bc017003200c40159421047100ae0088031005600648e882d926320b840198077025a49241698055003e23541eb841510721e1202ac07705c24c648fc949d12120d7a019c78129e21dfc14280552b8238a4a1682fc802f00c4015801900224744303806b002e0a144568089079a01fc2f280ca802f00648e88a2900d649c403385d7204200cc015801923a200c43e58ac50022181c3c0811707fe1db4415824d010a15b400b853b0ad2196c0ef406b80324744018806b01de2b42035c01923a200ac09086390efe00cc00886070eda20ac12686cf031a4a648238665169a0d0c16c403380324744514802b0022181c55c837b00f6007c1cb8dac806300648e8831c805700648e88a82803300c400c83db150500661ed802b006600641f383fe806700c41ed83e5149d00ae1ed803107a22a4a00cc3db035a1c1c01980110062061c1e18a1d00560dc40438011030e1db401386b7003100ce01883db050100c61ed835b07ca0f441f38031006629641ff8abf0f962b1406e806b010b1324044406b843e0224063948d00fe1f1a019c23900630f9c1e883e500220c241ff80af04da055c3b68707035a00c41b686b706120d6c3e5822b07f202ac090403187ca02bc1e8830904da06b41f383ff0e0e00440ab83c3024200ac29d835480571db401840278e0e0fc440c843f05d24a9a00cc53b1539004600c8011289a0c72008c02b00220f9400c951702d60f8400f86f70dfe009c04487610ba100aea2680190056293c1a080330032004400f86ff004e1d842a084db02b2049a019c01100060cf421682e08057004421480110dfe009c1c5801f0056370400c829d0a1a1e1426d402780220e2c013402b8dfe1bdc3914027804e006467e8010804f51340088019003e0d042948027001a0b6c04482b702c652d41f083771526293c9538281151a)))) (q (q (ReplayFast.packedGroup 6 0x3ac061818b0836007c0848dc7001a200c0f88d29018e03d206ac1250316030e2a080d90212030c08f808b00fe005405280ef02b6059c3b691630a760352092c109023e022c03f801f024a04ce09081671bed049604580d9003e005405285050e0a1514084811f00fe1df429f80d5024a152c07a8227099e106c12a84131bdd047e00a8aa5030e088c00f861f1bf1046e0998615063e1a2206fc2931929015e70f8c4680a7047c00a82290c3e0574a2681a700a607f426685df22324a04090405382ba542425f801504520574a2681a7023e187c3b7805700a6037c0c29263186a08b4465889b03fa177c32886270236073a02bc15f039e047c0ae83db289a1004ab081a703ba06bc12488b300ad057e0af80150451057e0af81ff04a1057e0fe80df030a047c30f815f0ede471415b816b0a7606f4183923b045a03340b0416b81be06141e2811f276a2334424876f0c3e471415b81fd052247c49f4415f823e05fc30f811b8c7e03e408f876f01be061491d9285056e471412840dfa882057202bc6b906f6037a00ac77707ce4b2439f88fb0e820054628805705ba1ecc95a801325464cba02bc77707ce1cfc38692c929de005608d83e718a200543bb816b0e821cfc38686ab083e057c0b682a708e20d14918826700ad05b616e815f87ce1d0435587770e7e4b2ca39811b02d60b84163870b054e0d7c1a29231038a4bba08dc3e70e8200fc17040fba65e063c25382b30111005625187770ad6082410583e729d653a447286ab0e7e0a6c9658543002a11046a3802b2bcd00569db8425003648545f280151c55034e88a81bb044e0f940fa95b12ac6034ca098ad917cd034604084928177096409f812d05b602ec3c740ab949202ac0688b2101160e4460882190442022c1c78391070e2ac45ab8aff0bc221c2068c405164102ae07d92811641025e04088ea803305aca208019168a025ca20816d02d602940948b210cae0f8c2698ad115ee02ac1bb8295287657ac59581b71675025e0b594411485006604b8393003201cc04b83e5055629ac15a82d91212046a00cc16d1b2a025c1c98541288205b40b580af1666047429f854129fa00640f188ee812f05aca20801f033606640ce81951b5a3d540b68541014a2ccc2f180d1036a057c03b853f09f6025a0cec01f02da05ac51381a500fa36520cdd44102d62a940cc816d003e016c29f877f03964d020ccd44102d62c820cac07f06e5063e040901e82db51040b64177a47603320b6c16b0252290c052816502ee0654af5923b260e063c57b82c704b62ccc0cd816d03ee0b540f8419582d605940bb819503322bdc1c492f0831f05ac5218129044202940b28177044e0724af580f9260e2bdc123825b033606ec0c78b450596054c53981f2831f089c10d85050a7e0224a7a818f083601f41de8dc6833705940bb808910020f8c29f8b44833305ac0528a43025206543be8b4507c602220cac227019a15aa025c04b0841028629d81b90329001e00380a0832b001c531412b800e04aa045c0070115064600382d6831b001c215418b800e0e0a0c3c00705d9060e0038422822b001c08a40c3800e030a05fc007017d0606003950c82ff001c206417d800e0fda088c007022105de00383e082eb001c4e34173800e2f0a0b3c0071279059600382f682c7001c47a4079800e01e20afc0071b49056e00391a682af001c8c9414d800e33e20a2c0070621050e00383028283001c17f413b800e0bca09bc00705cd04d6003949e824f001c15c4125800e4862090c0070c01047e003828a8233001c5664117800e28aa086c00715c5042600381ea81eb001c53740ef800e2d02075c007167903a60038ae481c7001c0bf40e1800e05da06ec00702c903660038a3e81ab001c59b40cd800e04da052c0071685020e0038ae6810340b404080a9203612540068e24810300347128ef1205624bc817805f010210a47414081892a406c43f87d9000e1f943c495350a32402c09b85670ad2127c2ec8d9516d229741ef92e327023d6412b8b910a7615042bb857b06a21b44144405f81e240ac817805f0db23f9202fc01b2d09016e0038cfc80ab089c982402f800e00ba024c05b1aba01547a280770092022202dc00706b23ce400682db015e2c649718513026e08c4983838480ab35740448049228e00f473180551e7211642528f2b02aa1b4c37f82ab1e12217462f8f3e80ab357404480a90093006c8594033800e0b9c15c82cb062100b611a9147087600f4044914700ee00cc16a802d00be0aac19b8b34805b30fc2088049005a117c2288dd48093430c0df8de6806700cc01ec00700a900ce019805f055500ce0019413085900b66e381d9216100ae003802a8017407c21088eb01660e74066959f03da079c0f083570a9e369c1c284ab0a2e1a2c0e840059ffe407c016902d0d1e012400588ef028a00e401982170e82122c80a80b300be00141ba8fe5132a0aac7aa4033809207b49d1402d8a0a14740168fff203e002e94d800b1aad00b628e82cf203d002e475839d06ae4f0421040078066002c01e80072a69002e016803d000e002c04080a92332330402d8488810301dc00382db056e0b8401e800b0c86348c0e98cf5187e005c0448f1f05a20b8c16283e501b21f741d687fd00fa0c52034c2810102057201ec7cb000e) (q (ReplayFast.packedGroup 6 0x3944602808e804f092c0078137028a049c0888165032205ec35c876d004e2db2010c3bd0046004c1519495024600b40668569260e008401880430586027c04980f300c2372cad0402d856200b480d802b01a20b0c04f80930052019402a8444805b0a8c044813900ca0b0c5d7845b1c45008e057812301320b841f280150246026495f802d080a01cc022802304960eec9858a6104f604f40ab40458026048c9d8809900634afc143402d877a04741a783d1003d0096073834a803f0d2c613877d038631c200bc2db1c5216bc1a582bd0d0a07141b482f08027537c00f400f802e005411c8119005a13440188acf001e2764a028a291586177c03e841b08d21444430883e801f28a4561800f002608e408c801515a2011452c83c7004a00c456783e31572000c1ea4045802a04ac016816f1d8900c65618239005a28a403e853f159200c43db87bb108e21844218541158608e408c800f09a20054095802d1252276420d93e908ca143c24c80bd018a030421984e50fe611ac6108cf48063088403e93e0805b2b0c00a8ad1001e004c095802d159e054c08c876f006201143478393069e0f0c1e89373004900c601889d90836005411c811909a204ac0168acf02a623344118849093a02f403481f1044e2b2c5a58025118a14fc56440458062276400a8ad1023204ac0a9876f2a461cc456583c32ac629640ac8a28805b00c44ec8119002a2b443b782390d2a2b0c2ef84d3025600b41dc874d0e9e343a018ca290a822b3c01883770472088408c801515a21dbc29d8ac31592177c03e916280631504567823902a628a408c8ac30bbe0f8c55c800f00260f54012801515a2046411c812b078e29645fb8077224d00b6465889b119222d42ef84d30db5009655f8017801e4a04009400f84ee007ca26800f04ee007c00b80e9002a2b5c2f1944100f1003e13b8017001e00b4816861f002a0092007c01504ee007c2028387001e020c11d8abd145a0f8c055400f84ee016c0188017001e045c02980c31429003e13b801f080a0e1c02d803106ee0054024800f0d2a06840ac8044801f00c44ec805f04ee003a02fc01500920374415853b021900c636985e50061016e13b9441003d01263b8876d0105011652b8245044221c2019c003069d00c656b85e1011500b606e807b022d009611d807b1459004e00a8a8b030e003e00b807080170b8c9f64005a74e002c2d58181000a0aac0088080801702a437f800d00160c5c2d8812d02aa016c13b93a7228e347403b80050b560d646f38b39001e0b8c072400f809205240cb8f86801702a402540058b56001409f921b228a004c0ba914700ee0d2c00681630b92002cafd811b1c522902002c0a90b5605d409f8163228e01dc1a5834f000a002e00682da800b01dc2e483ab088a046c0a68a4080070014001800b26620f6c216800f23e9002e00f842900160aac0028003006602dc019800b0852007c15a802d00ba002c214801f056a00b42b4800500064e8c0198045004a0f4c15580890b9201dc8a385d702a605cc1f7806b00be389c2a180d701f20be49ac803105b61acc05e8095010a01fc53095f2810b09ecae58b0880ff092c02281ad03aa1f143e087c9116a11d4466807f014a2d14985904480ff01fc04240959b5a476c1064085ab0e025451c407f832657ca02fc005000605a4b3781768067002c214801f056a00b415585c9000a00cc13a8909007605c42a0808501764c6405980b1066e02b40668b35097900ee0018b7507e60f042a140338852007c00582ab006624248dc4033803e10a400582ab04be091c002815302de092c2a08032801710a4091803a800b0014290800a800b0014214805f0015006681680150169001603b8005042e006403f4005824640b400a80a1000a02d6045861f01550286091802d0ad2451c2af83eb203d01fe2148123002a01dc10b80ab000a02840bc400580ee451c80880051dd501e60e68a5f15d201fc061405d819a14fca7d923b03b618fc70180b52a3217dc064402f805e12fc025402f811212fc00a8079031a133426783591afa4c1caf5853f0a76091c07080e300a600bc3b688d10836017206ac2c50269034e16a8319066e003406a80d324760a9c00083d1003e4bb41d0832f041a1624b2640d387a2034a06ac2a705aa003419b8001002a14144b194fd0d1647fc2968029011206ac090852725da060cac040d3802a06440a18111026e049c0b2853b0a46324c09d84df28722072061c4d101dd01a6b4c8238803f007c08f806917120872034c11f00fe01a200fc0eb0a82047c06180db0bc60054055861f043a1dbc07580110d8e040458a80d9003e29a40638f1b0c060f1c3d18ac3160e211c162849b08d614fc27b401f802a047c06180db0bc602ac58b861f043a1dbc07580110d8e040458a80d901aa1df4113801f01a622944668cb10caa2b0c3a7862301f21cac283853f16c637ba069c21d0d8e005406980aa81b7030c06c80eb01aa004400a8133043a02ac363861f024a194c53488a501a71ea4411810f0226123410080db24ca2b0c0698b1a826703ac06a841b002200542a0817d2059049606c80ef8c3e0792075c01f0265035600f80c3023e036406a825481b31334268821c81ab030c00a811f1b8e02a46fc8df70c3e178c05540c3823e0424045807f01aa) (ReplayFast.packedGroup 6 0x12402a86af041a00dc1de8188801301cc008801705460f3c004800d064200d4044801f007e0424010810708ae00ca00fc00d05c20f44535800f296a0c841c4803506ee009c00cc0470199005e0788011806a004416180650012022401184530061004600882a300560b82008c099055a018c15880110ace10ea008c2db055a00d400781510b5e0d3c1e8834b002e1a14026400f801e004401a400f80320e4c1ca800f0052007a007c01f000a009402d803b001e00e201dc53f0371009600f800502460aac01d84d51aae000c2a0853f00ee0094029403b82460f9400285410a7e06e46ab8053007601dc012405b8246007e00f82b501320b8200fc3d1056a016c03182a1077a047400f404d80aa0c94026405b855a004a02cd69d2ce500b6171802c804f0b8c013400f80ba003a02bc2e300ad015604e800e80a70b8c207405185c62aca026c2e316f5012eb1d800e800f001c78240499f72003a023d307001d0116294800e8087001c8f74041800e34ca01fc00719e500f6003915e8073001c2084037800e480201ac0071de100ce0038e0c8063001c7954023800e3c82010c0071e7100760038d5c802b001c85940099e82001e0098003001200840038297069500260048021002a37e2004c003001201dc00e801880130024003834d0002008c017c2a500570b6c1e884ee8047008c00c401d803a005423091268047001c1a68001003a00242309644803b005400490d0802b000c010801d0046122c6ef8277004200240208c81002a0074011802f007e01dc1c9833f1b7600ac01987d10a0a00c41c780070cb24684aaf80670b7e1f6c3c687df104237dc0369157079500ce24580211bbe033425380fe806300846a2402b8046007424880211bcd008e00e80210012371a00ec009006200cc03b801d086a008c00c401d803a00aa019c02f002900c60158015006200bc03b8491222500be003802e806300ac23080890425008e01180fc80570054003802b00ee00be000834c80570024867800904ee00840208c810fb61e3400a802b055e1f743fe802f05b200c498c838f000e0d34019864900b200fc858836300de174c08a80d5089a021c113829e806700247ff40319fd6016484593c10b0900be00482770042012c07690c306c6042c065402b8002005617080150056125c00484911ca2591415280cd07a24c1c143402b802a0cfc13b80210012010464087d9025e00ac869800700120bd466a8399005e0a9427782da805f0024b22402b802a00247528e05054a123c16d8b6f1d390056010800906ba005400ec461003100562eb8009071e00840c78e31200e0422004c021001237e40048015004200146fb4015801a00241c780810c9229ac07a81090042031c6944009801a00140049127001240b400a8103258a006c87940159cb200261708005071e002400a8e57020652d4094861f02110056002902a8013002419f8277006a08f43ed878d07260e3c01080810c9252d405281092bc2040c2f38e4d127e02242ed80be8013001401082af05b60f449f682e304ee00d411e87db0f1a1f743fe808100b25a9c0818e451dfe0412003c013000e00341708007000a00843f44007800e09dc0094007802600241c4802f0a524ea400382e1002a0a949838335187e0e4c199802102e60cbc098801d23fa0a9c0e480cd0056406c04890c301122f6c4bd4015802600bc2948021005e595c9d482b5066a16bc157825b0666001c170931905b238a404e832d1a02106400c8021056a0e3c00a896312020132017c013003200241c9838f07120ccc19a8319005e00c42eb802d29f900c60108363035500be0048335000e0c641c4838f072600841998041005e00841b192d51e1a36fc20b802d0c9200da017c00907260e3c1c483190bae04b4016804b0ad2159c010831900120e241c78393005a012c00382e105b2052c61e83b501be355a016c137024e051404d8903028100a603b80328013004c01082b500ee00cc003c0030672001c00080090033022400c40098042002413b8c01007a033a004c029005a00bc004803c805f00bc025400987b600e4014802d001200bc003841b05aa0112017c0211aae307c04b40098052001c01683ef05aa00e461f831900420f441f2802f006202e442e800880630084025804104821f7c44580bd054e00c4010825908ee149c07b866927ea05ca01cc01307ce0f6c1e880430a0a53f44b1814f0d1613fc0d98039275234e4869853f0305010e003804307fa3ffc022c17707b60f940a1854101a5010e01790c28063059408881911926207c3e4811104965652017c3db099a133c084402d804216bc15a8187005a00846df92d50c9251e2016d0211c9638f419381c4805300841558012800f0cc4010800704ee300401e901e800f001c0148089014d00a6010835d2c8e30fc027841b031e118422f8029019a15a49979645095612a401e8147105200c2014ce5106d6040c3644007800e02240c740078042013c003818f0052430c2b4932f01f612ac01e814705560b6cb37803080530084051802f2bf60a1a011c4a701990086001802300260a8c010802d019a4e0415893070af2388c0498029013e015461e402d8042011c0118a5d00260a8c09182b107be54749c08051011a15e411f87d90fca003416d8e230f1e454c01582e3158e))) (q (ReplayFast.packedGroup 3 0x10ea004c00700ee00341c48321000e0a9400785d7006a0224004834d063200b400c400980120004006c00900170d3c007834b06420f9406980348013001c03b800705c20014017800f000e002417083d105b600140278181055615dc2b4834b001e001c09681730096015c1b380508013048c003c007056a0e3c01a80890012010c01f800d00b20422004c007006a022400480150039002600d8007055e00d404480ff007a3bfc0204007801200d40449387000e0cfc94983bd05b2554403a82be800f00249c38007013210ea003c09926620ab40049387006a022400782e105b605441e8856718aa4cbc77f800b000e) (q (ReplayFast.packedGroup 1 0xc00380770012003c0038173000a175c190800d00160aa415283890842022401c8001069a0c640168045008e57d4197400b801600360048007000a) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35684 : (runProg 6 (evenMask 217) (s35684,get4 s35684 0) p35684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h76 h82 h86 h88 h90 h100 h102 h108 h110 h112 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R Z7528 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z4867 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1655,(R Z6162 u118 118),Z1655,Z1655⟩,⟨(R Z2698 u100 100),(R Z6883 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z161,Z3765,Z7675,Z161⟩,⟨Z975,Z5185,Z975,Z975⟩,⟨(R Z1922 u102 102),Z6438,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R Z7089 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z359,(R Z4100 u76 76),(R (R Z7804 u46 46) u110 110),Z359⟩,⟨(R Z1177 u88 88),Z5635,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2134,Z6670,Z2134,Z2134⟩,⟨Z3119,(R Z7227 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z530 15),Z4648,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5963 u82 82),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u113 Z2530 113),Z6790,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7373 u46 46) u110 110),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3602,(R Z7551 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R Z4930 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1758,(R Z6210 u82 82),Z1758,Z1758⟩,⟨(R Z2775 u22 22),(R Z6951 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R Z7716 u118 118),(R u1 Z201 1)⟩,⟨Z995,(R Z5265 u32 32),Z995,Z995⟩,⟨Z1978,Z6510,Z1978,Z1978⟩,⟨(R u90 Z3001 90),Z7131,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z394,(R Z4214 u100 100),(R (R (R Z7838 u46 46) u110 110) u118 118),Z394⟩,⟨(R Z1260 u26 26),(R (R Z5716 u32 32) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2182,Z6719,Z2182,Z2182⟩,⟨Z3182,(R (R (R Z7253 u46 46) u82 82) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R Z589 u44 44),(R Z4738 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1465,(R (R Z6013 u46 46) u110 110),Z1465,Z1465⟩,⟨(R u49 Z2548 49),(R (R Z6814 u46 46) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R Z7405 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R Z7595 u118 118),(R u1 Z45 1)⟩,⟨(R Z887 u22 22),(R (R Z5010 u32 32) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1808,Z6310,Z1808,Z1808⟩,⟨Z2855,Z6998,Z2855,Z2855⟩⟩,⟨⟨(R u38 Z251 38),Z3868,Z7748,(R u38 Z251 38)⟩,⟨(R Z1046 u22 22),Z5447,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z2031 38),Z6566,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z3049 127),(R (R Z7159 u46 46) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4472 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1330 90),(R Z5750 u32 32),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6740,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R (R Z7287 u46 46) u82 82) u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4771,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,Z6058,Z1499,Z1499⟩,⟨Z2619,Z6840,Z2619,Z2619⟩,⟨Z3451,(R (R Z7470 u46 46) u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R (R Z7648 u46 46) u110 110),(R u65 Z116 65)⟩,⟨Z952,(R Z5116 u32 32),Z952,Z952⟩,⟨Z1834,(R Z6375 u88 88),Z1834,Z1834⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7046 u82 82),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3980,Z7776,(R u15 Z315 15)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5493,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2084,Z6618,Z2084,Z2084⟩,⟨(R Z3096 u44 44),(R (R (R Z7198 u46 46) u82 82) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4548 u32 32),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1371,Z5879,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6762 u82 82) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7323,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4812,Z702,Z702⟩,⟨(R u86 Z1541 86),Z6107,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2665,Z6860,Z2665,Z2665⟩,⟨Z3495,(R Z7505 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R Z7532 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z743 79),Z4889,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6178 u82 82) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6897 u46 46) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z166,Z3774,(R Z7685 u118 118),Z166⟩,⟨Z979,Z5215,Z979,Z979⟩,⟨(R u38 Z1928 38),Z6454,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2956 113),(R Z7094 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z370,(R Z4120 u76 76),(R Z7815 u118 118),Z370⟩,⟨Z1188,(R Z5656 u32 32),Z1188,Z1188⟩,⟨Z2145,(R (R (R Z6694 u46 46) u110 110) u118 118),Z2145,Z2145⟩,⟨(R u63 Z3140 63),(R (R (R Z7234 u46 46) u82 82) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4684,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1422 90),Z5978,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2534 113),(R Z6795 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7380,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7556 u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z792 79),(R (R Z4955 u32 32) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1762 u100 100),(R Z6223 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2824 63),Z6961,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,(R (R Z7729 u46 46) u110 110),(R u1 Z213 1)⟩,⟨Z1016,(R Z5270 u100 100),Z1016,Z1016⟩,⟨Z2006,Z6534,Z2006,Z2006⟩,⟨(R u90 Z3007 90),(R (R Z7141 u46 46) u110 110),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4327 u32 32),(R (R Z7850 u46 46) u110 110),(R Z402 u88 88)⟩,⟨(R u90 Z1267 90),(R Z5730 u32 32),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2212 u44 44),(R (R Z6727 u46 46) u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3195,(R Z7258 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z619 15),(R Z4743 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,Z6019,Z1471,Z1471⟩,⟨(R u113 Z2569 113),Z6820,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,Z7416,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R (R Z7614 u46 46) u110 110),(R u65 Z66 65)⟩,⟨Z922,(R (R Z5020 u76 76) u100 100),Z922,Z922⟩,⟨(R Z1813 u100 100),Z6322,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2872,Z7008,Z2872,Z2872⟩⟩,⟨⟨Z275,Z3876,Z7753,Z275⟩,⟨(R u86 Z1053 86),(R Z5458 u32 32),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2037,Z6578,Z2037,Z2037⟩,⟨(R u127 Z3057 127),(R Z7170 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4504,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1337 90),(R Z5765 u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2316 u46 46),(R Z6746 u118 118),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3234 63),(R Z7291 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,Z4776,Z671,Z671⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z6070,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2624 113),Z6845,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R (R Z7483 u46 46) u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7653,(R u65 Z127 65)⟩,⟨Z962,(R (R Z5138 u32 32) u100 100),Z962,Z962⟩,⟨(R Z1844 u44 44),(R Z6391 u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2912,(R Z7054 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z4020,Z7781,(R u79 Z328 79)⟩,⟨Z1133,Z5508,Z1133,Z1133⟩,⟨Z2096,Z6631,Z2096,Z2096⟩,⟨(R u108 Z3105 108),(R (R Z7205 u82 82) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4564 u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1382,Z5903,Z1382,Z1382⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6769,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7339 u46 46) u110 110),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z709,(R (R Z4849 u32 32) u100 100),Z709,Z709⟩,⟨(R u86 Z1546 86),Z6122,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2670,Z6866,Z2670,Z2670⟩,⟨Z3501,(R (R Z7510 u88 88) u118 118),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7538 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4902,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6190 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6910 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3799,(R (R Z7693 u46 46) u110 110),(R Z188 u76 76)⟩,⟨Z983,Z5241,Z983,Z983⟩,⟨(R u38 Z1936 38),Z6467,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2966,Z7104,Z2966,Z2966⟩⟩,⟨⟨Z377,(R Z4152 u100 100),Z7822,Z377⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5662 u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6699 u46 46) u110 110),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3154 127),(R Z7239 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,Z4704,Z567,Z567⟩,⟨(R u90 Z1433 90),Z5986,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2540 113),(R Z6799 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7385,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R (R Z7564 u88 88) u118 118),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4981 u76 76) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1773,Z6255,Z1773,Z1773⟩,⟨(R u127 Z2837 127),Z6975,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R (R Z7737 u46 46) u110 110),(R u65 Z226 65)⟩,⟨(R Z1020 u82 82),(R Z5276 u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2013,Z6543,Z2013,Z2013⟩,⟨Z3012,(R (R Z7148 u46 46) u110 110),Z3012,Z3012⟩⟩,⟨⟨Z406,Z4360,Z406,Z406⟩,⟨(R u90 Z1315 90),(R Z5736 u32 32),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2219 108),(R Z6731 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3202 u46 46),(R Z7265 u82 82),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4748 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1482,Z6030,Z1482,Z1482⟩,⟨Z2594,(R Z6827 u118 118),Z2594,Z2594⟩,⟨Z3418,Z7447,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R (R Z7627 u46 46) u110 110),Z88⟩,⟨Z938,(R Z5063 u100 100),Z938,Z938⟩,⟨Z1819,(R Z6350 u88 88),Z1819,Z1819⟩,⟨Z2880,(R (R Z7018 u46 46) u110 110),Z2880,Z2880⟩⟩,⟨⟨(R u86 Z287 86),Z3880,(R (R (R Z7764 u46 46) u110 110) u118 118),(R u86 Z287 86)⟩,⟨Z1063,(R Z5463 u32 32),Z1063,Z1063⟩,⟨(R u38 Z2046 38),Z6590,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3068,(R Z7177 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z455,(R (R Z4516 u32 32) u100 100),Z455,Z455⟩,⟨Z1341,(R Z5776 u100 100),Z1341,Z1341⟩,⟨Z2339,(R (R Z6750 u82 82) u88 88),Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z7310 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z683,Z4781,Z683,Z683⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z6085 u46 46) u110 110),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2635 113),Z6849,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z7491 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3724,Z7660,Z139⟩,⟨Z966,(R Z5146 u32 32),Z966,Z966⟩,⟨(R u38 Z1880 38),Z6410,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2921 49),(R Z7068 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4044,(R (R Z7791 u46 46) u110 110),(R u79 Z340 79)⟩,⟨Z1142,(R Z5602 u32 32),Z1142,Z1142⟩,⟨Z2108,Z6643,Z2108,Z2108⟩,⟨(R u108 Z3109 108),(R (R (R (R Z7211 u46 46) u82 82) u88 88) u110 110),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4580 u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1390,Z5943,Z1390,Z1390⟩,⟨(R u49 Z2515 49),(R (R Z6775 u46 46) u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R (R Z7358 u46 46) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4854 u32 32),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6138,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2682,Z6871,Z2682,Z2682⟩,⟨Z3521,(R (R (R Z7518 u46 46) u88 88) u110 110),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7546 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R Z4924 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R Z6199 u82 82),Z1712,Z1712⟩,⟨(R Z2750 u118 118),(R Z6916 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3820,Z7702,(R (R Z192 u76 76) u100 100)⟩,⟨Z987,(R Z5260 u32 32),Z987,Z987⟩,⟨(R (R u38 Z1945 38) u46 46),Z6483,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R Z2990 u26 26),(R (R Z7124 u46 46) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z383,Z4180,(R Z7830 u118 118),Z383⟩,⟨Z1235,(R (R Z5711 u32 32) u100 100),Z1235,Z1235⟩,⟨Z2172,(R Z6710 u118 118),Z2172,Z2172⟩,⟨(R u127 Z3165 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,Z4732,Z579,Z579⟩,⟨Z1447,Z5995,Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R (R Z7394 u46 46) u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7571,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5005 u32 32) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1787,(R (R Z6279 u46 46) u110 110),Z1787,Z1787⟩,⟨(R u127 Z2847 127),Z6992,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3862,Z7741,(R u65 Z238 65)⟩,⟨Z1037,(R Z5432 u32 32),Z1037,Z1037⟩,⟨(R Z2027 u111 111),Z6558,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z3025 63),(R (R Z7154 u46 46) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4428 u32 32),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1321 90),(R Z5741 u32 32),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2241 u111 111),Z6736,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R (R Z7274 u46 46) u82 82) u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4753,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,Z6042,Z1494,Z1494⟩,⟨(R u49 Z2598 49),Z6832,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,Z7454,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,Z7633,(R u1 Z101 1)⟩,⟨Z948,(R Z5091 u32 32),Z948,Z948⟩,⟨Z1825,(R Z6363 u88 88),Z1825,Z1825⟩,⟨Z2885,(R (R (R Z7032 u46 46) u110 110) u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z302 15),Z3884,(R Z7768 u118 118),(R u15 Z302 15)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5481,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u112 Z2065 112),Z6598,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3086,(R (R (R Z7184 u46 46) u82 82) u110 110),Z3086,Z3086⟩⟩,⟨⟨Z472,(R Z4536 u32 32),Z472,Z472⟩,⟨Z1364,Z5823,Z1364,Z1364⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6756 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u127 Z3250 127),(R (R (R Z7316 u46 46) u88 88) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4803 u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1536,Z6091,Z1536,Z1536⟩,⟨Z2652,(R Z6854 u118 118),Z2652,Z2652⟩,⟨Z3488,(R (R Z7499 u88 88) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z150,Z3739,(R (R Z7669 u46 46) u110 110),Z150⟩,⟨Z971,Z5170,Z971,Z971⟩,⟨Z1917,Z6423,Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R Z7083 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4080 u32 32) u76 76),Z7795,(R u79 Z346 79)⟩,⟨Z1167,(R Z5611 u100 100),Z1167,Z1167⟩,⟨Z2115,Z6662,Z2115,Z2115⟩,⟨(R u108 Z3114 108),(R Z7218 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z517 15),Z4628,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1402,Z5957,Z1402,Z1402⟩,⟨(R u113 Z2526 113),(R Z6779 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),Z7364,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4860 u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6154 u46 46) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2691,(R (R (R Z6879 u46 46) u110 110) u118 118),Z2691,Z2691⟩,⟨Z3545,(R Z7523 u88 88),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R (R Z7529 u88 88) u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z735 15),Z4880,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),(R Z6163 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2699 u100 100),(R Z6884 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z162,Z3767,(R (R Z7682 u46 46) u110 110),Z162⟩,⟨Z976,(R Z5211 u32 32),Z976,Z976⟩,⟨Z1923,(R Z6442 u118 118),Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R (R (R Z7091 u46 46) u88 88) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z365,(R Z4104 u76 76),(R (R Z7812 u46 46) u110 110),Z365⟩,⟨(R Z1179 u88 88),Z5636,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2135,(R (R Z6690 u46 46) u110 110),Z2135,Z2135⟩,⟨Z3124,(R Z7228 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4656,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1416 u26 26) u32 32),Z5967,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u113 Z2531 113),(R Z6791 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z7374,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R (R (R Z7553 u46 46) u88 88) u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4931 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z6218 u46 46) u82 82) u110 110),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2806,(R Z6952 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R (R Z7719 u46 46) u110 110),(R u1 Z206 1)⟩,⟨Z1004,(R Z5266 u32 32),Z1004,Z1004⟩,⟨Z2001,(R (R Z6517 u46 46) u110 110),Z2001,Z2001⟩,⟨Z3002,(R (R Z7133 u46 46) u110 110),Z3002,Z3002⟩⟩,⟨⟨Z397,Z4248,(R (R Z7839 u46 46) u110 110),Z397⟩,⟨(R u90 Z1262 90),(R Z5725 u32 32),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2187 u110 110),Z6721,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3186,(R Z7254 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R Z590 u44 44),(R Z4739 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1466,(R (R Z6014 u46 46) u110 110),Z1466,Z1466⟩,⟨(R u49 Z2549 49),(R Z6816 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,(R Z7408 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R (R Z7601 u46 46) u110 110),(R u65 Z62 65)⟩,⟨(R Z888 u26 26),(R (R Z5011 u32 32) u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1809,Z6311,Z1809,Z1809⟩,⟨Z2859,(R Z6999 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u38 Z256 38),Z3873,(R (R Z7750 u46 46) u110 110),(R u38 Z256 38)⟩,⟨(R Z1048 u22 22),(R (R Z5454 u32 32) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z2033 38),Z6570,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3050 127),(R (R Z7167 u46 46) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4476 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),(R Z5751 u32 32),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6741,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R (R (R Z7288 u46 46) u82 82) u110 110) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4772,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z6841,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,Z7471,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,Z7649,(R u65 Z117 65)⟩,⟨Z953,Z5124,Z953,Z953⟩,⟨Z1837,(R Z6378 u88 88),Z1837,Z1837⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R (R Z7049 u46 46) u82 82) u110 110),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4006 u32 32),(R (R Z7778 u46 46) u110 110),(R u15 Z317 15)⟩,⟨Z1129,Z5496,Z1129,Z1129⟩,⟨Z2086,(R Z6622 u118 118),Z2086,Z2086⟩,⟨(R Z3097 u44 44),(R (R Z7202 u82 82) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4550 u32 32),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1375,Z5883,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6763 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7325,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,(R Z4827 u32 32),Z703,Z703⟩,⟨Z1542,Z6110,Z1542,Z1542⟩,⟨Z2666,(R Z6861 u118 118),Z2666,Z2666⟩,⟨Z3496,(R Z7506 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R (R (R Z7535 u46 46) u88 88) u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z4891,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6182 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6907 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z167,Z3787,Z7688,Z167⟩,⟨Z980,Z5221,Z980,Z980⟩,⟨(R u38 Z1930 38),Z6458,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2958 113),Z7097,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z372,Z4132,(R (R Z7819 u46 46) u110 110),Z372⟩,⟨Z1189,(R Z5657 u32 32),Z1189,Z1189⟩,⟨Z2146,(R (R (R Z6695 u46 46) u110 110) u118 118),Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R Z7235 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4688,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1424 90),Z5979,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2535 113),(R Z6796 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R Z7381 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R (R (R Z7561 u46 46) u88 88) u110 110),(R u65 Z32 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4963 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1763 u102 102),(R (R Z6226 u82 82) u118 118),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2826 63),Z6970,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z218,Z3847,(R Z7730 u118 118),Z218⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5272 u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2007,Z6535,Z2007,Z2007⟩,⟨(R u90 Z3009 90),Z7142,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4328 u32 32),(R (R (R Z7851 u46 46) u110 110) u118 118),(R Z403 u88 88)⟩,⟨(R u90 Z1268 90),(R Z5731 u32 32),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2214 u44 44),Z6728,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3198 u46 46),(R (R (R Z7261 u46 46) u82 82) u110 110),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4744 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1478,(R Z6022 u118 118),Z1478,Z1478⟩,⟨(R u113 Z2570 113),Z6822,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,(R (R Z7419 u46 46) u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,Z7615,(R u65 Z68 65)⟩,⟨Z934,(R Z5033 u76 76),Z934,Z934⟩,⟨(R Z1814 u100 100),Z6326,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2874,Z7009,Z2874,Z2874⟩⟩,⟨⟨(R u86 Z276 86),Z3877,(R (R Z7755 u46 46) u110 110),(R u86 Z276 86)⟩,⟨(R u86 Z1057 86),(R Z5459 u32 32),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2040,Z6579,Z2040,Z2040⟩,⟨(R u127 Z3061 127),(R Z7172 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5766 u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2318 u46 46),Z6747,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3236 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z676,Z4777,Z676,Z676⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),Z6074,(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2632 113),(R Z6846 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R (R (R Z7484 u46 46) u110 110) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7656 u46 46) u110 110),(R u65 Z128 65)⟩,⟨Z963,(R Z5140 u32 32),Z963,Z963⟩,⟨Z1871,(R (R Z6395 u88 88) u118 118),Z1871,Z1871⟩,⟨(R u49 Z2914 49),Z7058,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R (R Z7783 u46 46) u110 110),(R u79 Z331 79)⟩,⟨Z1135,(R Z5587 u32 32),Z1135,Z1135⟩,⟨Z2104,(R (R Z6639 u46 46) u110 110),Z2104,Z2104⟩,⟨Z3106,(R (R Z7206 u82 82) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z502 90),(R Z4568 u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1387,Z5907,Z1387,Z1387⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),Z6770,(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,⟨Z3264,Z7340,Z3264,Z3264⟩⟩,⟨⟨Z711,(R Z4851 u32 32),Z711,Z711⟩,⟨Z1553,Z6126,Z1553,Z1553⟩,⟨Z2671,(R Z6867 u118 118),Z2671,Z2671⟩,⟨Z3505,(R Z7512 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7539 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R Z4904 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6194 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6911 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3800,Z7694,(R (R Z189 u76 76) u100 100)⟩,⟨Z984,(R Z5247 u32 32),Z984,Z984⟩,⟨(R u38 Z1937 38),Z6470,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2968,Z7111,Z2968,Z2968⟩⟩,⟨⟨Z378,Z4160,(R (R Z7827 u46 46) u110 110),Z378⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5669 u100 100),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u108 Z2164 108),(R Z6702 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3162 127),(R Z7240 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z573,Z4708,Z573,Z573⟩,⟨(R u90 Z1435 90),Z5990,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2541,(R Z6800 u88 88),Z2541,Z2541⟩,⟨Z3325,(R Z7386 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7565 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4991 u32 32) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1774,Z6259,Z1774,Z1774⟩,⟨(R u127 Z2840 127),(R (R Z6978 u46 46) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,Z7738,(R u65 Z227 65)⟩,⟨(R Z1021 u88 88),Z5289,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2015,Z6546,Z2015,Z2015⟩,⟨Z3018,(R Z7150 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),Z4364,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),(R Z5737 u32 32),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2223 108),Z6733,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3203 u46 46),(R (R (R Z7268 u46 46) u82 82) u110 110),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4749 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,Z6031,Z1490,Z1490⟩,⟨(R u49 Z2595 49),Z6828,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3420,(R (R Z7449 u46 46) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R (R (R Z7628 u46 46) u110 110) u118 118),(R u1 Z89 1)⟩,⟨Z939,Z5065,Z939,Z939⟩,⟨Z1821,(R Z6354 u88 88),Z1821,Z1821⟩,⟨Z2882,(R Z7020 u118 118),Z2882,Z2882⟩⟩,⟨⟨(R u86 Z290 86),Z3881,(R (R Z7765 u46 46) u110 110),(R u86 Z290 86)⟩,⟨Z1075,(R Z5465 u100 100),Z1075,Z1075⟩,⟨Z2049,Z6591,Z2049,Z2049⟩,⟨Z3071,(R Z7178 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z459,(R Z4524 u32 32),Z459,Z459⟩,⟨Z1343,(R Z5786 u100 100),Z1343,Z1343⟩,⟨Z2340,(R Z6752 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3247 63),(R Z7311 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,Z4782,Z688,Z688⟩,⟨(R u90 Z1532 90),(R (R Z6086 u46 46) u110 110),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2636 113),Z6850,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z7495 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R (R Z7663 u46 46) u110 110),Z141⟩,⟨Z967,(R Z5147 u32 32),Z967,Z967⟩,⟨(R u38 Z1881 38),Z6414,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u49 Z2926 49),Z7072,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4048,(R (R (R Z7792 u46 46) u110 110) u118 118),(R u79 Z341 79)⟩,⟨Z1148,(R Z5605 u32 32),Z1148,Z1148⟩,⟨Z2109,Z6650,Z2109,Z2109⟩,⟨(R u108 Z3111 108),(R (R Z7212 u82 82) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4584 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1392,Z5951,Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z6776,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z7359,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4856 u32 32),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6142,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2684,(R Z6872 u118 118),Z2684,Z2684⟩,⟨Z3524,(R Z7519 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R (R Z7548 u46 46) u88 88) u110 110),(R u65 Z24 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4925 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u38 Z1723 38),(R Z6202 u82 82),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u38 Z2756 38),(R (R Z6928 u46 46) u110 110),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3823,(R (R Z7708 u46 46) u110 110),(R (R Z193 u76 76) u100 100)⟩,⟨Z988,(R Z5261 u32 32),Z988,Z988⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6486 u118 118),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2992,Z7128,Z2992,Z2992⟩⟩,⟨⟨Z386,Z4184,Z7831,Z386⟩,⟨Z1248,(R (R Z5712 u32 32) u100 100),Z1248,Z1248⟩,⟨(R u108 Z2176 108),Z6713,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3166 127),(R Z7248 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z586,(R Z4733 u76 76),Z586,Z586⟩,⟨Z1452,Z5998,Z1452,Z1452⟩,⟨(R u49 Z2545 49),(R Z6805 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z7398 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7590,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5006 u32 32) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1788,Z6283,Z1788,Z1788⟩,⟨(R u127 Z2849 127),Z6993,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R (R Z7744 u46 46) u110 110),(R u65 Z239 65)⟩,⟨Z1038,Z5436,Z1038,Z1038⟩,⟨(R Z2028 u111 111),Z6559,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 Z3035 63),Z7155,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4432 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1324 90),(R Z5742 u32 32),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6737,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R Z3225 u118 118),(R Z7275 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4757 u32 32),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R Z6046 u88 88),Z1495,Z1495⟩,⟨(R u49 Z2607 49),(R (R Z6835 u46 46) u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3436,(R (R Z7457 u46 46) u110 110),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7643,(R u1 Z104 1)⟩,⟨Z949,Z5095,Z949,Z949⟩,⟨Z1828,(R Z6366 u88 88),Z1828,Z1828⟩,⟨Z2891,(R (R Z7033 u46 46) u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z308 15),Z3885,Z7769,(R u15 Z308 15)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5486,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u112 Z2076 112),Z6606,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3092 u44 44),(R Z7185 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4542 u32 32),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1366,Z5835,Z1366,Z1366⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6757 u82 82),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 Z3252 127),(R Z7317 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4807,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z6094 u118 118),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2655,Z6855,Z2655,Z2655⟩,⟨Z3489,(R Z7502 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3741,Z7670,Z158⟩,⟨Z972,Z5178,Z972,Z972⟩,⟨(R Z1918 u102 102),Z6426,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R Z7085 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,(R (R Z4084 u76 76) u100 100),(R Z7796 u118 118),Z349⟩,⟨Z1168,(R Z5614 u100 100),Z1168,Z1168⟩,⟨Z2130,Z6663,Z2130,Z2130⟩,⟨Z3115,(R Z7219 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z518 15),Z4632,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,Z5958,Z1403,Z1403⟩,⟨(R u113 Z2527 113),Z6784,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R (R Z7366 u46 46) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4861 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1644,(R (R Z6155 u46 46) u110 110),Z1644,Z1644⟩,⟨(R Z2694 u100 100),(R (R Z6880 u46 46) u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3546,(R Z7524 u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R Z7530 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z4881,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),Z6166,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6891,Z2700,Z2700⟩⟩,⟨⟨Z164,Z3771,(R (R (R Z7683 u46 46) u110 110) u118 118),Z164⟩,⟨Z977,(R Z5212 u100 100),Z977,Z977⟩,⟨(R u38 Z1925 38),Z6446,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2953 113),(R Z7092 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,(R Z4112 u76 76),(R (R (R Z7813 u46 46) u110 110) u118 118),Z366⟩,⟨(R Z1180 u88 88),Z5640,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2136,(R (R Z6691 u46 46) u110 110),Z2136,Z2136⟩,⟨(R u63 Z3127 63),(R Z7229 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4668,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5970,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u113 Z2532 113),Z6792,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7375 u118 118),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z7554 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),(R Z4932 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z6219 u46 46) u82 82) u110 110),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z6955 u46 46) u88 88) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3831,(R (R Z7727 u46 46) u110 110),(R u1 Z207 1)⟩,⟨Z1005,(R Z5267 u32 32),Z1005,Z1005⟩,⟨Z2002,(R (R Z6518 u46 46) u110 110),Z2002,Z2002⟩,⟨(R u90 Z3004 90),Z7134,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4324,(R Z7840 u118 118),(R Z400 u88 88)⟩,⟨(R u90 Z1264 90),(R Z5726 u32 32),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,Z6722,Z2189,Z2189⟩,⟨Z3188,(R (R Z7255 u82 82) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4740 u32 32) u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1469,(R (R Z6015 u46 46) u110 110),Z1469,Z1469⟩,⟨(R u49 Z2550 49),Z6817,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R (R Z7409 u88 88) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R Z7603 u118 118),(R u65 Z63 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5014 u76 76) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1810,Z6314,Z1810,Z1810⟩,⟨Z2860,(R (R Z7005 u46 46) u110 110),Z2860,Z2860⟩⟩,⟨⟨(R u38 Z260 38),Z3874,Z7751,(R u38 Z260 38)⟩,⟨(R u86 Z1051 86),(R Z5456 u32 32),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z2034 38),Z6574,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3051 127),(R (R (R Z7168 u46 46) u110 110) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4484,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5752 u32 32),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2295,(R (R Z6744 u46 46) u110 110),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R (R (R Z7289 u46 46) u82 82) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4773 u32 32),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,Z6066,Z1510,Z1510⟩,⟨(R u113 Z2622 113),Z6842,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3454,(R Z7472 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R Z7650 u118 118),(R u65 Z118 65)⟩,⟨Z960,Z5125,Z960,Z960⟩,⟨(R Z1840 u44 44),(R (R (R Z6386 u46 46) u88 88) u110 110),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2910 u88 88),(R Z7050 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4008 u32 32),Z7779,(R u15 Z318 15)⟩,⟨Z1130,Z5506,Z1130,Z1130⟩,⟨Z2087,Z6626,Z2087,Z2087⟩,⟨Z3099,(R (R Z7203 u82 82) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u90 Z491 90),(R Z4552 u32 32),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1376,Z5895,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6765 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z7329,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z705,Z4835,Z705,Z705⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6114 u88 88),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2667,Z6863,Z2667,Z2667⟩,⟨Z3498,(R (R (R Z7508 u46 46) u88 88) u110 110),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R Z7536 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z745 79),Z4893,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6183 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6908 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z173,Z3793,Z7689,Z173⟩,⟨Z981,(R Z5236 u32 32),Z981,Z981⟩,⟨(R u38 Z1931 38),Z6459,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2961,Z7100,Z2961,Z2961⟩⟩,⟨⟨Z375,Z4140,Z7820,Z375⟩,⟨Z1192,(R Z5660 u32 32),Z1192,Z1192⟩,⟨Z2156,(R (R Z6697 u46 46) u110 110),Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4692,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1425,Z5982,Z1425,Z1425⟩,⟨(R u113 Z2536 113),(R Z6797 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,Z7382,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R (R (R (R Z7562 u46 46) u88 88) u110 110) u118 118),(R u65 Z34 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4965 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1765,(R (R Z6227 u82 82) u118 118),Z1765,Z1765⟩,⟨Z2829,Z6972,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z221 65),Z3848,Z7733,(R u65 Z221 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5274 u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2009,Z6539,Z2009,Z2009⟩,⟨(R u90 Z3010 90),(R Z7143 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4332 u100 100),(R Z7852 u118 118),(R Z404 u88 88)⟩,⟨(R u90 Z1271 90),(R Z5732 u32 32),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2217 108),(R Z6729 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3200 u46 46),(R Z7262 u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4745 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,(R Z6023 u118 118),Z1479,Z1479⟩,⟨(R u113 Z2575 113),(R (R Z6825 u46 46) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,Z7420,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,(R Z7616 u118 118),(R u65 Z70 65)⟩,⟨Z935,(R Z5054 u76 76),Z935,Z935⟩,⟨(R Z1815 u100 100),(R (R Z6334 u46 46) u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2875,(R (R Z7012 u46 46) u110 110),Z2875,Z2875⟩⟩,⟨⟨(R u86 Z281 86),Z3878,(R Z7757 u118 118),(R u86 Z281 86)⟩,⟨(R u86 Z1058 86),(R Z5461 u32 32),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z2042 38),(R (R Z6586 u46 46) u110 110),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3062 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4514 u32 32) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5771 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2319 u46 46),(R Z6748 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3237 63),(R Z7307 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z677,Z4778,Z677,Z677⟩,⟨(R u90 Z1527 90),Z6078,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2633 113),Z6847,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R (R Z7485 u46 46) u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,Z7657,(R u65 Z129 65)⟩,⟨Z964,(R Z5141 u32 32),Z964,Z964⟩,⟨(R u38 Z1873 38),(R Z6398 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2917 49),Z7061,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4032,Z7784,(R u79 Z334 79)⟩,⟨Z1136,(R (R Z5598 u32 32) u100 100),Z1136,Z1136⟩,⟨Z2105,Z6641,Z2105,Z2105⟩,⟨(R u108 Z3107 108),(R (R Z7207 u82 82) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z503,(R Z4572 u100 100),Z503,Z503⟩,⟨Z1388,Z5915,Z1388,Z1388⟩,⟨(R u49 Z2509 49),Z6771,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),Z7355,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z714,(R Z4852 u32 32),Z714,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6130,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,Z6868,Z2678,Z2678⟩,⟨Z3510,(R Z7515 u88 88),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R (R Z7542 u46 46) u88 88) u110 110),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z4906 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6195 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R (R (R Z6913 u46 46) u82 82) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3813,Z7698,(R Z190 u100 100)⟩,⟨Z985,(R Z5248 u100 100),Z985,Z985⟩,⟨(R u38 Z1940 38),(R (R Z6478 u46 46) u110 110),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2977,(R (R Z7114 u46 46) u110 110),Z2977,Z2977⟩⟩,⟨⟨Z379,Z4164,(R (R (R Z7828 u46 46) u110 110) u118 118),Z379⟩,⟨(R Z1205 u22 22),(R (R Z5709 u32 32) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2165 108),(R Z6703 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3163 127),(R Z7241 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z576,Z4724,Z576,Z576⟩,⟨Z1438,Z5991,Z1438,Z1438⟩,⟨(R u49 Z2542 49),(R (R (R Z6802 u46 46) u88 88) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3345,(R (R Z7392 u46 46) u110 110),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R (R Z7566 u88 88) u118 118),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5002 u32 32) u76 76) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1785,Z6267,Z1785,Z1785⟩,⟨(R u127 Z2841 127),(R Z6980 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7739 u118 118),(R u65 Z232 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5311,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2024 u111 111),(R (R Z6554 u46 46) u110 110),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 Z3023 63),Z7151,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4368,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1318 90),(R Z5738 u32 32),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2224 108),(R Z6734 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3210,(R Z7269 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),(R Z4750 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R Z6034 u82 82),Z1491,Z1491⟩,⟨(R u49 Z2596 49),Z6829,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3432,Z7450,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R (R Z7629 u46 46) u110 110),(R u1 Z91 1)⟩,⟨Z940,Z5067,Z940,Z940⟩,⟨Z1822,(R Z6358 u88 88),Z1822,Z1822⟩,⟨Z2883,(R (R Z7023 u46 46) u110 110),Z2883,Z2883⟩⟩,⟨⟨(R Z295 u102 102),Z3882,(R Z7766 u118 118),(R Z295 u102 102)⟩,⟨(R u86 Z1110 86),(R Z5470 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2055 u48 48),(R Z6594 u118 118),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3073,(R Z7180 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z460,(R Z4528 u32 32),Z460,Z460⟩,⟨Z1355,(R Z5787 u100 100),Z1355,Z1355⟩,⟨Z2341,(R Z6754 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R Z7313 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z692,Z4783,Z692,Z692⟩,⟨(R u90 Z1533 90),(R (R Z6087 u46 46) u110 110),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2645,(R (R Z6852 u46 46) u110 110),Z2645,Z2645⟩,⟨Z3465,(R (R (R Z7497 u46 46) u88 88) u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3735,(R Z7665 u118 118),Z146⟩,⟨Z969,(R Z5154 u100 100),Z969,Z969⟩,⟨Z1897,Z6418,Z1897,Z1897⟩,⟨(R u49 Z2927 49),Z7075,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4052 u76 76),(R (R Z7793 u46 46) u110 110),(R u79 Z343 79)⟩,⟨Z1154,(R Z5606 u32 32),Z1154,Z1154⟩,⟨Z2110,(R (R Z6658 u46 46) u110 110),Z2110,Z2110⟩,⟨Z3112,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3112,Z3112⟩⟩,⟨⟨Z512,(R Z4588 u100 100),Z512,Z512⟩,⟨Z1393,Z5954,Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R Z6777 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z7360 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4857 u32 32),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6143,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2686,Z6873,Z2686,Z2686⟩,⟨Z3536,(R (R Z7520 u88 88) u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7549 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4926 u32 32) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1724 38),(R Z6203 u82 82),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u38 Z2761 38),(R Z6947 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z194,Z3826,(R (R Z7714 u46 46) u110 110),Z194⟩,⟨Z989,(R Z5262 u32 32),Z989,Z989⟩,⟨(R (R u38 Z1950 38) u46 46),Z6490,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u90 Z2995 90),Z7129,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z390,Z4188,(R Z7832 u118 118),Z390⟩,⟨(R Z1256 u26 26),(R (R Z5714 u32 32) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2177 108),(R Z6714 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3175,(R Z7249 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z587 u44 44),(R Z4734 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1453,Z6006,Z1453,Z1453⟩,⟨(R u49 Z2546 49),Z6808,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7401 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,Z7591,(R u1 Z43 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5007 u32 32) u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1789,(R Z6294 u88 88),Z1789,Z1789⟩,⟨(R u127 Z2850 127),Z6994,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z3864,(R Z7746 u118 118),Z247⟩,⟨(R Z1044 u22 22),Z5442,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2029 u111 111),(R Z6562 u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3037 63),(R Z7156 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4452,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1326 90),(R Z5744 u32 32),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2271 108),Z6738,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3226 u110 110),(R (R Z7276 u82 82) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z656 79),Z4765,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,Z6050,Z1496,Z1496⟩,⟨(R u49 Z2609 49),Z6836,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,(R Z7459 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z113,Z3704,Z7644,Z113⟩,⟨Z950,Z5099,Z950,Z950⟩,⟨Z1830,(R Z6367 u88 88),Z1830,Z1830⟩,⟨Z2902,(R (R Z7039 u82 82) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R (R Z7772 u46 46) u110 110),(R u15 Z309 15)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5491,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6614 u46 46) u110 110),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z3094 u44 44),(R (R Z7186 u82 82) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4544 u32 32),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1369,Z5854,Z1369,Z1369⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R (R Z6760 u46 46) u82 82) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3253 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4810,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u90 Z1538 90),Z6098,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2656,Z6856,Z2656,Z2656⟩,⟨Z3491,(R Z7503 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3756,(R Z7671 u118 118),Z159⟩,⟨Z973,Z5180,Z973,Z973⟩,⟨(R Z1919 u102 102),(R (R Z6434 u46 46) u110 110),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7086 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R Z4092 u76 76),(R (R Z7799 u46 46) u110 110),Z353⟩,⟨Z1174,(R Z5615 u100 100),Z1174,Z1174⟩,⟨Z2131,(R Z6666 u118 118),Z2131,Z2131⟩,⟨(R u108 Z3116 108),(R Z7220 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4640,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,Z5959,Z1404,Z1404⟩,⟨(R u113 Z2528 113),Z6786,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7367,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4865 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1653 u88 88),Z6158,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2696 u100 100),(R Z6881 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3547,(R Z7525 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,(R Z7531 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),Z4882,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z6174 u82 82),Z1659,Z1659⟩,⟨(R u49 Z2701 49),Z6894,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z165,Z3773,(R (R Z7684 u46 46) u110 110),Z165⟩,⟨Z978,Z5214,Z978,Z978⟩,⟨(R u38 Z1927 38),Z6450,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2955 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z369,(R Z4116 u76 76),(R (R Z7814 u46 46) u110 110),Z369⟩,⟨Z1181,(R (R Z5653 u32 32) u100 100),Z1181,Z1181⟩,⟨Z2144,(R (R (R Z6693 u46 46) u110 110) u118 118),Z2144,Z2144⟩,⟨(R u63 Z3128 63),(R Z7231 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4676,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1421 90),(R Z5974 u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2533 113),(R Z6794 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R Z7379 u46 46) u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R Z7555 u88 88) u118 118),(R u65 Z30 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4936 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6222 u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z6957 u88 88) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3832,(R (R (R Z7728 u46 46) u110 110) u118 118),(R u1 Z211 1)⟩,⟨Z1006,(R Z5269 u100 100),Z1006,Z1006⟩,⟨Z2004,Z6522,Z2004,Z2004⟩,⟨(R u90 Z3006 90),Z7138,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z401,(R Z4326 u32 32),(R (R (R Z7849 u46 46) u110 110) u118 118),Z401⟩,⟨(R u90 Z1265 90),(R Z5729 u32 32),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2211 u44 44),Z6723,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3192,(R Z7256 u82 82),Z3192,Z3192⟩⟩,⟨⟨Z618,(R (R Z4741 u76 76) u100 100),Z618,Z618⟩,⟨Z1470,Z6018,Z1470,Z1470⟩,⟨(R u49 Z2551 49),Z6819,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,Z7413,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R (R Z7608 u46 46) u110 110),(R u65 Z65 65)⟩,⟨Z917,(R (R Z5019 u76 76) u100 100),Z917,Z917⟩,⟨(R Z1812 u100 100),Z6318,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2871,Z7006,Z2871,Z2871⟩⟩,⟨⟨(R u38 Z262 38),Z3875,(R Z7752 u118 118),(R u38 Z262 38)⟩,⟨(R u86 Z1052 86),(R Z5457 u32 32),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2036,Z6575,Z2036,Z2036⟩,⟨(R u127 Z3056 127),(R (R Z7169 u46 46) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5763 u100 100),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2313,Z6745,Z2313,Z2313⟩,⟨(R u63 Z3233 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R Z4774 u100 100),Z669,Z669⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z6067,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2623 113),(R (R Z6844 u46 46) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,Z7473,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7651,(R u65 Z126 65)⟩,⟨Z961,Z5136,Z961,Z961⟩,⟨(R Z1843 u44 44),(R Z6390 u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7051 u82 82) u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4012 u100 100),(R Z7780 u118 118),(R u15 Z320 15)⟩,⟨Z1132,Z5507,Z1132,Z1132⟩,⟨Z2095,Z6630,Z2095,Z2095⟩,⟨(R u108 Z3100 108),(R (R Z7204 u82 82) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z492,(R Z4560 u100 100),Z492,Z492⟩,⟨Z1381,(R Z5899 u88 88),Z1381,Z1381⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6767,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u127 Z3261 127),Z7333,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R Z4838 u32 32),Z708,Z708⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6118,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2669,(R (R Z6865 u46 46) u110 110),Z2669,Z2669⟩,⟨Z3500,(R Z7509 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z7537 u88 88) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4901,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6186 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6909 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z179,Z3794,Z7690,Z179⟩,⟨Z982,(R Z5237 u100 100),Z982,Z982⟩,⟨(R u38 Z1934 38),Z6466,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2965,(R (R Z7103 u46 46) u110 110),Z2965,Z2965⟩⟩,⟨⟨Z376,(R Z4148 u32 32),(R Z7821 u118 118),Z376⟩,⟨Z1201,(R Z5661 u32 32),Z1201,Z1201⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6698 u46 46) u110 110),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3153 127),(R Z7237 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4700,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1431 90),Z5983,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2537 113),(R Z6798 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,(R (R Z7384 u46 46) u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R (R (R Z7563 u46 46) u88 88) u110 110),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4980 u32 32) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1770,(R Z6230 u82 82),Z1770,Z1770⟩,⟨(R u127 Z2834 127),Z6973,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3849,Z7734,(R u65 Z225 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5275 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2010,Z6542,Z2010,Z2010⟩,⟨(R u90 Z3011 90),Z7144,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z405 u88 88),Z4340,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1287,(R Z5735 u32 32),Z1287,Z1287⟩,⟨(R u108 Z2218 108),Z6730,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3201 u46 46),(R (R Z7263 u82 82) u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4746 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,Z6026,Z1481,Z1481⟩,⟨(R (R Z2593 u82 82) u118 118),Z6826,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3417,Z7446,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3683,(R (R Z7619 u46 46) u110 110),(R Z87 u82 82)⟩,⟨Z936,(R Z5062 u32 32),Z936,Z936⟩,⟨Z1817,Z6346,Z1817,Z1817⟩,⟨Z2878,(R Z7014 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u86 Z285 86),Z3879,(R (R Z7763 u46 46) u110 110),(R u86 Z285 86)⟩,⟨(R u86 Z1059 86),(R Z5462 u32 32),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u38 Z2043 38),(R (R Z6587 u46 46) u110 110),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3063 127),(R Z7176 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4515 u32 32) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5773 u100 100),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2338,(R Z6749 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R Z7308 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z682,Z4779,Z682,Z682⟩,⟨(R u86 Z1528 86),Z6079,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2634 113),Z6848,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R Z7486 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7659,(R u65 Z130 65)⟩,⟨Z965,(R Z5145 u32 32),Z965,Z965⟩,⟨(R u38 Z1879 38),Z6406,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2920 49),(R Z7066 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4040,(R Z7785 u118 118),(R u79 Z335 79)⟩,⟨Z1141,(R Z5601 u32 32),Z1141,Z1141⟩,⟨Z2107,Z6642,Z2107,Z2107⟩,⟨Z3108,(R (R Z7208 u82 82) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u90 Z504 90),(R Z4578 u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1389,Z5931,Z1389,Z1389⟩,⟨(R u49 Z2511 49),Z6772,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),Z7356,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,(R Z4853 u32 32),Z718,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6134,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2680,(R (R Z6870 u46 46) u110 110),Z2680,Z2680⟩,⟨Z3517,(R Z7516 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R (R Z7544 u88 88) u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),(R (R Z4910 u32 32) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6198 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3814,(R (R Z7701 u46 46) u110 110),(R (R Z191 u76 76) u100 100)⟩,⟨Z986,(R (R Z5258 u32 32) u100 100),Z986,Z986⟩,⟨(R u38 Z1943 38),Z6482,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2989 u26 26),Z7115,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z380,Z4168,(R (R Z7829 u46 46) u110 110),Z380⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5710 u32 32) u100 100),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u108 Z2166 108),Z6706,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z7244 u46 46) u82 82) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z577,Z4728,Z577,Z577⟩,⟨(R Z1445 u76 76),Z5994,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2543 49),(R Z6803 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3347,(R (R (R Z7393 u46 46) u110 110) u118 118),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,Z7568,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5004 u32 32) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1786,(R (R Z6278 u46 46) u110 110),Z1786,Z1786⟩,⟨(R u127 Z2846 127),Z6981,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,Z7740,(R u65 Z237 65)⟩,⟨Z1023,Z5312,Z1023,Z1023⟩,⟨(R Z2025 u111 111),(R (R Z6555 u46 46) u110 110),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u63 Z3024 63),Z7152,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4426 u32 32),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),(R Z5740 u32 32),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2230,Z6735,Z2230,Z2230⟩,⟨Z3216,(R (R Z7270 u82 82) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),Z4751,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R Z6035 u82 82),Z1493,Z1493⟩,⟨(R u49 Z2597 49),Z6830,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3433,Z7452,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R Z7630 u118 118),(R u1 Z92 1)⟩,⟨Z941,Z5089,Z941,Z941⟩,⟨Z1824,(R Z6362 u88 88),Z1824,Z1824⟩,⟨Z2884,(R (R Z7031 u46 46) u110 110),Z2884,Z2884⟩⟩,⟨⟨Z300,Z3883,Z7767,Z300⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5471 u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u112 Z2064 112),(R Z6595 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,(R Z7181 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z470,(R Z4532 u32 32),Z470,Z470⟩,⟨Z1356,(R Z5788 u100 100),Z1356,Z1356⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6755 u82 82),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u127 Z3249 127),(R Z7314 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4802 u32 32),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u86 Z1535 86),Z6090,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2647,Z6853,Z2647,Z2647⟩,⟨Z3467,(R Z7498 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z148,Z3738,Z7667,Z148⟩,⟨Z970,Z5169,Z970,Z970⟩,⟨Z1911,Z6422,Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R (R Z7078 u46 46) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4076 u76 76),(R Z7794 u118 118),(R u79 Z344 79)⟩,⟨Z1155,(R Z5607 u32 32),Z1155,Z1155⟩,⟨Z2112,(R (R Z6659 u46 46) u110 110),Z2112,Z2112⟩,⟨(R u108 Z3113 108),(R (R Z7214 u82 82) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z513 15),Z4624,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,Z5955,Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z6778,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7363,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4858 u32 32),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6146,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2688,(R (R Z6878 u46 46) u110 110),Z2688,Z2688⟩,⟨Z3540,(R Z7522 u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R (R Z7550 u88 88) u118 118),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R (R Z4927 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1736,(R Z6207 u82 82),Z1736,Z1736⟩,⟨(R u38 Z2767 38),(R Z6949 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3828,Z7715,(R u1 Z200 1)⟩,⟨Z990,(R Z5263 u32 32),Z990,Z990⟩,⟨Z1977,Z6494,Z1977,Z1977⟩,⟨(R u90 Z2998 90),Z7130,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z392,(R Z4210 u32 32),(R (R Z7837 u46 46) u110 110),Z392⟩,⟨(R Z1259 u26 26),(R (R Z5715 u32 32) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2178 108),(R Z6717 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3177,(R Z7250 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z588 u44 44),(R Z4736 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1464,Z6007,Z1464,Z1464⟩,⟨(R u49 Z2547 49),Z6812,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3366,(R Z7402 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R (R Z7593 u46 46) u110 110),(R u1 Z44 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5009 u32 32) u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1791,Z6298,Z1791,Z1791⟩,⟨(R u127 Z2852 127),(R (R Z6997 u46 46) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z249,Z3866,Z7747,Z249⟩,⟨(R Z1045 u22 22),(R Z5443 u32 32),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2030,(R Z6563 u118 118),Z2030,Z2030⟩,⟨(R u127 Z3045 127),Z7157,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4468,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1327 90),(R Z5746 u32 32),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6739,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R (R Z7279 u46 46) u82 82) u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4769,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z6054,Z1497,Z1497⟩,⟨(R u49 Z2610 49),Z6839,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,Z7461,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,Z7645,(R u65 Z115 65)⟩,⟨Z951,Z5100,Z951,Z951⟩,⟨Z1831,(R Z6370 u88 88),Z1831,Z1831⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7043 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3942,(R Z7774 u118 118),(R u15 Z314 15)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5492,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2083,(R (R Z6615 u46 46) u110 110),Z2083,Z2083⟩,⟨(R Z3095 u44 44),(R Z7195 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4546 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1370,Z5856,Z1370,Z1370⟩,⟨(R Z2347 u111 111),(R Z6761 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3254 127),Z7322,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4811,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u90 Z1539 90),(R Z6102 u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2664,(R (R Z6859 u46 46) u110 110),Z2664,Z2664⟩,⟨Z3493,(R Z7504 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R (R Z7674 u46 46) u110 110),Z160⟩,⟨Z974,Z5182,Z974,Z974⟩,⟨(R Z1920 u102 102),(R (R Z6435 u46 46) u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),(R Z7088 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z356,(R Z4098 u76 76),(R Z7801 u118 118),Z356⟩,⟨(R Z1176 u88 88),(R Z5616 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2133,(R Z6667 u118 118),Z2133,Z2133⟩,⟨(R u108 Z3117 108),(R (R (R Z7223 u46 46) u82 82) u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z529 15),Z4644,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1414,(R Z5962 u82 82),Z1414,Z1414⟩,⟨(R u113 Z2529 113),(R (R Z6789 u46 46) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),Z7370,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4866 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1654 u88 88),Z6159,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2697 u100 100),Z6882,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3550,(R (R (R Z7527 u46 46) u88 88) u110 110),Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35684 ok35684)
