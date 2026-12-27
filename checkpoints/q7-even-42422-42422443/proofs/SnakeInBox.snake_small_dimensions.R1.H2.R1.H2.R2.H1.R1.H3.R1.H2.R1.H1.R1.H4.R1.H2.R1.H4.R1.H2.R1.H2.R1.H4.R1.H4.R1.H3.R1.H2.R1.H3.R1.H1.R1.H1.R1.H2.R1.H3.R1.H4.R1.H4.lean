import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s21252 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136352529055768) (lf 155655) (lf 155655)) (node (lf 819750800901554310) (lf 117653516222508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089990970752647314) (lf 7748542315054057996300) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1135043461982748852)) (node (node (lf 109960357789828) (lf 109964249595968) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987412517) (lf 981894675970031688) (lf 64324987412517) (lf 64324987412517)) (node (lf 16644776136) (lf 7969741127546529169444) (lf 16644776136) (lf 16644776136)) (lf 16980549869)) (node (node (lf 5570453523) (lf 9150485859658302554128) (lf 5570453523) (lf 5570453523)) (node (lf 1614019) (lf 909832139229970470) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8707664936990316838954) (lf 1925315) (lf 1925315)) (lf 3260709)) (node (node (lf 10537361549) (lf 918820090991181852) (lf 10537361549) (lf 10537361549)) (node (lf 14698520779) (lf 7969876220142187741192) (lf 14698520779) (lf 14698520779)) (node (lf 132507057873101) (lf 8707854113463434182744) (lf 132507057873101) (lf 132507057873101)) (lf 3162467))) (node (node (node (lf 1597587) (lf 981891931620196380) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 918829987132964910) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327403610133) (lf 7305649324896429572116) (lf 64327403610133) (lf 64327403610133)) (lf 16577781975)) (node (node (lf 7453250302387237781643) (lf 1135017068199903304) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 9150548943038434689100) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 801730900605157412) (lf 138003407790235) (lf 138003407790235)) (lf 2023615)) (node (node (lf 83418980840614172431630340) (lf 109955994976280) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8412634141899923931268) (lf 5460866824533992112136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 9002893911361545863218) (lf 16443613413) (lf 16443613413)) (lf 3326259)) (node (node (lf 188431) (lf 1080949679992602652) (lf 188431) (lf 188431)) (node (lf 5167947789) (lf 9002956938666584981512) (lf 5167947789) (lf 5167947789)) (lf 16175194343) (lf 3252619))) (node (node (node (lf 13221568645) (lf 810743601377476654) (lf 13221568645) (lf 13221568645)) (node (lf 1351139264859291684) (lf 981884780365381686) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 118211661586583) (lf 9002776801278559600660) (lf 118211661586583) (lf 118211661586583)) (lf 16712114393)) (node (node (lf 112709673787525) (lf 131954482479188) (lf 112709673787525) (lf 112709673787525)) (node (lf 32439015923739) (lf 860278797419986952) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 7969939285930133831716) (lf 6241820701) (lf 6241820701)) (lf 141304157634800)) (node (node (lf 963870385950048390) (lf 112155286831128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466154191170060422) (lf 7231790284410349322248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161895) (lf 8707809066472044118084) (lf 7584161895) (lf 7584161895)) (lf 3195205)) (node (node (lf 270365) (lf 1080949679992766492) (lf 270365) (lf 270365)) (node (lf 1062970472097464516) (lf 6125057699778824273932) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7852679251) (lf 107212047581200))) (node (node (node (lf 11208351879) (lf 107214598209590) (lf 11208351879) (lf 11208351879)) (node (lf 16107552912) (lf 1135019264605519936) (lf 16107552912) (lf 16107552912)) (node (lf 5973385289) (lf 7969939277134040809492) (lf 5973385289) (lf 5973385289)) (lf 9298289549712696230074)) (node (node (lf 1171591) (lf 7379400270195359711248) (lf 1171591) (lf 1171591)) (node (lf 16912908444) (lf 1098983322371915796) (lf 16912908444) (lf 16912908444)) (node (lf 1056861) (lf 7231889380094826070054) (lf 1056861) (lf 1056861)) (lf 3293461)) (node (node (lf 14698111123) (lf 1135019264605519896) (lf 14698111123) (lf 14698111123)) (node (lf 5973286921) (lf 8707601867903835865096) (lf 5973286921) (lf 5973286921)) (node (lf 16040943819) (lf 8117513259410799607882) (lf 16040943819) (lf 16040943819)) (lf 3293523)) (node (node (lf 1466531) (lf 112155286831148) (lf 1466531) (lf 1466531)) (node (lf 925769) (lf 8707610877302113878028) (lf 925769) (lf 925769)) (lf 66528306045013) (lf 107214061027352)))) (node (node (node (node (lf 1138821) (lf 783715955829489692) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 138546787287084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972369429) (lf 945832894541742092) (lf 48933972369429) (lf 48933972369429)) (lf 8121147479)) (node (node (lf 2885787659) (lf 119857706909760) (lf 2885787659) (lf 2885787659)) (node (lf 1482931) (lf 9150548940839411433544) (lf 1482931) (lf 1482931)) (node (lf 51133398278171) (lf 9002758795676143108132) (lf 51133398278171) (lf 51133398278171)) (lf 1056887)) (node (node (lf 14161191059) (lf 8855355968876922372112) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 105014501376038) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 8707755008982864412714) (lf 1597603) (lf 1597603)) (lf 3162411)) (node (node (lf 10805813389) (lf 1080949679992438812) (lf 10805813389) (lf 10805813389)) (node (lf 120410282221707) (lf 9002893888271801679880) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091597) (lf 1098999263142936668) (lf 139104396091597) (lf 139104396091597)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 102265520603180) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 1116988373153251374) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135043605) (lf 8117306064141126238228) (lf 64327135043605) (lf 64327135043605)) (lf 2039929)) (node (node (lf 24740957921293) (lf 981896882039767116) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388647) (lf 981902372551442516) (lf 12282388647) (lf 12282388647)) (node (lf 1126020867820175514) (lf 7969876235535350530084) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 8658067577)) (node (node (lf 98966046916740) (lf 119852807585816) (lf 98966046916740) (lf 98966046916740)) (node (lf 47833655336967) (lf 7305541231908302716936) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443547813) (lf 1098976173398753330) (lf 16443547813) (lf 16443547813)) (lf 3391803)) (node (node (lf 1319063) (lf 8043681221830785957916) (lf 1319063) (lf 1319063)) (node (lf 51132458639373) (lf 990866691792273416) (lf 51132458639373) (lf 51132458639373)) (lf 16040943791) (lf 3506553))) (node (node (node (lf 11074183301) (lf 95668451049518) (lf 11074183301) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 900822185693216826) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1108004270019068054) (lf 801722104512135188) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8389615707)) (node (node (lf 918820095555379338) (lf 138551552344148) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16845856947) (lf 860277698176778252) (lf 16845856947) (lf 16845856947)) (node (lf 68725718556749) (lf 9002956954059747770404) (lf 68725718556749) (lf 68725718556749)) (lf 3285391)) (node (node (lf 10330573015638421454868) (lf 918844280247222296) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 57729259987013) (lf 666607518621007880) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121098345) (lf 8707836088069808390212) (lf 8121098345) (lf 8121098345)) (lf 3342661)) (node (node (lf 4362346513) (lf 9150566931048665137180) (lf 4362346513) (lf 4362346513)) (node (lf 1062970472097415308) (lf 7305649320498383061004) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577896691) (lf 900827137522073616))) (node (node (node (lf 13356032135) (lf 1135014320695902262) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 136347495596096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972287513) (lf 9002956945263654748180) (lf 48933972287513) (lf 48933972287513)) (lf 14020102025499227553884)) (node (node (lf 10035172900632860393480) (lf 918813493921415184) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516151) (lf 882810541331480612) (lf 516151) (lf 516151)) (node (lf 942187) (lf 8707628905994274553894) (lf 942187) (lf 942187)) (lf 3473689)) (node (node (lf 8043618171440365453450) (lf 136347495596056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 110514274869385) (lf 7969741112153366380552) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 990902975675990090) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 88255274414894044026257412) (lf 136347495432236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1513271052548505616) (lf 8117333081340843999244) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 112434676543674628493180980) (lf 102265520603160)))) (node (node (node (node (lf 1138823) (lf 878304192388087836) (lf 1138823) (lf 1138823)) (node (lf 7046733833) (lf 1135026961187029036) (lf 7046733833) (lf 7046733833)) (node (lf 64327135158341) (lf 990868890815528972) (lf 64327135158341) (lf 64327135158341)) (lf 7986798679)) (node (node (lf 9597722763) (lf 918844286085726280) (lf 9597722763) (lf 9597722763)) (node (lf 16443154611) (lf 9150666034429723279432) (lf 16443154611) (lf 16443154611)) (node (lf 121510733439179) (lf 7748398213060121411620) (lf 121510733439179) (lf 121510733439179)) (lf 2105595)) (node (node (lf 14161240211) (lf 900805692213133336) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115941660810297348) (lf 105014769811498) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 8707836073776157229098) (lf 7047258181) (lf 7047258181)) (lf 3391789)) (node (node (lf 14832345237) (lf 783712102706954268) (lf 14832345237) (lf 14832345237)) (node (lf 1679437) (lf 9002902895471056437256) (lf 1679437) (lf 1679437)) (lf 1080994218402152652) (lf 3285391))) (node (node (node (lf 2483134469) (lf 112161125400620) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981793255562) (lf 900818887158333492) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12617969311018801217558) (lf 6272640663966070390804) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 13872496543863466164312)) (node (node (lf 42334217805837) (lf 117653516222499) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577388695) (lf 1080983764853276756) (lf 16577388695) (lf 16577388695)) (node (lf 6241869901) (lf 9002893903664964468772) (lf 6241869901) (lf 6241869901)) (lf 1056889)) (node (node (lf 3691192343) (lf 918829986595848216) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821732469624815622) (lf 8117197971152999383048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 7969903274725300846660) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 1269903) (lf 918820091528314908) (lf 1269903) (lf 1269903)) (node (lf 112713566560397) (lf 9003074032256896827400) (lf 112713566560397) (lf 112713566560397)) (lf 1974385) (lf 3375485))) (node (node (node (lf 2617319431) (lf 1135014320159031342) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 918844280247222336) (lf 11745419407) (lf 11745419407)) (node (lf 5973401685) (lf 8117450179329202356244) (lf 5973401685) (lf 5973401685)) (lf 16980599019)) (node (node (lf 3154255887) (lf 1080983770423492698) (lf 3154255887) (lf 3154255887)) (node (lf 9224227823600260169882) (lf 909832137485139980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733389981) (lf 9002983975657512042532) (lf 121510733389981) (lf 121510733389981)) (lf 3178765)) (node (node (lf 6107144219) (lf 1080973869248479256) (lf 6107144219) (lf 6107144219)) (node (lf 4899528713) (lf 6567779555349635563528) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 1062957271447568452) (lf 1925227) (lf 1925227)) (lf 3162443)) (node (node (lf 10805805200) (lf 9298275991627431346204) (lf 10805805200) (lf 10805805200)) (node (lf 15973564614) (lf 738667311682322444) (lf 15973564614) (lf 15973564614)) (lf 16577880275) (lf 981891930814890000))) (node (node (node (lf 1677795333) (lf 102265520816186) (lf 1677795333) (lf 1677795333)) (node (lf 133602945179827) (lf 1135039055815114816) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120901657) (lf 9002983966861419020308) (lf 8120901657) (lf 8120901657)) (lf 139105067180253)) (node (node (lf 9731940489) (lf 1116971880478507024) (lf 9731940489) (lf 9731940489)) (node (lf 1564847) (lf 990896932388569124) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 9002893904764476096550) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 51129237020685) (lf 1135024762163740696) (lf 51129237020685) (lf 51129237020685)) (node (lf 972888033719779464) (lf 7748398197666958622728) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722662957) (lf 8117540285406610391122) (lf 62129722662957) (lf 62129722662957)) (lf 3490139)) (node (node (lf 1026919682161262724) (lf 981894675969933356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102158438002440724053245970) (lf 8707664920497642422284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139104933028069) (lf 112161125400600)))) (node (node (node (node (lf 1204363) (lf 89620667334684) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 837765193840148526) (lf 1400875) (lf 1400875)) (node (lf 64327672078421) (lf 9003074034455920082956) (lf 64327672078421) (lf 64327672078421)) (lf 16712130775)) (node (node (lf 11476787339) (lf 963880284506996808) (lf 11476787339) (lf 11476787339)) (node (lf 2007221) (lf 981896874993287244) (lf 2007221) (lf 2007221)) (node (lf 138003542139035) (lf 9002776810074652622884) (lf 138003542139035) (lf 138003542139035)) (lf 2056439)) (node (node (lf 29139004497941) (lf 1080949679992307736) (lf 29139004497941) (lf 29139004497941)) (node (lf 125907571875973) (lf 111063493050442) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 1062942977796407338) (lf 7315693605) (lf 7315693605)) (lf 3408175)) (node (node (lf 270359) (lf 900805692213428252) (lf 270359) (lf 270359)) (node (lf 59928551710789) (lf 9002920909869565952008) (lf 59928551710789) (lf 59928551710789)) (lf 1957999) (lf 3178869))) (node (node (node (lf 4630814725) (lf 117658683621420) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 100061195796534) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441748119) (lf 9002758786880050085908) (lf 119311441748119) (lf 119311441748119)) (lf 16712130805)) (node (node (lf 86321394720907) (lf 119857706909780) (lf 86321394720907) (lf 86321394720907)) (node (lf 16644489396) (lf 1135039055815114836) (lf 16644489396) (lf 16644489396)) (node (lf 51133398294557) (lf 9002902910864219226148) (lf 51133398294557) (lf 51133398294557)) (lf 1056833)) (node (node (lf 14429642899) (lf 98961684070424) (lf 14429642899) (lf 14429642899)) (node (lf 127008023060679) (lf 6051198663690790535176) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 9002920942854914785348) (lf 16577781959) (lf 16577781959)) (lf 3506497)) (node (node (lf 855771900466610318) (lf 9150503880653881835548) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 130306960629957) (lf 7969660049559096819724) (lf 130306960629957) (lf 130306960629957)) (lf 16175194349) (lf 3506557))) (node (node (node (lf 9597689991) (lf 963877534721294388) (lf 9597689991) (lf 9597689991)) (node (lf 16174669969) (lf 1117002666804314176) (lf 16174669969) (lf 16174669969)) (node (lf 8120901719) (lf 891794097059708948) (lf 8120901719) (lf 8120901719)) (lf 16846315707)) (node (node (lf 1187983) (lf 1135039060579942512) (lf 1187983) (lf 1187983)) (node (lf 16980025501) (lf 1062954524816015372) (lf 16980025501) (lf 16980025501)) (node (lf 1135028616763637916) (lf 1062939679261524004) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3326221)) (node (node (lf 10537361547) (lf 963882476215304216) (lf 10537361547) (lf 10537361547)) (node (lf 7047028805) (lf 7748371176069194350600) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 972886378143219782) (lf 16040960235) (lf 16040960235)) (lf 3244369)) (node (node (lf 417827) (lf 100061195714604) (lf 417827) (lf 417827)) (node (lf 130855441318030) (lf 7231871351402665394188) (lf 130855441318030) (lf 130855441318030)) (lf 16309182643) (lf 89620666875928))) (node (node (node (lf 110510650499207) (lf 981891933633462330) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929061900174174208146) (lf 8855355999663247949896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14564376776) (lf 1098959680724336660) (lf 14564376776) (lf 14564376776)) (lf 17249050869)) (node (node (lf 1204243) (lf 7527172381168909221904) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 1098983323445657636) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 972868785957175334) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 810733698323677212) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 7969795155348894924808) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 9003002015344788996178) (lf 68726792233005) (lf 68726792233005)) (lf 3440993)) (node (node (lf 3691307015) (lf 112155823800364) (lf 3691307015) (lf 3691307015)) (node (lf 133605092909203) (lf 8707745985290935238668) (lf 133605092909203) (lf 133605092909203)) (lf 9298276040563618513076) (lf 117660831105048))))) (node (node (node (node (node (lf 155659) (lf 138549404860440) (lf 155659) (lf 155659)) (node (lf 1035927981531652258) (lf 119852807913516) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8929206034056095482002) (lf 7969903243938975268876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023543)) (node (node (lf 109960827576454) (lf 112161125400640) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987412501) (lf 1080973869248577608) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 8117315080136474017828) (lf 1794139) (lf 1794139)) (lf 16980549853)) (node (node (lf 10134659219) (lf 9298059812248247402512) (lf 10134659219) (lf 10134659219)) (node (lf 1630403) (lf 945860936248999974) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 9002812842170206535722) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 121506572230797) (lf 85767544471580) (lf 121506572230797) (lf 121506572230797)) (node (lf 15772262603) (lf 8117450172732132589576) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 9003002018643323879512) (lf 139104127639757) (lf 139104127639757)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 1134996726765027356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 963865983540953134) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045637) (lf 7453223277486374420500) (lf 64327672045637) (lf 64327672045637)) (lf 16577781943)) (node (node (lf 1155085) (lf 112155823800355) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 8855419052257054507084) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020867820241098) (lf 8707664933691781955620) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1958079)) (node (node (lf 83418980840616371454885892) (lf 112155286667288) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1026930679425286276) (lf 6051162634893771505672) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 9002902918560800620594) (lf 15906676933) (lf 15906676933)) (lf 3424565)) (node (node (lf 516111) (lf 1134992876326354972) (lf 516111) (lf 516111)) (node (lf 7315628109) (lf 8117540244724680163336) (lf 7315628109) (lf 7315628109)) (lf 1974511) (lf 3375481))) (node (node (node (lf 10000375941) (lf 819750800632234030) (lf 10000375941) (lf 10000375941)) (node (lf 1351139264859291660) (lf 1080963973643927606) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 135804116066455) (lf 7231925398996240449556) (lf 135804116066455) (lf 135804116066455)) (lf 17249018073)) (node (node (lf 112710479126669) (lf 136350381572180) (lf 112710479126669) (lf 112710479126669)) (node (lf 11585104751532957843482) (lf 882810539452432392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369933) (lf 8117513238520078680100) (lf 8389369933) (lf 8389369933)) (lf 3162371)) (node (node (lf 13745439023113) (lf 5637668888) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 7453151213295266594824) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 9002956971651933814852) (lf 8121032807) (lf 8121032807)) (lf 3227973)) (node (node (lf 2214797329) (lf 1116978477548601372) (lf 2214797329) (lf 2214797329)) (node (lf 990904631520952460) (lf 6272631652368769122316) (lf 990904631520952460) (lf 990904631520952460)) (lf 7852679219) (lf 878287698908119056))) (node (node (node (lf 13355835527) (lf 963870386754863158) (lf 13355835527) (lf 13355835527)) (node (lf 1966224) (lf 117653516222528) (lf 1966224) (lf 1966224)) (node (lf 8120901717) (lf 8117513229723985657876) (lf 8120901717) (lf 8120901717)) (lf 2072701)) (node (node (lf 1433743) (lf 7526974222785304559632) (lf 1433743) (lf 1433743)) (node (lf 1564735) (lf 860278799299035172) (lf 1564735) (lf 1564735)) (node (lf 761889) (lf 7969759143044550311974) (lf 761889) (lf 761889)) (lf 3326229)) (node (node (lf 12550627467) (lf 117653516222488) (lf 12550627467) (lf 12550627467)) (node (lf 7047028745) (lf 9002749773083725561864) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 9002956974950468698186) (lf 16040943787) (lf 16040943787)) (lf 3342675)) (node (node (lf 1351717) (lf 5637668908) (lf 1351717) (lf 1351717)) (node (lf 598033) (lf 7231889365801174908940) (lf 598033) (lf 598033)) (lf 66528305913909) (lf 107214463729688)))) (node (node (node (node (lf 1204357) (lf 819744752848519196) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 1080981565829988396) (lf 2617548809) (lf 2617548809)) (node (lf 51132995625029) (lf 8117540246923703418892) (lf 51132995625029) (lf 51132995625029)) (lf 8121147447)) (node (node (lf 5033271307) (lf 131954482479168) (lf 5033271307) (lf 5033271307)) (node (lf 12148170917) (lf 8855419050058031251528) (lf 12148170917) (lf 12148170917)) (node (lf 12765561280206010400794) (lf 6567806592340562624548) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 1007735)) (node (node (lf 12013723795) (lf 9298077826646756917264) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115943860034904130) (lf 1062954526560845862) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 945849387216158762) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309867)) (node (node (lf 14832378013) (lf 1116978477548273692) (lf 14832378013) (lf 14832378013)) (node (lf 15772377291) (lf 7969885227341442498568) (lf 15772377291) (lf 15772377291)) (node (lf 139104127590605) (lf 1099008059235991656) (lf 139104127590605) (lf 139104127590605)) (lf 3178861))) (node (node (node (lf 2483101701) (lf 10939269164) (lf 2483101701) (lf 2483101701)) (node (lf 129204361715851) (lf 1135002771931168814) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 738671709728833556) (lf 1761367) (lf 1761367)) (lf 66528440393833)) (node (node (lf 42333143965709) (lf 1080976071694614604) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282388631) (lf 1080981565829988436) (lf 12282388631) (lf 12282388631)) (node (lf 1126020317460381850) (lf 8117450188125295378468) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1056893)) (node (node (lf 810733704834072708) (lf 131948911886360) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12027736550504451858498) (lf 7453115184498247565320) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 7969885260326791331908) (lf 15369543845) (lf 15369543845)) (lf 3440955)) (node (node (lf 1319055) (lf 8855337961075482624028) (lf 1319055) (lf 1319055)) (node (lf 59928551661581) (lf 9003001974662858768392) (lf 59928551661581) (lf 59928551661581)) (lf 1958119) (lf 3539321))) (node (node (node (lf 13221666949) (lf 107214061338670) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 918836584202731578) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108004270018969750) (lf 8707664924895688933396) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8389615675)) (node (node (lf 918820095354028164) (lf 1080981571400237142) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550758555) (lf 860278797688422412) (lf 12550758555) (lf 12550758555)) (node (lf 68725718556701) (lf 8117540260117842952228) (lf 68725718556701) (lf 68725718556701)) (lf 3293443)) (node (node (lf 10330573011789929414664) (lf 109956800512024) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 40136939708425) (lf 8707529810309797806088) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 9002983993249698086980) (lf 7584161865) (lf 7584161865)) (lf 3162439)) (node (node (lf 270353) (lf 9298140883638609985564) (lf 270353) (lf 270353)) (node (lf 16040681671) (lf 7748371178268217606156) (lf 16040681671) (lf 16040681671)) (lf 16846332147) (lf 918841536031588368))) (node (node (node (lf 7305658333200028598407) (lf 102265520652346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319405306755432466) (lf 138546787287104) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426865689) (lf 8117540251321749930004) (lf 66526426865689) (lf 66526426865689)) (lf 14020102025498824900700)) (node (node (lf 9731956877) (lf 79170474704912) (lf 9731956877) (lf 9731956877)) (node (lf 516143) (lf 909832139095752740) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 9002776811174164250662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 1286173) (lf 138546787287064) (lf 1286173) (lf 1286173)) (node (lf 119310502125705) (lf 8117315064743311228936) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 9003002010946742485066) (lf 1941613) (lf 1941613)) (lf 3490135)) (node (node (lf 98967120789636) (lf 138546787123244) (lf 98967120789636) (lf 98967120789636)) (node (lf 1728595) (lf 765688909446594572) (lf 1728595) (lf 1728595)) (lf 112434676557187076642734132) (lf 107214866432024)))) (node (node (node (node (lf 1204359) (lf 89620667170844) (lf 1204359) (lf 1204359)) (node (lf 162730271342600) (lf 1135039055815114796) (lf 162730271342600) (lf 162730271342600)) (node (lf 46734814781461) (lf 8707854071681992327180) (lf 46734814781461) (lf 46734814781461)) (lf 7986667575)) (node (node (lf 10403029131) (lf 109956800512035) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 9298239987019668127816) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003542139091) (lf 7969759141945038684196) (lf 138003542139091) (lf 138003542139091)) (lf 2105591)) (node (node (lf 14161436819) (lf 918820090991050776) (lf 14161436819) (lf 14161436819)) (node (lf 97926681115943859833552900) (lf 882810542271004722) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 990885383489945642) (lf 7047258149) (lf 7047258149)) (lf 3457325)) (node (node (lf 14832345229) (lf 810733699129049116) (lf 14832345229) (lf 14832345229)) (node (lf 5167996997) (lf 7969903241739952013320) (lf 5167996997) (lf 5167996997)) (lf 1135039063399416012) (lf 3457393))) (node (node (node (lf 4630618117) (lf 112163272884268) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 918833285667848244) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104419557713788950) (lf 7231871355800711905300) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 13872528070710259417176)) (node (node (lf 81000833945388945089052676) (lf 117658683621460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 1117012562409111636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 7969885242734605287460) (lf 8389369947) (lf 8389369947)) (lf 8658034753)) (node (node (lf 5838675991) (lf 95663149137944) (lf 5838675991) (lf 5838675991)) (node (lf 14430052551) (lf 630578721601978376) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 8117477227315245695044) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 1564827) (lf 7896125283639350624284) (lf 1564827) (lf 1564827)) (node (lf 130306960629963) (lf 6051198665889813790732) (lf 130306960629963) (lf 130306960629963)) (lf 7584211049) (lf 3391869))) (node (node (node (lf 4764803079) (lf 878304193998700596) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 109956800512064) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 882786897804951572) (lf 66526426882133) (lf 66526426882133)) (lf 16980599003)) (node (node (lf 9731956875) (lf 1135026963804553306) (lf 9731956875) (lf 9731956875)) (node (lf 12550840477) (lf 972882532268441612) (lf 12550840477) (lf 12550840477)) (node (lf 139103053766813) (lf 990882084955062308) (lf 139103053766813) (lf 139103053766813)) (lf 3244301)) (node (node (lf 6107389979) (lf 1117002666804314136) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964745) (lf 7231862342004387381256) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 1098986069003403332) (lf 7315742795) (lf 7315742795)) (lf 3244363)) (node (node (lf 303139) (lf 95663149137964) (lf 303139) (lf 303139)) (node (lf 13557612686) (lf 8707601870102859120652) (lf 13557612686) (lf 13557612686)) (lf 16577880243) (lf 1080971122617221136))) (node (node (node (lf 1677860873) (lf 107214866645050) (lf 1677860873) (lf 1677860873)) (node (lf 6863008549520194945170) (lf 918844280784126024) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426767385) (lf 990873288862040084) (lf 66526426767385) (lf 66526426767385)) (lf 16980599021)) (node (node (lf 10805715085) (lf 810727103401459728) (lf 10805715085) (lf 10805715085)) (node (lf 175926223028256) (lf 105014367158308) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876163) (lf 909818391173873702) (lf 1876163) (lf 1876163)) (lf 3440925)) (node (node (lf 85837127537679366701088780) (lf 1135026961187029016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 110514207752328) (lf 7969759126551875895304) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727060930637) (lf 8707836095766389784658) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)) (node (node (lf 1026919682161262724) (lf 1080973869248479276) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102158438020455122562727954) (lf 7453367388276404027404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139104933028021) (lf 112163272884248)))) (node (node (node (node (lf 1335435) (lf 107212853379100) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 95663149285422) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133264076821) (lf 6125057704176870785044) (lf 51133264076821) (lf 51133264076821)) (lf 16712130743)) (node (node (lf 11476885643) (lf 1080973872671359048) (lf 11476885643) (lf 11476885643)) (node (lf 12148056213) (lf 1080976068271833164) (lf 12148056213) (lf 12148056213)) (node (lf 138003407855819) (lf 7231925407792333471780) (lf 138003407855819) (lf 138003407855819)) (lf 2056431)) (node (node (lf 46731190542357) (lf 1134992876326060056) (lf 46731190542357) (lf 46731190542357)) (node (lf 125907840311429) (lf 118760074444888) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 1098971775352242218) (lf 7852564549) (lf 7852564549)) (lf 3440943)) (node (node (lf 270351) (lf 918820090991345692) (lf 270351) (lf 270351)) (node (lf 59928551710733) (lf 8117513223126915891208) (lf 59928551710733) (lf 59928551710733)) (lf 7584210991) (lf 3277173))) (node (node (node (lf 9463472261) (lf 119857706909740) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 7527172402059630149686) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415303) (lf 6567806583544469602324) (lf 135804250415303) (lf 135804250415303)) (lf 16712130777)) (node (node (lf 112709673787531) (lf 119859854393428) (lf 112709673787531) (lf 112709673787531)) (node (lf 2031798) (lf 1135043453861691476) (lf 2031798) (lf 2031798)) (node (lf 68725718605853) (lf 7969903257133114802212) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873)) (node (node (lf 12282159239) (lf 100061195714584) (lf 12282159239) (lf 12282159239)) (node (lf 118210990497927) (lf 6124985639985762959368) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 7969939303522319876164) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 1318945) (lf 9298077833243826683932) (lf 1318945) (lf 1318945)) (node (lf 121509793800333) (lf 666609717644263436) (lf 121509793800333) (lf 121509793800333)) (lf 17248952557) (lf 3359103))) (node (node (node (lf 10134560903) (lf 878304194132918326) (lf 10134560903) (lf 10134560903)) (node (lf 1425552) (lf 1135017065582231616) (lf 1425552) (lf 1425552)) (node (lf 5973401625) (lf 9002902902068126203924) (lf 5973401625) (lf 5973401625)) (lf 16846250203)) (node (node (lf 11745222795) (lf 79167790186512) (lf 11745222795) (lf 11745222795)) (node (lf 12483723420) (lf 1098983321835044876) (lf 12483723420) (lf 12483723420)) (node (lf 1135028616763637916) (lf 1098968476817358884) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3457297)) (node (node (lf 12550643867) (lf 981896874993221656) (lf 12550643867) (lf 12550643867)) (node (lf 4899512329) (lf 7969732104954111623176) (lf 4899512329) (lf 4899512329)) (node (lf 16846266603) (lf 1062958370959196230) (lf 16846266603) (lf 16846266603)) (lf 3162451)) (node (node (lf 1351843) (lf 102258876825644) (lf 1351843) (lf 1351843)) (node (lf 630857) (lf 7969741114352389636108) (lf 630857) (lf 630857)) (lf 9224480056519836713138) (lf 10939105304))) (node (node (node (lf 110510650499205) (lf 1080971125435793466) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929061901273685835922) (lf 9150503904843137646664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644776150) (lf 9003074038853966594068) (lf 16644776150) (lf 16644776150)) (lf 141304224653533)) (node (node (lf 3422724115) (lf 900799095949033488) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 860280998456541222) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 990883184466690086) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 10478164982626875768844) (lf 819740897712635932) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 50032947060747) (lf 9002812823478508863496) (lf 50032947060747) (lf 50032947060747)) (node (lf 110016382146554406048989228) (lf 1062964968028962898) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490145)) (node (node (lf 6912663591) (lf 963882476215304236) (lf 6912663591) (lf 6912663591)) (node (lf 1089990970954113218) (lf 9002893890470824935436) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1135043461982863540) (lf 119857706909720))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 131948912214060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972369477) (lf 909804097522712588) (lf 48933972369477) (lf 48933972369477)) (lf 8121147507)) (node (node (lf 109960827576452) (lf 10939433024) (lf 109960827576452) (lf 109960827576452)) (node (lf 64324987297813) (lf 1117002666804412488) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 747687705076613156) (lf 51133398278219) (lf 51133398278219)) (lf 16980484317)) (node (node (lf 10403094675) (lf 918813494458548240) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 972882534013272102) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 882798992432857130) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 14832345243) (lf 963856087935975452) (lf 14832345243) (lf 14832345243)) (node (lf 13758980235) (lf 882780300735184904) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 1062968266563846232) (lf 139104396091621) (lf 139104396091621)) (lf 3309923))) (node (node (node (lf 1089541) (lf 1135014318951071772) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 981880382318870574) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995510293) (lf 7748371182666264117268) (lf 51132995510293) (lf 51132995510293)) (lf 16577650871)) (node (node (lf 24740152582155) (lf 112163272949836) (lf 24740152582155) (lf 24740152582155)) (node (lf 11437260579116744491030) (lf 9298140910026889052236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990912328639266970) (lf 7305793448880598712356) (lf 990912328639266970) (lf 990912328639266970)) (lf 1153058960071049406)) (node (node (lf 85771907383428) (lf 5637505048) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026932878448541828) (lf 6124949611188743929864) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 8117540267814424346674) (lf 15906676901) (lf 15906676901)) (lf 3424567)) (node (node (lf 10551816850932691550222) (lf 7527172387765978988572) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 6241755149) (lf 972852293282758664) (lf 6241755149) (lf 6241755149)) (lf 16175194287) (lf 3424633))) (node (node (node (lf 11074117765) (lf 95668450885678) (lf 11074117765) (lf 11074117765)) (node (lf 1351139264859242508) (lf 1135007169977679926) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1108004270019068102) (lf 7305712375291212873748) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153058410315284696)) (node (node (lf 702640716170477700) (lf 136352529055828) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550824107) (lf 105012488110088) (lf 12550824107) (lf 12550824107)) (node (lf 6241755165) (lf 945846088681275428) (lf 6241755165) (lf 6241755165)) (lf 3187075)) (node (node (lf 48929945346057) (lf 117653516058648) (lf 48929945346057) (lf 48929945346057)) (node (lf 4899528773) (lf 7748299118475156291592) (lf 4899528773) (lf 4899528773)) (node (lf 8121032805) (lf 8117540277710028996676) (lf 8121032805) (lf 8121032805)) (lf 3260741)) (node (node (lf 4362346521) (lf 1134992876326518812) (lf 4362346521) (lf 4362346521)) (node (lf 1062962225558880396) (lf 6567779557548658819084) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8255332435) (lf 878304191582781456))) (node (node (node (lf 11208417415) (lf 963877534855512118) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 119852807913536) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 945837292588253204) (lf 5973385241) (lf 5973385241)) (lf 68727329366109)) (node (node (lf 1187857) (lf 79169132527632) (lf 1187857) (lf 1187857)) (node (lf 532543) (lf 860280998322323492) (lf 532543) (lf 532543)) (node (lf 1585337443753328672) (lf 8117333095634495160358) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3375385)) (node (node (lf 14698111115) (lf 119852807913496) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745161) (lf 6272640657369000624136) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250187) (lf 8707836091368343273546) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 3557138469) (lf 117653516058668) (lf 3557138469) (lf 3557138469)) (node (lf 7583899665) (lf 7305676342096147333132) (lf 7583899665) (lf 7583899665)) (lf 68727329169461) (lf 100066497314840)))) (node (node (node (node (lf 1335429) (lf 878301993364799516) (lf 1335429) (lf 1335429)) (node (lf 7046750245) (lf 1117010363385823276) (lf 7046750245) (lf 7046750245)) (node (lf 64327672045651) (lf 972854492306014220) (lf 64327672045651) (lf 64327672045651)) (lf 7986896983)) (node (node (lf 2885804043) (lf 138549404860480) (lf 2885804043) (lf 2885804043)) (node (lf 12148170917) (lf 9150566955237920948296) (lf 12148170917) (lf 12148170917)) (node (lf 12765696388745191374874) (lf 7231889378995314442276) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 974959)) (node (node (lf 14161207443) (lf 85764859985944) (lf 14161207443) (lf 14161207443)) (node (lf 97926090784102505085681668) (lf 1098983323579875366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 8117540263416377835562) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 10537312397) (lf 1134992876326191132) (lf 10537312397) (lf 10537312397)) (node (lf 14698504331) (lf 891787499989942280) (lf 14698504331) (lf 14698504331)) (lf 9298240007368016167116) (lf 3244397))) (node (node (node (lf 4630585349) (lf 109962102112300) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 819754093865517108) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106587207) (lf 8707601874500905631764) (lf 48934106587207) (lf 48934106587207)) (lf 66528306077785)) (node (node (lf 42334217707533) (lf 1117004868713644108) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282290327) (lf 1117010363385823316) (lf 12282290327) (lf 12282290327)) (node (lf 1810525) (lf 882795693897973796) (lf 1810525) (lf 1810525)) (lf 8658067521)) (node (node (lf 98966516703364) (lf 136347495268376) (lf 98966516703364) (lf 98966516703364)) (node (lf 12027664485213765386246) (lf 7748263089678137262088) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1099008066820014244) (lf 891820485338775620) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473723)) (node (node (lf 1564833) (lf 9150485866255372320796) (lf 1564833) (lf 1564833)) (node (lf 121509793849541) (lf 1062924286098735112) (lf 121509793849541) (lf 121509793849541)) (lf 16040911023) (lf 3187075))) (node (node (node (lf 13221798021) (lf 963865988708352046) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 981886979388637242) (lf 11745452199) (lf 11745452199)) (node (lf 1108003719927611542) (lf 7748515297854340235284) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8255135803)) (node (node (lf 918820095555379332) (lf 1117010366271782998) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16845856939) (lf 860280996711710732) (lf 16845856939) (lf 16845856939)) (node (lf 68725718491165) (lf 972867686445547556) (lf 68725718491165) (lf 68725718491165)) (lf 3318163)) (node (node (lf 10330573015638421454856) (lf 963880277192015896) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 5973286983) (lf 9002677715489687502856) (lf 5973286983) (lf 5973286983)) (node (lf 8121032777) (lf 990899677141106756) (lf 8121032777) (lf 8121032777)) (lf 3260743)) (node (node (lf 532513) (lf 9150666010240467468316) (lf 532513) (lf 532513)) (node (lf 13624729743) (lf 7969732107153134878732) (lf 13624729743) (lf 13624729743)) (lf 16443662547) (lf 107212048072720))) (node (node (node (lf 1122313) (lf 918836589504331834) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 1135026961187029056) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120901705) (lf 972858890352525332) (lf 8120901705) (lf 8120901705)) (lf 139105067245805)) (node (node (lf 9731956873) (lf 963849490866208784) (lf 9731956873) (lf 9731956873)) (node (lf 1564859) (lf 945860936114782244) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 7748515307749944885286) (lf 1892581) (lf 1892581)) (lf 3326235)) (node (node (lf 15944730714125) (lf 1080981565829988376) (lf 15944730714125) (lf 15944730714125)) (node (lf 119310502109321) (lf 8707610875103090622472) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712109) (lf 1062960569982451786) (lf 62129722712109) (lf 62129722712109)) (lf 3359067)) (node (node (lf 125356406513826) (lf 918844280247222316) (lf 125356406513826) (lf 125356406513826)) (node (lf 50033618231379) (lf 9002776796880513089548) (lf 50033618231379) (lf 50033618231379)) (lf 139104933028083) (lf 10939269144)))) (node (node (node (node (lf 1335431) (lf 918820090991108124) (lf 1335431) (lf 1335431)) (node (lf 162734700544008) (lf 810743596075876398) (lf 162734700544008) (lf 162734700544008)) (node (lf 64327135158293) (lf 1062926485121990668) (lf 64327135158293) (lf 64327135158293)) (lf 16712130803)) (node (node (lf 11476770955) (lf 109962102210632) (lf 11476770955) (lf 11476770955)) (node (lf 1482917) (lf 9298276015816687157320) (lf 1482917) (lf 1482917)) (node (lf 121510733439131) (lf 8117333094534983532580) (lf 121510733439131) (lf 121510733439131)) (lf 2105583)) (node (node (lf 7748434236364146507923) (lf 85767544340504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 107764958167108) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 8707854088174666743850) (lf 7852630117) (lf 7852630117)) (lf 3506477)) (node (node (lf 8117288054694580748428) (lf 7527091322972686172188) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315497035) (lf 909801898499457032) (lf 7315497035) (lf 7315497035)) (lf 1135037413930598604) (lf 3482023))) (node (node (node (lf 2483200005) (lf 10939433004) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 963869282075836468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104419557713690646) (lf 7748380189865518874644) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 13872528070710125199448)) (node (node (lf 81000834017446539126980612) (lf 117653516222531) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711606453) (lf 1135026961187029076) (lf 16711606453) (lf 16711606453)) (node (lf 6241869853) (lf 891802893152731172) (lf 6241869853) (lf 6241869853)) (lf 1056881)) (node (node (lf 5838921751) (lf 98960341893144) (lf 5838921751) (lf 5838921751)) (node (lf 15503794375) (lf 8707493781512778776584) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 909834883848290372) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 1237135) (lf 8043699236229295472668) (lf 1237135) (lf 1237135)) (node (lf 121509793849485) (lf 6124985642184786214924) (lf 121509793849485) (lf 121509793849485)) (lf 7584194665) (lf 3416479))) (node (node (node (lf 2617368583) (lf 98966985769012) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971407) (lf 981894675969933376) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106603545) (lf 8707745989688981749780) (lf 48934106603545) (lf 48934106603545)) (lf 16980598971)) (node (node (lf 9731956871) (lf 1135026965952036954) (lf 9731956871) (lf 9731956871)) (node (lf 16980074677) (lf 990896930777956364) (lf 16980074677) (lf 16980074677)) (node (lf 138553297944780) (lf 8707854084876131860516) (lf 138553297944780) (lf 138553297944780)) (lf 3260685)) (node (node (lf 85232590957988797898440714) (lf 1135017065582231576) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 57729259986953) (lf 7305649318299359805448) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 9003074065242245660740) (lf 7315742763) (lf 7315742763)) (lf 3293515)) (node (node (lf 319523) (lf 98960341893164) (lf 319523) (lf 319523)) (node (lf 15973564558) (lf 9002749775282748817420) (lf 15973564558) (lf 15973564558)) (lf 16846315731) (lf 1116999919636250640))) (node (node (node (lf 4899086345) (lf 963872585778118714) (lf 4899086345) (lf 4899086345)) (node (lf 8929061901273753084066) (lf 7896125307828606435400) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136903762043081) (lf 9003001981259928535060) (lf 136903762043081) (lf 136903762043081)) (lf 16980599005)) (node (node (lf 10805715081) (lf 918813493921579024) (lf 10805715081) (lf 10805715081)) (node (lf 1441222253865320480) (lf 1062939679261188132) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876131) (lf 945847188192903206) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 10478164982626875818004) (lf 1117024657037197336) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 118760746303624) (lf 765686710423339016) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727060930605) (lf 9002984000946279481426) (lf 68727060930605) (lf 68727060930605)) (lf 3375457)) (node (node (lf 3691372583) (lf 1117002666804314156) (lf 3691372583) (lf 3691372583)) (node (lf 102158438020456222074355730) (lf 7969876222341210996748) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 136905641205941) (lf 13086916632)))) (node (node (node (node (lf 1597579) (lf 963877533110681628) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 7527172397661583638574) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327403610181) (lf 6272631656766815633428) (lf 64327403610181) (lf 64327403610181)) (lf 16577880279)) (node (node (lf 13624369291) (lf 1080973874818842696) (lf 13624369291) (lf 13624369291)) (node (lf 16443154597) (lf 1117004865827668044) (lf 16443154597) (lf 16443154597)) (node (lf 120410684874907) (lf 7305712384087305895972) (lf 120410684874907) (lf 120410684874907)) (lf 2056383)) (node (node (lf 46732801155093) (lf 98959536521240) (lf 46732801155093) (lf 46732801155093)) (node (lf 1026932878649893058) (lf 120959097700444) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 9003074050948594499626) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 221207) (lf 85767544635420) (lf 221207) (lf 221207)) (node (lf 6241755205) (lf 945830695518486536) (lf 6241755205) (lf 6241755205)) (lf 7449960495) (lf 3309941))) (node (node (node (lf 10000343173) (lf 136350381572140) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 918834385179476022) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441649815) (lf 765693307493105684) (lf 119311441649815) (lf 119311441649815)) (lf 141303956283609)) (node (node (lf 112710479093899) (lf 131948912214051) (lf 112710479093899) (lf 112710479093899)) (node (lf 2031796) (lf 9298239996915272777818) (lf 2031796) (lf 2031796)) (node (lf 6241820749) (lf 909817291662245924) (lf 6241820749) (lf 6241820749)) (lf 17249050865)) (node (node (lf 14429642887) (lf 918836583665713176) (lf 14429642887) (lf 14429642887)) (node (lf 15503909063) (lf 6272559592575707807752) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 8117513256112264724548) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 2214830105) (lf 963856087936303132) (lf 2214830105) (lf 2214830105)) (node (lf 130305886822541) (lf 8707529812508821061644) (lf 130305886822541) (lf 130305886822541)) (lf 140753663541484) (lf 3383707))) (node (node (node (lf 11208302727) (lf 100066497396790) (lf 11208302727) (lf 11208302727)) (node (lf 1966254) (lf 112155823800384) (lf 1966254) (lf 1966254)) (node (lf 48934106505241) (lf 7748542319452104507412) (lf 48934106505241) (lf 48934106505241)) (lf 16846250171)) (node (node (lf 1171595) (lf 918813493921251344) (lf 1171595) (lf 1171595)) (node (lf 16912957620) (lf 860277698713649172) (lf 16912957620) (lf 16912957620)) (node (lf 138553297830044) (lf 9003074047650059616292) (lf 138553297830044) (lf 138553297830044)) (lf 3178773)) (node (node (lf 14698127515) (lf 1080976068271767576) (lf 14698127515) (lf 14698127515)) (node (lf 57729259970569) (lf 8117306057544056471560) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 1098987168515031110) (lf 15906726091) (lf 15906726091)) (lf 3227987)) (node (node (lf 1368227) (lf 102260219002924) (lf 1368227) (lf 1368227)) (node (lf 925773) (lf 8117315066942334484492) (lf 925773) (lf 925773)) (lf 2007157) (lf 13086588952))) (node (node (node (lf 79174032212100) (lf 1135009371618508858) (lf 79174032212100) (lf 79174032212100)) (node (lf 1482805) (lf 9298077857433082495048) (lf 1482805) (lf 1482805)) (node (lf 136354006221000) (lf 6272640672762163413028) (lf 136354006221000) (lf 136354006221000)) (lf 17249050861)) (node (node (lf 5570207763) (lf 8043681215233716191248) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 860285396503117862) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1062940778773151782) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 10537361557) (lf 85766202294300) (lf 10537361557) (lf 10537361557)) (node (lf 12175328511995280900106) (lf 7305793433487435923464) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 110016824868412175078228012) (lf 1098993765584797778) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3514795)) (node (node (lf 100617059360903) (lf 1080976068271767596) (lf 100617059360903) (lf 100617059360903)) (node (lf 981902380672499858) (lf 891789699013197836) (lf 981902380672499858) (lf 981902380672499858)) (lf 1117027414004498612) (lf 119859854393368))))) (node (node (node (node (node (lf 1106053) (lf 89620667007004) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 136347495596076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327403610195) (lf 8707773006888699510796) (lf 64327403610195) (lf 64327403610195)) (lf 8121147495)) (node (node (lf 1138699) (lf 117658683621440) (lf 1138699) (lf 1138699)) (node (lf 1387172460461588500) (lf 1135017065582329928) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 67626206978131) (lf 8707610890496253411364) (lf 67626206978131) (lf 67626206978131)) (lf 9445872513900345131228)) (node (node (lf 12013707411) (lf 8043699229632225706000) (lf 12013707411) (lf 12013707411)) (node (lf 1728707) (lf 990896932522786854) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 8707746001783609655338) (lf 1990819) (lf 1990819)) (lf 3424553)) (node (node (lf 121506840682645) (lf 981870486713892892) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314784459) (lf 8707745983091911983112) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057823949) (lf 1098997064119681112) (lf 132507057823949) (lf 132507057823949)) (lf 3342691))) (node (node (node (lf 872488965) (lf 100066497314860) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 1080959575597416494) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 7969732111551181389844) (lf 64327672045589) (lf 64327672045589)) (lf 9150697582724241866934)) (node (node (lf 24740957888523) (lf 963882481382768716) (lf 24740957888523) (lf 24740957888523)) (node (lf 11437512784544503480342) (lf 9150666036628746534988) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1126020867820241050) (lf 7748515306650433257508) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105473)) (node (node (lf 98966516703378) (lf 117653515894808) (lf 98966516703378) (lf 98966516703378)) (node (lf 1630279) (lf 6272523563778688778248) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9002983983354093436978) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 1319067) (lf 900805693018800156) (lf 1319067) (lf 1319067)) (node (lf 7315496973) (lf 8707836055084459556872) (lf 7315496973) (lf 7315496973)) (lf 1958123) (lf 3449251))) (node (node (node (lf 13221601413) (lf 918841538044854318) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 102260219052090) (lf 1433647) (lf 1433647)) (node (lf 972895731106496662) (lf 7969795161945964691476) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056315)) (node (node (lf 918813498284261508) (lf 138549404860500) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824091) (lf 860268902083624972) (lf 12550824091) (lf 12550824091)) (node (lf 8389369885) (lf 8707809048879858073636) (lf 8389369885) (lf 8389369885)) (lf 3219847)) (node (node (lf 48929945329673) (lf 131948912050200) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166964805) (lf 8117233999950018412552) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 972885278631592004) (lf 66528037642313) (lf 66528037642313)) (lf 3293509)) (node (node (lf 270361) (lf 8855419025868775440412) (lf 270361) (lf 270361)) (node (lf 1062970472097464460) (lf 7231862344203410636812) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7718199347) (lf 107212047908880))) (node (node (node (lf 13355901063) (lf 1135007172595253302) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319406406334308386) (lf 131948912214080) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526426865737) (lf 8707809040083765051412) (lf 66526426865737) (lf 66526426865737)) (lf 14020102025499227619420)) (node (node (lf 1140957193) (lf 900799095143497744) (lf 1140957193) (lf 1140957193)) (node (lf 516155) (lf 860285396368900132) (lf 516155) (lf 516155)) (node (lf 942183) (lf 765703203097755686) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 14698373275) (lf 131948912214040) (lf 14698373275) (lf 14698373275)) (node (lf 119310502125765) (lf 7748380183268449107976) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250155) (lf 9002983996548232970314) (lf 16846250155) (lf 16846250155)) (lf 3408215)) (node (node (lf 3020201989) (lf 131948912050220) (lf 3020201989) (lf 3020201989)) (node (lf 925713) (lf 7969759128750899150860) (lf 925713) (lf 925713)) (lf 112434528969722038816768052) (lf 107214597963800)))) (node (node (node (node (lf 1597573) (lf 837759151358033948) (lf 1597573) (lf 1597573)) (node (lf 7046750217) (lf 1080983764853276716) (lf 7046750217) (lf 7046750217)) (node (lf 51132995624981) (lf 8707836057283482812428) (lf 51132995624981) (lf 51132995624981)) (lf 7986896951)) (node (node (lf 5033517067) (lf 918844280247222307) (lf 5033517067) (lf 5033517067)) (node (lf 12148170901) (lf 9298140907827865796680) (lf 12148170901) (lf 12148170901)) (node (lf 12765696388745191309338) (lf 7305676355290286866468) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 14093889000144529899582)) (node (node (lf 12013756563) (lf 85766202163224) (lf 12013756563) (lf 12013756563)) (node (lf 97926681079912863791333380) (lf 990896932791222314) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 972870984980430890) (lf 7852597349) (lf 7852597349)) (lf 3375405)) (node (node (lf 121506572181645) (lf 7527055294175667142684) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058123378647646346) (lf 8707754990291166740488) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1135039063399416036) (lf 3342701))) (node (node (node (lf 1409392645) (lf 109964249595948) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422562) (lf 98961684168756) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12618104419557713788998) (lf 9002749779680795328532) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 13872528070710259515480)) (node (node (lf 42334217674757) (lf 1135019269370642508) (lf 42334217674757) (lf 42334217674757)) (node (lf 16577388711) (lf 1135024762163740756) (lf 16577388711) (lf 16577388711)) (node (lf 6241869909) (lf 8707745998485074772004) (lf 6241869909) (lf 6241869909)) (lf 8658034801)) (node (node (lf 1237015) (lf 138546786959384) (lf 1237015) (lf 1237015)) (node (lf 12027736542807803314182) (lf 7969624018563054534664) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 7748542345840383574084) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 1269911) (lf 9298059818845317169180) (lf 1269911) (lf 1269911)) (node (lf 130305886871749) (lf 1098953083654569992) (lf 130305886871749) (lf 130305886871749)) (lf 1958063) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 1135002774548742190) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452267) (lf 1080966172667183162) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 7969876226739257507860) (lf 1777753) (lf 1777753)) (lf 16980599027)) (node (node (lf 1171471) (lf 1135024766928781398) (lf 1171471) (lf 1171471)) (node (lf 16845856923) (lf 860285394758287372) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766861) (lf 8707836070477622345764) (lf 139103053766861) (lf 139103053766861)) (lf 3326211)) (node (node (lf 10330573015638421438472) (lf 981894675969933336) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 7047028807) (lf 6272631650169745866760) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 9003002007648207601732) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293511)) (node (node (lf 10805813393) (lf 9298239962830412316700) (lf 10805813393) (lf 10805813393)) (node (lf 16040681615) (lf 8117306059743079727116) (lf 16040681615) (lf 16040681615)) (lf 16443662515) (lf 963877532305375248))) (node (node (node (lf 1677795335) (lf 918841538850160698) (lf 1677795335) (lf 1677795335)) (node (lf 100617462112403) (lf 1117024657037197376) (lf 100617462112403) (lf 100617462112403)) (node (lf 5973286937) (lf 8707836061681529323540) (lf 5973286937) (lf 5973286937)) (lf 16980599029)) (node (node (lf 88520417976457) (lf 1080943082922672144) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564855) (lf 972882533879054372) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 8117450189224807006246) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 18143888187405) (lf 1117010363385823256) (lf 18143888187405) (lf 18143888187405)) (node (lf 118760746303684) (lf 9002758780282980319240) (lf 118760746303684) (lf 118760746303684)) (node (lf 68726792478765) (lf 1098989367538286666) (lf 68726792478765) (lf 68726792478765)) (lf 3391835)) (node (node (lf 125355399856260) (lf 109956800512044) (lf 125355399856260) (lf 125355399856260)) (node (lf 102157552558725185994768402) (lf 801717706465624076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 136905641320629) (lf 109964249595928)))) (node (node (node (node (lf 1597575) (lf 918820090991370268) (lf 1597575) (lf 1597575)) (node (lf 162734700527624) (lf 819750795330633774) (lf 162734700527624) (lf 162734700527624)) (node (lf 51133264076869) (lf 1098955282677825548) (lf 51133264076869) (lf 51133264076869)) (lf 16712130791)) (node (node (lf 13624254603) (lf 109964249694280) (lf 13624254603) (lf 13624254603)) (node (lf 1482901) (lf 963882476215369804) (lf 1482901) (lf 1482901)) (node (lf 138003542139083) (lf 765702103586127908) (lf 138003542139083) (lf 138003542139083)) (lf 2105535)) (node (node (lf 1220629) (lf 981870486713761816) (lf 1220629) (lf 1220629)) (node (lf 112713432342661) (lf 1098986074036666436) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 9003001993354556440618) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 270363) (lf 819740899725983772) (lf 270363) (lf 270363)) (node (lf 5167996941) (lf 8707773004689676255240) (lf 5167996941) (lf 5167996941)) (lf 1135039063399366860) (lf 3539313))) (node (node (node (lf 4630683653) (lf 13086916652) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 837769591886659638) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748167) (lf 747678908983590932) (lf 119311441748167) (lf 119311441748167)) (lf 136905775554777)) (node (node (lf 81000834017453136196747268) (lf 117660831105108) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1491124) (lf 1117024657037197396) (lf 1491124) (lf 1491124)) (node (lf 68725718605909) (lf 8707755005684329529380) (lf 68725718605909) (lf 68725718605909)) (lf 8657969217)) (node (node (lf 12282159251) (lf 918833285130780696) (lf 12282159251) (lf 12282159251)) (node (lf 13490512007) (lf 9002641686692668473352) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 8707773037675025088580) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 1564815) (lf 8855355975473992138780) (lf 1564815) (lf 1564815)) (node (lf 130305886871693) (lf 7231790286609372577804) (lf 130305886871693) (lf 130305886871693)) (lf 13577380161132323242088) (lf 3441021))) (node (node (node (lf 4765048839) (lf 900827139937992756) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1080973869248479296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401673) (lf 9002893894868871446548) (lf 5973401673) (lf 5973401673)) (lf 16846315739)) (node (node (lf 11745239183) (lf 1117024662070427760) (lf 11745239183) (lf 11745239183)) (node (lf 16980074653) (lf 105012756545548) (lf 16980074653) (lf 16980074653)) (node (lf 138553297944732) (lf 9003001990056021557284) (lf 138553297944732) (lf 138553297944732)) (lf 3293453)) (node (node (lf 10537361555) (lf 112155823800344) (lf 10537361555) (lf 10537361555)) (node (lf 5973286981) (lf 7453223270889304653832) (lf 5973286981) (lf 5973286981)) (node (lf 7181262891) (lf 7748542346939895201862) (lf 7181262891) (lf 7181262891)) (lf 3211601)) (node (node (lf 352291) (lf 98961684070444) (lf 352291) (lf 352291)) (node (lf 15973531790) (lf 6272640659568023879692) (lf 15973531790) (lf 15973531790)) (lf 16846315699) (lf 1135014318145765392))) (node (node (node (lf 4899151881) (lf 963877535123947578) (lf 4899151881) (lf 4899151881)) (node (lf 8929043885775664726162) (lf 8043699260418551283784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136354006221000) (lf 1062930883168501780) (lf 136354006221000) (lf 136354006221000)) (lf 141304224719085)) (node (node (lf 720655664502898824) (lf 1080943082922835984) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1441222253865320480) (lf 1062954526426628132) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925351) (lf 9002956955159259398182) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 10478164982626875817996) (lf 1135039055815114776) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118760746287240) (lf 8707628889501600137224) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129722466349) (lf 990907373722501202) (lf 62129722466349) (lf 62129722466349)) (lf 3408225)) (node (node (lf 6912598055) (lf 1135017065582231596) (lf 6912598055) (lf 6912598055)) (node (lf 133605361377491) (lf 882782499758440460) (lf 133605361377491) (lf 133605361377491)) (lf 1135043461982863588) (lf 117658683621400)))) (node (node (node (node (lf 1335443) (lf 981874339434151964) (lf 1335443) (lf 1335443)) (node (lf 32438613270539) (lf 900815588623450158) (lf 32438613270539) (lf 32438613270539)) (node (lf 48933972254741) (lf 7231862348601457147924) (lf 48933972254741) (lf 48933972254741)) (lf 16577880247)) (node (node (lf 13624500363) (lf 1117002671837872200) (lf 13624500363) (lf 13624500363)) (node (lf 16443154581) (lf 1135019264605585484) (lf 16443154581) (lf 16443154581)) (node (lf 138003407855771) (lf 7969795170742057713700) (lf 138003407855771) (lf 138003407855771)) (lf 2023663)) (node (node (lf 46732801187861) (lf 4295327768) (lf 46732801187861) (lf 46732801187861)) (node (lf 918844288368394372) (lf 134153237332072) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 7748515314347014651954) (lf 6778560549) (lf 6778560549)) (lf 3309875)) (node (node (lf 221199) (lf 981870486714056732) (lf 221199) (lf 221199)) (node (lf 7315497029) (lf 8707809033486695284744) (lf 7315497029) (lf 7315497029)) (lf 16175194347) (lf 3342709))) (node (node (node (lf 11074084997) (lf 138549404860460) (lf 11074084997) (lf 11074084997)) (node (lf 1351104630041640972) (lf 963870381587464246) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804250415255) (lf 8707628896098669903892) (lf 135804250415255) (lf 135804250415255)) (lf 17249018101)) (node (node (lf 86321394720901) (lf 131948912214083) (lf 86321394720901) (lf 86321394720901)) (node (lf 1531963) (lf 9298276025712291807322) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 9002920925262728740900) (lf 8389369941) (lf 8389369941)) (lf 17249018097)) (node (node (lf 14429905047) (lf 109955995140120) (lf 14429905047) (lf 14429905047)) (node (lf 14430036103) (lf 6567707497755597504520) (lf 14430036103) (lf 14430036103)) (node (lf 1108016365720617126) (lf 945863680867319876) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178821)) (node (node (lf 4362346525) (lf 981870486714220572) (lf 4362346525) (lf 4362346525)) (node (lf 130306960629901) (lf 9002677717688710758412) (lf 130306960629901) (lf 130306960629901)) (lf 1990771) (lf 117658683621443))) (node (node (node (lf 13355786375) (lf 100066497560630) (lf 13355786375) (lf 13355786375)) (node (lf 16107552912) (lf 1080976068271767616) (lf 16107552912) (lf 16107552912)) (node (lf 66526426882073) (lf 9002920916466635718676) (lf 66526426882073) (lf 66526426882073)) (lf 16846119099)) (node (node (lf 11745222791) (lf 702640709660016656) (lf 11745222791) (lf 11745222791)) (node (lf 16912957596) (lf 860278798225293332) (lf 16912957596) (lf 16912957596)) (node (lf 761945) (lf 6567806593440074252326) (lf 761945) (lf 761945)) (lf 3277077)) (node (node (lf 12550627475) (lf 1117004865827602456) (lf 12550627475) (lf 12550627475)) (node (lf 7047159881) (lf 738665112659066888) (lf 7047159881) (lf 7047159881)) (node (lf 15906726059) (lf 7969939306820854759498) (lf 15906726059) (lf 15906726059)) (lf 3277139)) (node (node (lf 1400995) (lf 109955995140140) (lf 1400995) (lf 1400995)) (node (lf 630801) (lf 747674510937079820) (lf 630801) (lf 630801)) (lf 68727597867093) (lf 95668450738200))) (node (node (node (lf 900799099506311300) (lf 1135014320964337722) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 29140480991253) (lf 963880277192114248) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354006221000) (lf 7231871364596804927524) (lf 136354006221000) (lf 136354006221000)) (lf 17249050845)) (node (node (lf 5570256915) (lf 8855337954478412857360) (lf 5570256915) (lf 5570256915)) (node (lf 680003) (lf 882810541465698342) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1098969576328986662) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 121506572230805) (lf 900805692213264412) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233316286277107722) (lf 7748515291257270468616) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091627) (lf 990910672257384536) (lf 139104396091627) (lf 139104396091627)) (lf 3539297)) (node (node (lf 127005875364007) (lf 1117004865827602476) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089988771729391762) (lf 8707754992490189996044) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1135041812513980596) (lf 136350381572120))))))
set_option maxRecDepth 524288 in
private def p21252 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb617d832c865f0bec19743f585fe0fd21f7c2ff07dd1cee39e873a834b1df40d246f58efa1bd2397c77d0ee11bae3be86ea82ab1cbc0aa40058e5e0012382c72f0e091b6639786d88e431cbc39046cb8ee61b2a36bc7730dad1d863b987608f0b1e543c947138f2a1c4a391c7a70e451da63d387688f071ed43d9476f8f6a1dba394c7b50e511c463da87108d1f1ef434746cf8f7a1b3a3b6c7bd0ed91d963de87648e4f1ef439347818f221e6a3acc7a10eb11b4e3d086d28eaf1ebc3ab46fb8f5a1bea361c7ad0d851d6e3d6875a8d1f1eec34744eb8f0613aa37dc78109d51be63c384ea8def1e1427541a58df60692376c6f903491b3e37b81a482ab1bb40aa40058d9e0012365c6cb00091b0e36180049c730f241c74e3780961d2a161c2e705850dfe17e837e87e70bfc1f94d3b839a34ea191c301064538360ee8e0c9b670c046d9432586020c9270bc1df1c2d378e29e8de283d7076c0f54e358d7236326ebc3051bad36de17c8db69b8314646e0405785f6015a6dac0471b6936662698d9884af0bc412b41ed83b607b2116c1df045908c60ef8230845f077c117432186020c8218ec30106390ace17782b287f70c1c1fd42d185da0b42103c1dd040d080e0ee820284130774104423383be08ca139c1e104e509de0f0827688070c1c20143fd860e0ff2100c1dd04010d06181834084f7078413d427583c209d213cc1e104f108d60ef8234871f0c141c74401860e100270ac5a30f6136461828d909c07077c70145098a123852299c1e10a6538ce0a48e318ef21b9e3d386e6840b14f410247078f4e1c1a3b5c77d0ed51c963d387249b4b36941344cf18bce0c443a3879c986b30d467840df8afe161428540db81be036c011431185f20c420f7c00f09e607ba69dc6b909c933b66768407084210746264ced99da10542088c4e99db31842148d3a986b38c461a842919d938c620a8411186538be2608dd49c5b105469e4e2b8852105469f4e2982ca034c0dc47678d6238a41f6876d0ede1ef43da87750ece37bc0cc84329bab07346ea4e2982a619341f6848c9c1338246538c1f081e32aa191c0410645389e2d0859f0a1538963bc87a58f4e1e92711c1c109821392710c03d00f937de2958df69c3f315c6a584091a85387663a8d4f082635e270dc6930d321a1a67bc6210672112a678cc3919ee104c678490192a601cc4804e198d7a373c705850a9bab1ae42728dd505ed385e18285690a15385627d8017040d36ce0238db28e1b1cbc3864325809a0c92709c00f002e01f2708ce0b1c19383e009807c9c1b01741034e0b8a7614dc352426983b209a2704ce09184a102c6144e09884a104c6614dcf8d7a373a1ffc30707fd381e29281ee9c0b00f40404e038ad2027c119430d8b5a16a4285422585f20c320ebc1d701120892054c8f9134a02a44f64e019c02351c1aa8d2a9c030d741a58d589bff0d7428883109bfb0bb42e585cf05a11d1e3b987469bf703f401a8285082a36bc3a8c75102411b863b986e083d701140f546838d0617ea1d4c2f9075205c46db83311bf31d24371c72f0dc537de02681ee97372e6c5d58411170537d627b84f90cc137ce27784f10cc1365629e8d949be31a7434d869903fe0acc0da82569bdf118c27242f58d5a0bd26f6c2f9073e145c18742238a3215540eb80891b82088c38486fc9bd7033435d86a49bd3051c21081208e3b038c12b41f18f5a1c72024c1db053601240f84de781b203da6f2c45108b6255a6c6c2e51b1908160ee806904a608126f1c2a91b293786228845b12d5377e2cb802302ae06e238bc7bd0e2d37760d681b701ed1bc63da86f0819b1944327850a8193032400480cc9bb707741024d9583ba36526ecc151091d368e0718da29baf025c1c74dd58e721dee3be877a9ba701140f74dd185da19746e7c59f0d493736176865f0d4914ce2ec811304ed0cc6141842901f6048a02bc53300ae0cc26e5c6550d4937260c980ca9b8f1e3437f4dc58eca1ef43724027804e0e9c07380b49b87199421385e89b83074c018823d03d136fe16581b89b7b1d0c3c6c7a10f1903be0c480ef018936ee2da857a9b730044004807e9b6f146c01b8429062536d628284f11b670eec1924db1882a03f40914daf8a3a0a140f44dad8c4a04fc2244dab8382069427286f70f7a1dd23a8c7010dbf1e4436f46d18ea21eb43684da9826618240a686331b4f1bac3be87a8825b194c2534127825a002c0934085812a0312041c085000e020a082c105020606e26d2c71d0f5a1e626d1c5af07a90c7e180831e9b43019c011474f8ee61d3a6cec7ad0ea11d2e18083248d8b1b143a5478986023672384c7ad0e111d7e14b82bc8d931b243af475d8a5e0cba363c6c70f111d4e3a987a10eb9367e18083229b3b149c192475583b607aa366c6cd0ea907be0ed81ee83e736745e8412b83b607ca084c109025536762958bf68db71e5436d4597827204f401145938b2e13bc2c94d9b827604dc0114d998ca6365e0ae84a69b2b01a410347b187020f520d1c1a3033e192c16186690c031c9c3de87b085ef0b9417b45fb8c0213c42fd4d9388ca118c228896e9543257c22d8aa09b2305640ae838e9b1f0f9c47c48ff87be23fa015cd8f1b22009c0158bb29b23363c59c80311641363e014802f006a2c8a6c6c1cd05e9) (ReplayFast.packedGroup 6 0x144417682ef0b9e09d41498af284cb09945748b0505262c5a2dfcad70b7d3b1e00880c695af3b1c56b8ac58412082c0788ac49dcb13c427f859496070bb41788b029d8f08341044acb876e2b2a6e3cdc70af50cbe029832e95a32b345808ad0960f18a45834b1381f603f45738eff15d9147627b85948a271474289851115d1147658a851f15e50826104851c961b13dc2c64b0b89da13dc2c8410785da0bbc083827a9613369c0a44b0785de0aea2fcc4ff0bf12c1617682ef162e3bcc5894b03812a08d2104c2090d4606dc1eb4b0185da0bc42b4809f04692bfe1ca857a95432a84763895895f7001c1904aa1885611645504ae38a1e0a0c571474d8d921d32571c5c31e112b7e3b0870284130bbc178853d00d20822565c55d1bad147628e8ade9583148c3a545bf85e2096a28ec5bf1e162c342148aff1582148c5858ef109de109c5838afb1dca2c2437f878d082a2c0c77b8ae30a3a16d42bd8391074e0e545658b010922375a560c5bf1e162c342148aff161210845828ef715c63b9c5604f0180be0d02772cafb1dee2b8c01a8edd04fa3c340f44afb9dee2b8c1768ee515f608e411b8b0b15961a1457ec19305bd16fe77b8ae303a60bc47858b0d0b7e0cc47728afb046e096c56580f11e0516fe7858b0d0b7e3bdc571851d1e0200d476e827d0e061c04370878115f93c362898b089e170a6476e4afd824617a43318afc9e1318b421085e695bf2b7c14b8edc9e0f16f412e4f05877a1d2a781cb09158308445604ee59dee2b8c7758ef51dc92bf60b582ed05bd16fe2e185bf15f93c0607e80fb16062bf477fc2ed05de044c2ec827a9dfb01041904efb808e1d2a2dfc2ed05de16fc2e0827b02262c0a778c5551de22bea369c6d301693be61de83209dd70bb41788eea9def0a5476e4ef585da0bc47384ef38b9e09d2778c2ed05e215442a98235013e2c02369c6d30dfd3bbe177864105713bb617682dc9dd702541164ee98b8e04041f84ee786da0c8a772cb0b047a2b2a771c2ed05de09d413984f1001604aa770c5c30bcd3b7e34082dc9dbb0bbc15b4edb85de0bc476cc05d040110ce22f84329daf0b9c325868e8baf0fe422645d38bae174a76ac64b0cd10eae1d58c4e9b4306e47628da09da7059c32f84a68ccf1aac33340d381a603540114ed18c460aca767c613026a0a9a219c1330c1210ca395c7250e553af628f8310951304c430582a692a73af44b4846112a525be4b78a889d9b3b3450884b513193b3625984c7130d25be237896e9d9704fc226491b8966246a764c1c702992a267648a8908e22532764c45908b6254a4b7c46d08ae25ba763c47115413b16088810d03713b0e26184c50962272a760cec10986131c4894ec192c2131448d4ebf88de11945424ebd88da118c4a54ebb8986131425e89c49d730bb40ad81b89cfb03842d18e7c9d6f12fc75ac4651ba93ace35a85750c9212cc3344e878462169c7434eb18b5e038c1eb4717839a086c326815305e60b0c39487328e1f0254125c55f0461066e2cd821b04861c3c38987170e6e092c0cd8e40891f19342474e4d899e3932754cea902c209ca757c1b505653aa62998ea904e93ab62b382329d5706741614ea98bae129a751c4bf038e3a8a753c10704e53a9609f844a9d471194333c4e51bfe199a750c307060a129274fc16103713a7634886951d3712a40d883d49d33010c0624e97836212a2385c6d90e911b2e365870a8d8f1b1c3a04e9588ca34ea749c10502513a4601e8dcf00453a3e6e7807c9d1b37fc2724e8b80820c7a744c6e70e6a0bda743c56907a93a1629c83409c630704232811b1c62388a741c5890b793a0601e81289cff14a40f64e7d866e0f5a73dc33306dd39e617b81770dea1ce26efce690621056605f8dde82af055c0ac80229cef04c40a64e319c62053a73ac61d0d49174e2e986a49ce71a7c12b4e718abe08ba737c6ad1cdb0bdc33487830e653936329815d1c9939ae023831e9cd31c143a44e6785ee1bac0a64e658cbe12aa731c613026a10d2730c1530c9a0b0a5f3cbe7047a3442247c153091d397e02e8dda9cbb148c18e4e5b8266053272cc6850b79395e29281ec9cab05742544e538a7a0d02728c1b101ed393e0a884bb0c92123a726c3810951392e1c08da29c93059c32f84a89c8f0ccc1e94e4586660f5c34f844a9c8706fc720c6b705ed38fe2d285bc9c7b036470a4e3b812e032a70fc65309511e5e39d87968dd71bac39c4e199b9e01fa10bc35f06c2085a708c4e50cd237fe3c187768f3704cc3cd4dfb818606526f7c70d0df137a604c809f07a9373e02c805b0371370e36586f69b5f168c1eb4da9802201f2678c51b19e11ef63c084ea8f77168c2de47b58666112a3d9c03f0ea91ebe35587ad898e13923d3cb39082a2d8a3d0c1130bb209e23cdc6e702991e560ee8e188ecf18243b3479383ba38423c8c45f1b511e1e6768e1e805300a46f4477d8d6237ba3b9c5151b851dc60168dfe8ebb19446e742f585ca0bd239ec1d31bf5088e11e8222875300dc1d4437d85f61d72198c0351b5d03be01d80ee865700dc198424b85d6092a174c2fb06550a9e17482a684930bac12442fd85fa0df2152c2e9054907a60e981e884d70764135426783b2099a179c2e505e50c3e17c830e86170be4185431385f20c4a1f8c2ff07e1)) (q (ReplayFast.packedGroup 6 0xd5419740298b8203f438f81f10dc21d843cc80290bce18a41f7437f89da084410782e306fe321a1bec3f30e9a0df20ebc5550476075a1f7c5c101fa0fc41f9842b09060d041c7847d199e32ec659839b06aa29ca1a9c3530422083c5e0837f8552081a1bdc20f17810d4e1a98283050a2f121a9c5c101fa0bfc107821117822f145e982071bb60764150824d04d22f0c0f887210aaa1e6437c85430bcd0bf617e8b37065b08445ea42fd85fa33741088bb085fb03f427884ef0a1a0094005800905c62d8c11e82e91b821bf438186ff0eb61b843c6812302d605c45d582fd16f60a44241838f09b62e643318553073615f217ec289074e28ca174c27f16f60ba41068b6e85d309f402842e3874e0d8c53941d587360bf2028c2a904ed000627884ef09da00940058009000e0b8c00080511b16336c60b8baf03e6370456f81d483e7002c13f82e91a520aa41058cfe83ab03f4004800703aa10ac1f883ef0b8e120c694838f051235bc1cd8a3283ab0d041a98d5c80a303f428680250b8201446c28ccd181a2e940e9823d050a111c19883f30e061c0424186e10f0236c42f4877302d6198c26d8d7e80a303f4277850d09da00940058009000e014466c8bad182a074c14281d50ec61b8c38281211b620cc4058837e83ab170407e80250012001c1f883f30856120c1a0838f1ab635b4029808b000901462e080fd09e213bc28684ed00a207cc599828503aa001422383f107e610ac2418341071e2ff4602837b0659111e14281d30ec61d6c37187050f32048419885e90af20dfe03b8a7283ab03f40298bfd068210ac1f887630dc601bc0904005850a074c2e080fd05fe1b0c00287990ec60dfa028c0fd05fe0e645af844704fa0a0c650827704f20aa415f82c5190a325c0ea80510aaa08ec04486cb03ad111e1cc8b5f0b8203f422383f10ec61d6c37187991b6217a43b9816b0cc613746694447873210ac1a0835319690e662e080fd03a608f414283310dfa1c043ad878106ff0fc42f3842b0c5211f2171cc7718f230ac5a48bbb05820b8c215834118b20d4e1d3832d86a229ca160c28105823124154820b186d0b8e11e85c11b821bf4381875b0dae0fc40018026858309f414082771891000622783eb00020d042158dad065a0b045d682e31b150cb660b8b3305c7051c17142c181fa0cb40a38baf05822d7a196c0fd05c6336c17487511b810ba613e827f04ee34a2171c0fd0b820fc43b186e3024209f4141828504ee3282000c00117fa32d46ad8d5d171a08f40a3873c800303f4216800106a62eb45d78b5f16660b062e081d3047a0fc456f8330800310b422783eb112629fc4a58147175a2ebc5af8b33047a00043818330800310b422284470d3e06d43b0874f07b20cb4174838f0002139c24183f4854718947654273807207a20fdc0190195023e17682991dbd0236046808f02ef08241068b14811f02341398ac70546023c567827f04120bbc178817715b60a641604177811e2b3c0bb8acd16022b4407d851f00720be410482ed05de0bc42e1822d045e3bd4043855115b207ec1cc83c5147907ee0ea81f903f6370a0bbc27f04120a8c171829915b608340bb42e384120bbc17882c1945a07d450a42a3884a107c2148ad515a62b6c149c2990c821a0a110c1bf1cf105de07d851f00720be410481d505da0bc42e1817706620a4c0fc81fb03ea286410fc21f0442370a0bbc5c301f61bf4381870103e21b843a3878104d209ac195812106220c4c2f485e705460b040de8473099a1aa40bb86330f4a1bca149c2ed05de0bc451b8a170436276213dc68104f50a4608085c707e50a3629085fe84f714841db82758aba1652139c20905e20834562825a84cb1cec3d5410784d61c8437c408d811e2ba45738edd1592041c176827d052e0a6456e8af901f600dc2e182650f3a1b84091816b011a0b7a132c51b006e0bb42f4866305be05ac0c9812315e21b7c3a2839d0625023657c85c30a3600dc07d827d05f22b2410482e30cc617a477587990f3a1e7c57281f10dc21d1c134826b024604841898131058206f402a86cf0dde0e740bb405583aa023402a8004820f09945768107052e0a6456e842915f10996209840508222b745778af9052e3bba083c2ed020e2bc40c982da820f109456e8043020d042627784ff0bed041e0c68108811f16fc1468ac904e6023c1488af8811f16fc77f828d04ca2b24139827d15d2023c0838add05da0bbc13d800b01f2006457684110b8209d458385e684eb00dc208879d0dc21d1c0918db702d60e44065408f9dfe2bb420885c104fa0be427f8b0315ca09d457b8293011e0dfc2f487990eb60fcc2418dd715d6155c288437f9dfe2bb42e0841109fe2c0c5728a03011f0e441df83b715e22bac0478557090a0fcc3a9837e9407198c77245118412075437d853115e509d613a829396260a4a13ac27505270a3c56e427589fe3bfc57684110b8209f4149879d0bd2198c13a42938b820a4a13ac2ed0cca2bf457842739dfe0bb417782f104e63a9c13a801909fe173c11a8ae505ba2bb45748add08261a74176869705e20b6c0c98d9915e21a1c5658aeb090a2934512821b14050a4e3a38293072236da149c4130ec21d1c1f98db709060e646eb8aea851b0a34771426584ca143c28d8b1484cb16fc1328511163e) (q (ReplayFast.packedGroup 6 0x116c5064a03830203124e7c2ad040d271604981810195264e165823292e7064c064493580320312497cec5080524a608e898292370e7c1d38bc685ff00dc21485c319e1040617f81008f4f18743d3478d88de1e32184c6a90611245e3558ea28ecf11643b347939db61e4a38ec2f10e391c260e0870887e3147c1f845518a421542294c2830a510b8e17682e2921311c475f48938a3e224a2ebc61d0bad23ae0df82f48ee30be43b8433183a60cc2451c0d91b5d224e01c830e911f07840ef87f985ba1fde17087b982b60b423dbc047076238ea3d5c491071d1e9e28385050b2e008c19d844a8f4712bc74a479f80be0dac702478f8c4a3a92184c46306111e3603b8ec88f171a7c34d85db1c4d1dce7008b8b068a2e023aac1af03520652031c06303711d4e1f183e107b624223a8c1cf01aa06e239ec423085231ca1a8c3510ea21cf41a78b848ea31d441a8c35b06a11d4639e8b7c8e9f0ad4101474d8e9a0a0413f8c5a8e9b31141428d228e8f1d1c694828518911d1e140827f18f10d461b183511a591cf61ac834517191c8606c81b88e3f07140a4470d83ba0c0c29e80cc8e1312d427246ff8fee1fe428546fb88b6233237cc6f90df628bc08c89428df7047c08d89348df3243c4c9811d13391bde0e086b91cf10fc601c83f08de7025411946ef8d2a1a6c34346d78d761912367c1cf0d9b030c6f346cb80e623aa341c1c102e90c96295832480a3173c028466b8a42157c2a846658eca1e8a315c64106fd14a607d85c31b4a2b8a0f6c52903d9179e70385bc8aa31a042c74291831a3a62135c1f103b21bec13585510521171e15a847a824300d409045bf831a14ba2bec523008e3be22b7ce890291011602282950ea9155e2ab89ce820304042e381068aaf12d455e41918322049a297c29705c114762af82328a232acc25a89c280bb017404044e78abe163a139c51f04e507b614e81ec89b7011c2918f04899b071c35884e51c4a18ca23ec133038e116c35584479c661392216c4ed0a390fd62918e3687e30c4c734827287df173c13c4127852e049a17ec2fd096a131c4b9439b925212cc49743998d6e36321bfc29905790d4e292829503d90cbe01f8e06865b1aac3354329938a12cc4df431b8d5a1924736431980d2394a184c4bf0bbe1df4712862e85fb246c48b42e38d7a372a160c1a71ca10a4615f823284ef08dc5bb426984d20a041418b3884d32cfc1428b5083e71afc0eac645034b1a7c2de41a38ca6128a014c55f0b29009e2388956800b15a41c74001808e0104026804b00160024003830909da143427784f10a4e148c18d8319000200a420a81a3004e2ec43d38b3705d208f46e086ff0f1a001427483a71b7500166e086ff0f1a1bf43ad823d01fa00145cc838f09060fd421583411d6208346ed8b6e804f001c004800b005210540d18027082a0cb2013c0070012002c014840f081210540d184ef03aa337466b8cd1004e08ec64c8231049a022e1078c88804f2be4277850d09da009c65f838f092e083c0d28c88804f009c36c878f0009009e045802683ab001c004800b0052105410881a389e213b46c58cdb182e2ebc0f981a2816b022c1cd80b48347001c1058cff1bb6091c12682231a3500a627884ed005231dc63c8c2b16922eec160820b186e376c123824d044630f202ac48102da1afc352402989da0bfc02a8b4b16722d3459085c10052083459d8ddb048e09341118b3c80ab13bc28681a300aa07540ebc211185d075627784ed080e10341088c23184e30a41c7849715ba083c60d81a5840e376c12982af0d4a190c240416f82ba12aa0b6c4810c3211e202ac16d042230bc2e080b71b3a1b343c5839b0aa60bfc02a86f70a62306c002823b183a0934118405586c6223a002c5530b6a2bfa000c02500160024000800500aa05bc0d1c211176505be171816d842230b205bc08b0aa6075202ac4f109de143417f8b4b16722d34590823d0b8200a46e086fd0e061c04384875b0dae1e042f486630cca2d1c02a8b3f0522120c1c784db168605ac045839b016d01561448279057e0b140eb8b3c8053074c278850d04fa0a0459f827704f20aa415f82c516762cf429885551bde075a002c4f109de143427680250016002400380fd05fa1704014800516c22c8c02a87630eb61b8c386879902da09f41418b5104f20afc16281d7169d05b65b085c11b6217a43b9816b0cc613745ae405585fe0fc41f9842b09060d041c78b5516ae14bc0458553073629cc45183291b8500162e080fd05fe074c1428005166a01541f883f30856120c1a0838f16522cac2978553090a13ac59887810dbe17a46d881438cc605ac26d4055850a074c3b186c90eb61c143cc83310bd2179c2a1856f09d5001614281d30b8200143b1875b0dc61c143cc8db10662179c2a680b114e5001602a85c101fa0fc41f9842b09060d041c78b8f172e10b40458ba7000a0ca41cb8a7280ab0a142e080fd0732370437e87030e021d6c370878107e636c42f48f090ee6120c0b5866309b62e8a014c50d09da0d4c1bf821109de143427682e30b8203f417f8af519460a0c014826904d60cbc3ce85e91e12179c354864b0c5218ac1f787630dc636c4090816f02da05c40a186690f6e1ee439281a503460154153432f8b8203f43a7876107e210ac1a08cb70a5e) (ReplayFast.packedGroup 6 0x163a5f9c69b0d2216f23d0c13f0f1e36b450687a0959303f407d8d1e943310a41394767895e1d9a269c65309a5283629e8ac88baf04e42eb41d986063682083c1d9020d0666506819914310e4e5f9839296a31ac427249638016004c04047ff9b26258c5a846fb98fe1bec3ff4c7f88e2116437f496388e2258a63bc92508de27ba639c92508b62802493c45108ca249a60ac50b0fba116c41c4be3876a38ea5e3cbc7047a08ec6464bc797c608e45e34c07919623441f688c0966b336459a8c1487270e4c1cb83a11a6d0e4e5fc8393180d319e00680150101316e199878e880b1e1c676841f080a31a262cc99d096a299262ace030785312e0a686eb05e531261ee8a729867027424e8168984b35f42098c7897cf30945f38c2e984b10442148c24800705c409180030165308660f8c33041a314a5eccbd9178e08345fb4bfd99de32ac1068d4c975b025c1db80ca9187230c5d64b5d9baa25f2571cc2116b914de29b820292db2b8c4b3845112d92b8e2328ae2967b2c9c59e8bfd171d2cf611e8b3c98072e945b4820d16b52ff611d837a964f2ff45934b3d84162cf2111c22316e5230e4618c9304762f325fec23b047a2d3a5f9c395074e0e7c5f94bad9a22303c11b8cce96db0e9c1ca8c0296c32d8467e8cd904162eb25b0cbfd16c208345b64bfd84222ff2622c077029930de204841b1af12e862108419080e318a5b5c42308162e825aecb6b16ba08345d44c219842082c1088cfa98532f441058bde984730d41058e08964b2c941068b3286f70dec5e84c2199a6083c6414bb9986a082c5dc451f86060c041b9427384e6147c01c8dde97fb2ff4643489384e639a44494c1b8a6e376a5fec20f19b12d065fe8b41168a10445a64bfd97fa10a42098ba097fb2e2420a8b7e97cf104c66441fb801607ea5baccad18fe083c5a94b6596ea08345b24bc38b8217a25dccc35041e336c7158c2a9763329c60f8415196109962a48264975f24fc2328a529723168c5c8489b915622441ee889a91570f6c1f088aa97570aec14489788b4f169c6eb8ac4973317cc36b4b9794e6118c53d4b918b5e0972553c54d0a962a9a5c7cb8f041e084463e4b8f992e082c67348b39b2622ca593cb2704722c8a59ec23917ad2cd611b8d1884ef2cd413b8b60918708e45f348b391861164459410b83c2042a2ecc5d91679297e52f83dd07c229425c6c4b515312e2e54d84c1136d2df64d8846512250996359826505ed2dee76283fc96ef003400d80ca96df318c2088c508d07054425a868294bf297c1ed8a5696af0efc07b4b51955a116c4b447978d6e16dc3cb8e40969711c42318962969302ec0608d9a968f08dc6654b43835206d407b466786060c041b846318bbe118c25f866684cb099431847ad8d5211c43d64b3f99ee142a4cfc4b3133d23de59f88f68217042c0114b3f87ba23d259ec11308012b761f383df14bd042e351810b15b91dbe0e3876e92ef2af44bb4b3b886e0dca59cc33308f52cde616828319452b1606c83d2921f0a0462540d58d662b12035c0d500d507060e681c1038e243a598c4b509822a02536c78f12dd27d635a89f49347268c25a8a6c889711142254b2b812602440dc4b29808e0312583c6a3160e2b1c6df4b218ac608c258fc09b0371258e22c8962962f001c00880ca962712d40a88daa96130c1c76988d4960f158c1174b058c1204cc58486329607016c0a04b0188ca11844904aff905e20b42854afd83ea3b3a223c6ab088d2be625f8dd488d7046c0e284cb05ea1cd439c86e70dea11aa3cac6a30d361a7c713879503be07844964adf957a260a496caf9056524a64948adf125904060ec8100888f071c232811d097e111a57cc1af05a12b6e2ac858e93eb06f427287790eee1b9c378846b95b60522234cc67080a3152233c46713ea24b42348a0688cf119c239846b13dd119e490846712492bae0e281190add11161838303088924a62318adf12491f763ed87dd0a1524760c180ca8d130a0c64f463588ca071c08d8e331c450d2e65a834b1959047e494891d124a047c486444b8b2e112a1d5cc6f07562ee2318c6350d1218c2569c44b15d61112563c09904611e36098878c93af3714764491782662b5a184c1c70612177c3458916829f046c0a744d389a63952055c0ab12fd25e609f82b2865b3a34196492993ae24a44bc49d78232046c4eb47478e8e2b4c57c8cda82f305e45634af985060a146504af78d5612fc2724af5839e1c82576cdc502992bae09c8400894712a4251816107fd2b9e304843495a71d1c615474d8e9a2b4a3dec7bd0bd12b9639282a686bb0d741aa8ca495c7116c5554adf88ca11c45034add821e06e23b7c4710d6205346d3862e84d30d6c5d6419988e228320bdc76f0e6505e60f18269169a09fc5bd414f82f2065c0bd414b829e06640a54adb833a05d256cc065040d2b5e0e28e6695ab0a0c60e4ad3997230841418c9c9407024c50147a18f420aca48dc91b195e0e845e94ad1852a1eca2bbc5750aee29f2567c4cf0d0d2af62638dd492eb2af44ba8465156d2b360b382d0959301a46ed49cf80ca273a563c26916c52b1617b82650c652af6238846312cd2ace5c88baf06922e224a9c067087a0d02484c90912a51cf6629873d18f129360048011010128b6320852c943311644934a0d925a)))) (q (q (ReplayFast.packedGroup 6 0xc146f44e25803a031a702c57516c13806157820686f716441c941a183420dea440c7251511207640682a31039068e182830703451f1e23a84458c3211121f2c7c706020c0c70983e506e622021ecc5af06060c1407183d89bdf05747504de98b460f42462c47108b637a44628619116d21861818307026204cc4304de9889e116c22288b69bbf113c6ea486190c20a8c45b4dd388ea33ea6e5ce6b009606526e2c1330dce1da438f840f0861370e0058009030a05a26ddc6a509361caa33dc67b0ce21a926dbc3b307a9121e24383e89b5714e43128f009b4f19cc21649bf8962131425e89be95d314e430c8f0085070a0c5744d878a4219122acc5590ab61a925fac39d074a2fd26b9c47102623b222f2c76915cd0cb62f284650659311e6388c270502311a196c4bf065935964e08a67157a2ae26aac49109ad17e627785f8822725e40898dac9a6b17b42f8850a98a304cc22d814d1b8a10c220ccc5708323142690c3f3194d341e1d08033061d32761cf8c9c995f33ac3168ce2993b0e5469a4aed8c32112214dc29b193a0a745764c9d883a10a46364aed98f2107c6c343f986060ce409c844907f2142a4ebc45f02662bb4573445988b204cc4eb8ae680030c7c000831c985303646944bfb97f601d403b88da97f7239c039892092f318944bc4ae995d232c258fc3331a4502ae05588e68ad3159424b838e8463027c2b482308e57174420047298922100238dc4ef09fe17fa2c6c4f10b191c661288dda84e30364722833316860dc41d88ac484431ab40a884bb0441092630f82b304e20af20d0c2111851067e0fa864b043609240cf81a105861cac153422d845a026604c8b1e8493086c32582490e361c6439287291d560a9a5e3cbc718320e7c5fd4bf986da3a2a3f9c7f30fe2008a5e3c3a1074e35525b6c55d071d2c5628184f50b291c2e38580b295d3078c1418d2104fe315a561c3a7073e2fd21cbcb6d181e0e5c6b2452b83be3272190cbc71a0e32bc11b8bf8809b0134295832082ef2b0c0bb8ae895871a8c34b82f1162a2b0c1978f06962b08241078b149a830a5c0464105820a3a02234c46918de35242098d7288d311a420f84091a8136962388da1826632fa6cfc9b1098e2a7a5a9c01116a50cb6355832c9adf03f420a83f38b820fca0b0c161022916b617885ad0d4905960b28d6e9ab7120423d83331ab536461b38d909ab7356c1eb4d9d8cae142c1c584a88b9b172c2e68d969a3334641b74d9386e612026c8c5270639362e2d5833d07ad344618285211a2102de34a8693016d346668c874a9adf05840114d6d839e379a6aec3d107a61a7c6adc1b5089934de1e883d30d363a5a32dc1671cc9195e32b865b0a1534a62d183d49a4703641eb4d1f8d3e0f2c2264d1b849a283268cc04106e934462ae850a8f3b16e435247618ec21e7267fc5a319fb1afc2de4cfb8d7e18643224b5580be2d525a9c00900f9010e0218b5299ef0edc661c097018d310e21b83fa983f024404b83d496ab0da4040403f807e020259fc301062a2cfa5a9c18d17591e462d18de904950d76177861b0d490d2e0e180730f21001604f800485070a0c1428281188502ae05680aa86930d241ae834a86932d7c5a9834916a91d661668eac8507307c1418c9a8ba317542e886a48e87103465346018822330a2e2c601058516ce4a4807311f1121e3ac874286fb172c2e486a485cb195416840538d72073417b87350f4a18243198cbb02661bac2a386090d72073417285b31baa0bdc39a87310dce1da4347871f15ce10cc2e2848701fa014c1be4cef8c2e18542854cd98d72072c2b74cd38abe1bca3dac60908be18ca368c619016f0ccc3da81b507ad02d605a86d1016d32fe03986eb9d921bac71a4cbb8266182435982f70e6a1b9c3b487a50e3e10cc20a862e95cf04cc22f8ae6997316bc6468da295a7194c327869908ea1b5c2f88ad306720332577c6bb0d0d2b561998eb085731af42d18e8305711d765d982831789179e56a8c8a857303643ae88a30bce017c15c85a307aa1af42de857f1b2238140e7868503291d7607885e7857203642d183d511461af40e780f70d9e02fc57785e70b461d7405185a30d7a16f42be8cba95df1a8429c8aef1b22375c0dc8cb31b312bbe35e855d0b790ae62d186bd057216f23aec6bd0eba1a943298dd68573228c19a83331cfa0c0c2d180d907aa1af40e785890afe161415c844f1972142c0668aef0d4a0bbc15d8b1b8bda1b5a577cd910d42174430f81b91b32050400c838e8573228c18183350b0a32e4066857f0a161af42d181cf0b1203641ea8d91066639f415c8d99071e375c004801901ee381c1b58aef03721a9430f814095df0824577820d16350ae64518303066a161465c80cd0afe142c35e85a30ba20ae43524cb98b46228c2c480d907aa15fc199801b071e3664283801f07fd09160f282448573228c65c85850572136c65f42b985de1a8406c81cf01ee0dac16c86810dae0ae265fc0a31ba632ee0c6808c9973168c65ac6bd0b7932ce2208067068132b629c86a4994b0f1c1e185231b3d328620584231af91cf66128e2b0e7932760ee8256991b380c12b4c899ce60aca0e4c1c905ed321618283010a0213cc2c783c0984b30946a94c8389da13dc2c7405980fe016402f83d68097012c18f4c7f8ab6) (ReplayFast.packedGroup 6 0x1fba0d1c01d07ca0ad41818307054607bc14387f515f2375440284ad095e068c3fe428786020c0c1b981c503de01b417987350dce052c0a6813310c2047442c427780ea1f0211ac07700e61f220c7c0170602003c181881c82df0c041818e1306e50496180830306a103463e3801c80af2c9c13b40218d56139200ec307060a05bc32d80d1003a071c34186b103de0084180800f0606015c092881b0a120a743be87790dce1c943d286330c5e33b423d82a3101a2a241078d7280af05bc16b805682df034400e81c70d06015c143816f03de21cc4378811031e222c43c84af0efa1de43738149023a0b6442940d18d061ac400e816f01a221cc31a818f803a05bc09881330b35034618383050cb61a0c358801d03de0f6411a818f117621844258b1301a230ea11ac6830d6200740f78301060638c40368d930091007671d816f0fd6015c16b8057003a222c11a829d117612d440d429d895e1304410423580ae00744458683046a0a740f786b10efa388c0e587c2853b1a0c0f788bb112e206a11ac16f0fd61de43d2868303de1ac4400862f0fea1a0c2f187e305aa015a00ec2870042005c00e800f0fe5063e175829c80af0b9c02b818f0c15015e0c780570a0a13cc2fb80210602003c1838235068a102c2e243458042003c1838d79084a049463442358042003c1838423082210a40928c62831f0a1c0c78345046a37bc28284f30bee0c0c1828307097e35e471b8ac51aba301c1f38c850f950d164578e37190908d60b786830bbe08d443f418f80ae1a0c256818f0bbe10a4209418f8a0a13cc2fb81ef06060c141838345031e35d21a2c4b7050e05bc18283070689015e143816f060a0c1c02b8485068a1a0c25c85df1c7638dc3eb83e711b112e628284f30bee0c041838d43096f12e41f68e3706060c141838e3b1aba12dc3e744b986060c141838e3b1c6e35743e884b787ce301a242c0571bde08d425b405780ae141427985f70d060c041818305060e182c33384b7090a177c4128b090972178469e448586020c1c6a78d43090a20842658b08896f141427985f702de1a0c180887f10f2177c25b8d4e8ccf0c0c1828d368c1705bc182830709ae196c71d8e370f8a0f9c43d45e187da357446740578a0a13cc2fb868306020c1418380571a5e34e42ef840d082a104e0f788051ab2071c3918e32868b134432d886e80af141427985f7060a015c0f78d6706060c14183818f9aba11ea02bc4130a0a13cc2fb868303de0c0c18283070bbe17842118d310822182c6ab818f068a341c402847b0e7e10ac1518d590d8a21a43bc80571101104e010800f060a0c1c20984110852049462e44138a0a13cc2fb8021001e0c141838d630826049462f418f860a0c1c208818e850f38dc143460b86020c141838d331ac210446b545fd8c1618ba1bdc5fd05aa17da143c287072213cc2808301060a0dea143c1ef050e03c402483030602364a2cdc303060e21dc151885a846b0b4c15e416f82de1a0c35482350b36130c33381ef07ca3b546ff8d3a8ccf15e441b45c5824a387211ac23516d1065e0cb85c4846b199c6f7816f03de08d434788bb09662312347c68302de141427987670bee0c0418283070bbe12fc70e818d078508d66f7816f0a0a13cc3b385f7057e1a0c00e8501114a22a43ea85df07b208d44238d17043620ca333c4ad11ad166e341816f07ca192c0e6863085cf38ec71b87cd07ce23020b7c2e70ece30044128305060e05bc34d830307a10b9e3b388d51802209469686830cce232417386b1095e35643ba868f07b2166c4284d598efa071c4024d2d860a0c1c323864d02de23522cdc59b1c6e236261dce3b0f9930060b58b698ece0afc16f48d783de23166ea83e48ecf0f943b381a3095a2312468c30311451f5625784b111491d9e71b86830faa23043b388d0918b07bc6ea476786060c1c3b388cb060a35723eac7d51c760f9c3e847d587ce38ec3418303060a0c1c3e687671aba1f3a341ce3711ae0f9c71d87d4831f10a4600818f18b9046608c8682916f1f2444fc3e71c6e227244bc6b10e1120be71d87c08ccf0c0c18386090ccd0a0660e8c3b0502310240ec08106a11c7e099871e90031414279850109f60c0c18386090c161bfc15187e68e470c0c183813302623942333c60b1ca1142618183070c12182c40e444586be34b20f7c6670a12113c2228723100207bc238889e90030c04181836f0fdd1c8e237844f088a11b44004509916e1414279850109f61422333c451118a1fd2284c4650dfd0a761ec884a85370d141ac8d58850f003c1c88e2483df0c04181836e80930c04181877303de0a1c333829d0a121c8c0248cf904160a6c66640498422083c0248c808e47199c5b48ba5041a01245ad429d8cce0c0c18382a311320a1c15a83e50fde227c0e28cbb112d01262798049053a394c44b429b8536225a0f7c30117020c046a3821103de32a2143c6670602215c6af8287105e32a2143c6671cca0c1c6af8cc1050e104444b42879abe0c1c660885707ca399c14387230e6a38d2733c413112d39963338857105f07944174d5f89e6003c0954d3186020c141838d310822357a729c301060e33b46a58c7198e2104c6ba4e5190d20a8c467488b899e068a202c44f08090f961f28e3711150f961f28e3b86060c145624e378606)) (q (ReplayFast.packedGroup 6 0x2041a180f1036e04740ef81e7052e0a6430581f5041a343c202850505cd182e0f081dd03be339c6718ceb17ae32bc6188cdf0842170c11e8cf119d2338434283b91629140631b80f1023a091c0ee81df0c7a140414b825d026a182c26f8ce28c1704740ef81f5041a343c61e8beb080a05c44054305823a091c00a800d04ba096c09a85e5060a182c31b463d83b607740ef8d1319ca083464a463783ba077c0ed8b8f16ca2d3a2f2c00f023a091c12e850709ea0adc15e82db05c2186c3ca82e2860b0474123825b04ba04d400d800d060a032c2f282df0c5f2e441ec45e5860a0b54265c11d048e096c078825d026a0d12182c11d0436091c12d825d026a06dc0ed81dd03be18bc1828b3d16c216e45a182c10c6a18dc16a80d1162a17941dc8ae30996208c25a88d28bcb07740ed8b6105aa2c5406885e5111a222440984bb0bc22b8a31bc2df101e0f64058886c8bcb071414b862b089e141c0f0801f03b607740ef82d501a20b4420186990c8e0acc15d86290bca1bac5dc88c7099639ba31ac7e90fb21fb416a80d1037e200c3fd84bb063518be08e824704b6097400680150c1702042fbc36b114517960988133119a0ad4431450990ea1fa443584b782661baa0dbc1e103ba25e415b84b703ba07844bc811d048e0a6412e825b057604d435f86191ba6319c1a28b911cb2319c09a81db03ba003457183110ca601542f18687035a06dc2548bad01ed0d160ed81dd05be034426b8344896f07740f08979023a091c14c84b704b9141643187e508b637521f4c75707d112de67d82ba826b0cb40f081dd096e25e423d801f0a0e07740f084b712f20ffc19688b309ea14242fb8135023a076c0ef850519a233346408c93193e330428781f7043a086c15e827d0201141608e81dd03be0af4169860b0436338c1068d0e896f0cb415d434992f20aea196c4b701e2141400681cf003e0cb40ca8297025108960198224865b12b425c85090d7e141c27a85e505a60d242ff869b050e16f4227856b0c5e37544468855065a1fb2317cdd51109179628484b7002a003404081cf023a007c16e82b50532374c0a085e503ea03b431745e58bca217a317c20903711796433885d1d6e1f92282c509026a12dc00a800d0102141c00f850303ba05f40ad818502ba198444782991ba6100c2f2860b0a0a18bc1b6873d041a30d2317c015001a12dc04085090c161414283801f0a06198444782991ba6100c0928369114517962f2860b8fd221f44358eb710e1179608e81db03be086c2828c91183a103c64a45e383661a9225bc509096e1afc36785e2896f07740ed81cf0a12078415d89791bce228c3678193064e2c5457184e1096e2d8425c82f707461cd43f888ad0bca229a2f1cb150f75178606c8db68bbf11d436845c5877e25ca2d4c6151635169e04a875881b7003c123811d01b5000e01780028b37169c691456f8ac62c1a28fc421186d146e0de87ac896f22342618882826b04d425b8e35105512de0f081dd12f2209c28384f50a0613f439a86e70b462c7c25b41358a36047441c882703ea04d4309882b1c6a2b9439a451b9056142471a87390ef6146c0e6883f15ee20d228dc00f03c207744bc850709ea140c27e8c148a13047412382b904b5141608e88b9110a1c5c41a450183b6077c64a84df192513ee06c83d489e712d46ec41978c961ab476a81971cdd132e26384b3103d12e60e681c70fd912de57f878d0fb9121628384f50a0613f43ee441392f211ea202c50703c213d428181dd09fa25e415a86fa87cb118c57b42e585ca0b6a1ecc6bd1d050b9e3f6845b110d0476173811c869307840ef87b8868b2b8c188c311103e12bc40c4311896a130445c430783c2077c0d381ab05a21a6c295430583b60774180c1a1164a2c8a173c0e30b5e14aa08ec11d101221141738e2f10910b9e18087de823b1f7c18282d91082211418382f30e6a1b9c0f081dd0d722124232811d03de15bc426813105cd0c16427830510890c1e42281c50fbd0c163ef8eb710910c0e21d83408603119442442e792f2210a068c16701a10b0e5c88b1e853b16a412b42878092186c15b415382a6193416182430e261cb213bc20f0422320211ac7b50cca2b9a0f7c45b0e3d068e126825c831f18dc31e86a482df1a7c34a86448297185c29f412599da1e1c2028c7081a307840ef865f05a102de263866880ff12ac252865309b9005e05b87ba801f01fc0a583e5001e071c00b81ef1c6a01fc1f3873501a21e6c092400f801e20ba03fc01707c201fa095c51b0621049671d87ce80ff38ec45b401d97722d0200bc12b003a005c03f83e501a205bc12c81ef039a38d439a86e70e4a04944328e5b0fcd049628284f30a0213ec09286ff15fa1f82092c1ef1ced01fe00b800f031e0c0c45187c8802f003c71d87d2801f0394709851f113e003c00b80e500fe0492095c06d0a3e04aa0a5c06d0a3d04ae095814b11a222720a5c06d024904ae11a82770fdd012635f8644803b007400782b507ca0c0c18382a303de005c0d180810092190414381c50256232c44e813300ee312a095c00f002e0204180830302560d4442b412b8606228c1f281c509e6003c09581ef06020c0c14e87350dce08d40a6814b026622641a4828515650a761f281c505e50a1e007801703460204180830306a2) (q (ReplayFast.packedGroup 6 0x15643304387878a0f241c384d68a1300ec50185088b07162c2c1861e8a07140c27a858e8adf092c2b787c180221f02411c7b9158e206c410c1b9103f0ac4352481d85f60d0430e80de90370b34117481985a20b7a409c38507a9019e03383cd037120461a28660901f018c1a0480d839e0652405c69905920aca3e5c6750f95128e25183fa90131694123811d05e220162bf86bd1007161433988018c3e1a923fec0bf0f351fee15987f585120af23f9c4f907fd14160b78505056d1fbe35d835c8fdb1694123811d05e21afc10986a48fd7113c53647e99c16081a3f3c6a51c16187c10347e5927e296452d830914a51f8e15786a48fc3074415d82ad03711f7e21286f688531bdc2148e1c8fbb1a646c387db8ab61f6632c81348ebb39d431081348d13311c3ae868919a11f5e3a3835905051b16362894308b6298a362c4650d891f560b6872b024900a629180288fa71694123811d05e216143c747d193862af455d465d8cba04d23e7c5d10f9b3b141ff47cb8cfe1a923e4c2cb03020b7a3e3c4dd1aaa0f1220fc429084e351220dc41f0842106c6a7461f8c46187c09a44a982ca12a23e2c5650d491f0e31c863f0d491f0600c81408f7f1a0436b47b98596026c28e47b58ce619f435244438c76190c352406780ce110a3d6c5950c9e04d2058cb31134d02b605880ad11c1031604980c48a4b1494273453b8a7638023d0c09312391e760af81b88f37081c0ab81b703710b8e1718dcd09a91e560a081b88f1f084c0de47758cee0df23b6cb2b018d1a2e0ab81b8891b03cc07581b8885f1de43ba87690eda10bc218868b033a12323c5c0cd0d0d1e1e22d8abc8ecf02ec01146a9847a1aa22e1c5c318311d5e3ab876717fe08dc6844767847208f45f2449f893e178a3aecc47050a09fc6934757979232dc11d8c8e8e5b32545e7823b19a91c8e26384b313511c7e0b1815f0045110e2218e848e3702741c746ff81a603da37dc1cf1d71036e06d825686570934118406580ca01840dc412b88520cac6fc812a8def1bdc37d8c690846313237dc40b081a315a37bcb6f18e91b4e31b8dd48aef038c6d745738aee27cc4f6857313ed172e1428a188aef15dc53c857915251726290828d0e3617242e585ef0b1d044e312813f0f42044c01180d302c606e2368c5d1125d1b1622889448d5b368c74346379d8618da354cdc100621b4a347c45108ca2532341ca7f08b6252a2fccdd5145d15462fc85508cd3130425f89ca8ccf002400c81288ccb12fc2578a108caf37944ac8465152d193655184af153518f631e84bf095e2a9231bc637137612cc4da463d953e12cc54c4637896a131c55246358c6a13045c64635936a12bc4d8463189fe13c42c8460b8bb604d22fac0071d8d17ce2318e228bdf16ec3ce45e5966e0a1448745c3977a0a145e94597983208dc68e45358b02161c09a450f972217cc35d86530d0e1a94285c5830b16084a284c03b1d1d14162fa85ef02691406506878e876b0ed44b944f386820d42268c653159d132e11d8cdc8977117c48b434589a205741a244b9924e31ca031c06700c512160ed8194880b055c0ca4345839e37ea196c0e100450c460fe8c88861b072c31843059b46283215cc097008e0ec406387b70a4615742ca82b90b210bee29a8cac801f003c69a42e7801e3672110c00f0cad0596007816482b3003c0ac4157801e055a10ec00f15a5084e0078cee8217003c08541f7801e2d220f3c00f0f15034e00780d283c3003c18641db801e3a4206fc00f01bd06fe0078e26837b003c6f540cd801e03320dbc00f1b3505d600785968047003c0114135801e142a068c75d17a900be08e8247005e096a05ac38109f500be07d81b7065a03940178829037a0474123825d105604d44038b91037e0bcc39a87390e4a1cbc7678839163e30a441680b51c7a0f6c41840b586f220ec32684f2805f0b4c16a80d1100e20fc41d882b037e23ac25d82210636054439c86f50e5e05d4727802f016906f619680fb03ba07844138979107204741238485056a20f40ed825b01f6117c09a8807105606f465d883483b70474123825c836f0cb407d81dd03c204740fa882712f220e43ed8133056a20ac41e8405038a1bac304820f01a9068611c823d17ad05165e0823b18f9041e25a86f6820333a411b8be081f7047412381db03ba06dc0f3821b065a097412d813501f608e411b86350202068408382d510ea116c284410783ce03ec11b823902020474123825b04ba04d416f80d103ba0c4426b8c11041a2f72080c11d048e096c12e813503b6006c0ee800d019603c45b08589068903ee08e824704b60c1412e8135065a0a640f381b703b6077407d80f102020aec2028ccd04ee2d6a080c11d048e096c12e813500360034065816f07b2132a07dc4b905320a5c08e821b043a076c0ee80fb080a0b9c15d850105e61afc32281f50e6a180c5e087070e4a08ec10982a7028a18d207dc4b904fa04740f081db03ba077c4618ccd1902327c6138cd10ad609dc0fb80fb0a1e170c31a810702020bec62887be865b0474123832d04b514063f2845b10c5079e00a800d0c6e01f40f3832d823a091c2f2825d065a0af20f3c305023a07840ed81dd03be079c63e8c971916324c0fa8297053230742948c9883cf0c1400680150c6e01f428084ad04fa) (ReplayFast.packedGroup 6 0x50434c869d106e14843228313037213f64a988a2869f210426e82f317fa10a43698a5c86270b3c16f815d1be50506012801b0d7e0964526824b10aa16e4006835d028217bc1048eed02ee0a5c046822f06b20e8429f414180362ba4451401f9b9e1e52006c56f0146009433985850afe1a0400d86bf062616e43f784fd1ba6003415b8297088900363528213001a005400f834f0282123227ec0250ce6006c2dc87ef0ade028c2c2857f0afa13f42f78d41056d15be01286730b0a15fc00d86bf062616e46ee86a509fb03ec1094313804a006c339831305de186c2f74313804a1a142c2801b0ce615fc3f686810cc61afc31480e50626374c2dc80f501f620ac1b682b7052e15bc414827d0a2605dc04683a100062c3c11b8af0862700942c2801b0ce615fc3f686850d02198c31480e518ce215410982b7052e09f42f782090a2605dc04683a10a7e13f4001c003084a108c570400380660c4c3a487450dc61b643c080030bd62b8227ec3591639111626d808c851f3bd4147808c85e726fc31a41db800e0d3c031401b888a009400d80b7875e30a200dc01b0576111401285810b120bbc2b582bd052e1d4427c84fd0c4607dc3fd853d06e60d443f585ef0c8e1fd4169865f0382076c1798a5914b602dc4cc42f385e61ce43bd88110e4639ba408ca95151e225c4d747f590220b7a3a8c02f00360aec22280250b0e16042c482ef0c3e07dc09a87fb0ea2030c16f86590bdd1d4601285b9058209642dd8ddb0fb21d4416f41f783ee2d0a3e8cddb000e0d3c0324445857600943e88445004a1f9629185950baf157461444458576006c22283730bae0dda3e8c0fb1005175e12c8a0d10860af2222c8a301f60aec00d87f5004a200c216825905de28344bc8341000e04ec3c8834f0ea220d21a7c9c505810d361c28c2885370d3414d8d2b069e351a1a6c357069a111229fc83d1439006e12c801b0753283445143899a0a08dc5fb437b9b9a0b7a0edc5d7129d006e07680f101ea00942dd85b904b2006c2c485810b0e30a41d783b304620aec177802f0c3e1fec2f781af027604fc42984f90a7e076c03d836b02c60e246fa82c9057a0dfc14b87ff10b20dec64f8cd1179a332c61383a919510dee1068ce3046e2f6a0edc7fb027e04dc0d7812f05de01b4526847f12de076c2428e1505be100c1bd812510b21f442a686b10fca2b5c4a547d18fa229a242ccd0f181a08dc66648538c3e1f6415e82df052e2032426c04116a91886310853e80370094429807b1582214c03d807901da03d401282bb05de00bc4018163003602740dc813f08f600942ae85950a4213c400c807b00f203c407a885915420e3420182bd09aa0a5c20281251099216604f80f1071a13543ff882397ea34345a38c0a82c70bbc4018023036e057c0dc401b85760bbc429807b00f203b407880f5004a16ec2dc82590036200c050855f1045057e0ab815f05bd0286050815702c60b7a42bc02504b21e4242ac5231df9214e0128c670576200c21682bd051225e4428cf011145200e17785bb0b7215fc401410b8216008c76281e6909b2a7c52e8abd1361009667f802490930a64322428f831a0a3c17046a395c61a5e3918b31135d1a4e34b86a30b79009615d8693004a069412c88a3141a1fec2d185bd0d221af407d88188d27009412c80eb0a530254743402599fe0092080c101190d121e14c82b6804b0094145c2950579009601281a504b2228c50682bb057a0a841458853090e2cd429488c306d611fa243cb430ff50a2e15e81a504b2228c5068baa804b33fc01241a58d260692012c4871686009412c88a3141a1eec15d869305660a2c15e448795a20092013c027153900962d185bd0d261afc0128b4304b2228c50687fb057500962de88a3004a0da40208848804b214c2de86bf0d2609644518a0d064200941b582bb11861fec09f87fe85a30b7c170826d05a1009642685bd0b6203942438025109121364288853164e0d8c42648518686228c02f885310a20104040485384b208c46144851909a0d64190484f872a3012363c5310a9f153c3638d06909b159c425c239047a2faa40cc1af0a3602e405f8844851f0a3c40c452986fe0a5c144884b109a08dc60c8bbd0a522fc2426cd011a3a14a461f484b985a33742948ca290931afc34980fb057620fe02e883e8e3f1c7c16f484797560af2243c39f090e37b2422c1b70575210e1448412899b11c4266484185c20b7c1448826907f29340db87fa907b07d451d483b94ea116c4a448218c4a11ea40fc23d1999159e5e8823b192d08be5798237162108b611682ef10360b2c410422d85de08bc1168567103d20e65ad823d165d20de339855b0b2920a635f86730b0a110c41547a7827e3ae22ebc1c105fa24fc18d89548a1300ec6d485088137026c4c9450981de1422162c229058a187c159451b85c220a416f40b78a361ac46ff80b687f31e9c1fc85d6906b0acc124869901be2062319c6af0c65197616886590cb920ce20d8c74822b0a2414b81148aaf155c26384b3138d1f6617686a51ba21f62418c65905a120be6df822c905b0a44046482b8426191240ec6bd103a1a9224cc2cf0932370a414c28905a11ebe263899e8adf3bd42b78442829b07040a686e70ef21ebc4d041598172056240dc5671035209e32f8acc904b))))) (q (q (q (ReplayFast.packedGroup 6 0x141417082dd0226149c2ff85cf1d721fdc25c874b025e08c41e384ad1baa247c4ea89eb088e278a050c02f01423bb414782868143148c35f82991056160468c402581420af40128cfe821b0aec1608b431ada1fec34c851a814300940508cff005e09640d28bf306e6042e50682bb0ff606d45a18529103102de49189fb026604da050c02f004a0a5414c828901ea03b403c807b02160aec17780f1022a02841e28413055a04340dc40a185760bbc07680f101ea00bc12c88431cbe0ab427b81b9105e057c05b80a1004504de49186eb13c1045601281a5001a00bc14a8299051203d4076807900f6042c15d80f100da0a5c1a1825906de0c9c506897901f6066408a834d0253248c4f089fb13fe07144eb4115978e2b0c1d58d490b96333a085c6bf056a374c34985bd0a5a042c0f387c11c522dea012c02f04b216e40128eed05c20b740e7815b022a0ddc1b98a0d00c60af40e7863b08860adc16482b3036a043c5a14115804a0b74170815b039e16ec2dc802f04b203c4076807900f60af475c82b7026e058c116835d014204541d98129101904562dd802f085a17dc3ee4025804a0dcc0a0833706ee0dcc12c8a0d0b7216ec24c820305120d4c01781ad0a72129407980eb0e1e02bc06180bb018221042f782df0046211436882cf022912961b985b90b760964506849905122d0c76882ba89330ddc227829706a618ec2f0820905be37341178ae282830094144842d028206b2101c43b175506b61b983530b7200bc12c8791185206b407980af183e2b2c420815d017e211439041ad84b2283401782c1168635b441a82ba828300941b9832706ee113c14c8297001a11d415a81ad06e609641bb84750f223b9450683530b7230a40a080af1596110c24b849b040506b64fc89e3035a3752012c5f7004a161c2c0807b00f203b407a82990b7600bc41582bb069a058a012c5f70049100e0d982ed02ee023416f880d095a0e8417fcdd513c1009612c842d1cbe3b9458a828905320a5c2dd85b900f601e407680f101ea003401282bb02c608b44bc8019014206642ae80b7071a100c26a8125101a012636989e2804b2c5414c829700f601e407680f101ea096400680491ba60ad434c86a10f2230a42ae80b7003e146c762880d024a12b425c8dd513c50036006835300490a360b284a4845f089462c828d065108962578668833f00cc3858224821f02e405f80fb85de06dc01181b9021e0aca05bc1650e350036017800c80371aac708400d803600340cf86bf016e03ec23c863b004a16e42c385890d9e0b7c11787d8851b12d455e8ab4845f0cf445140fb81f6009205bc00d033e00942c480b70d9e0b8205bc02f00360a5c01285b9033e1afc00685870b02162410985e104120b7c3ec80b7066a0dca104c0c3058220320fac2e105ba056c6fe828c833f00340128587033e3b9c00d800d04b200942c486290b620bfc526824b03ea082477681770a260a5c046822f0a620d642a741f5804a067c07a80ed05fe16e40fa88a284370b743d382b683eb006c2218025001a0964526824b00da162402f879f01022834320844f08f210f421b81b9059e126416f82dd068a0ad40fa8c351c12083439e41f58ad2291c5358a1b1472299410d84b303ea33922b4c569146e285c38b8a408ad337541c484fd92ca12cc4b5438982621baa17fc5f7033d0416082882a851f0a642e4419f804a006c00680fb8b0e16042c480fb020b0a64047c08f0b9103ee35f80fb105502be05181b30d3a0a3a014c521011e0bfa006c029004a136c0128029015e04140cf800d085a028c2df808d003618ec2f7883706260d3e27e848c833f006c320863b089e0dcc23a801b0d7e096450683270052028c012800d0b7216fc04685ef1852307c56585691b9a126c16e82b5033d080e6118b40833f2b8c00e8203153e2a5c5108a3d033e292a101c4c3035a29aa0cfc613033d06b671a84c30e6a291455787691cc5041600d8025001a2c542168ee5015e0ddc01480f3014616fc0468104834f0bcc5714105804a30a44518d1103b633ec1a040af81e200a601281050a4620dc05782c1001a00a46b6851a820b228c00d8389001a073c17082df056a009421686bf04b2080c05781ad034e0d3c2dc8b150a5e17ac31d84431b9a0b3423c84d9089e10dc1708299020917ae16f86bf0fba15be3c8851a874b0ad440582dc871302bc6f3434f804a02bc0068ee5003609641b98377141a11d43c881419bce073c26e844f0c82210429783fb020b0d3c57183a5073a2f62057c025028201ec5608141068603b407a8025001a006c31485b1020a02bc1048ef502ee144c04686c7045d02be01285b9003602bc29082ff906e1f0a057c02500361afc0068b150b7203d40768141020a01ec03c80af05c20b7415b84050c360b8a057c14100361afc05786990bee1912057c14100f203d400d82b510ae0a2413e8dd3004a003458a85b901da041403d834304b218a42218c29015e043604e815f004502be2ae842d1cbe06e400f851b0f82043407c816b101a0e3c09284ad090614fc17f8c2117b202bc09186dd0eb60e246908cb0871308dc1c4820d19c10bfe1d0856f17aa2f1417f8bb28adf00e475e87490dc6048c5dd820d176914fe52e86571ba9041614b8eed0209050607680f5004a0034216801b0d7e) (ReplayFast.packedGroup 6 0x164c35d83a50c8911567588230885300e421444478a9a152c537444585de20020f3c46f03cd10f648c8977128d10a60188035176d107e72482de883b0f84502441b87c227f220cc6990d2219120adc6bb02b5105e4de845b1229100e278858e878f35144498cca877b152c2a689cc87731a6c1eb43ab94f6152453c43a9936e15244dc43a58a4219dc2ac8590829b1bac0a68a708737259c55b8a6709762aaa1c3c4ff0b190db60058e0e869f160c143cb910f69023635f82ef0c360d7415a808d050d09d60e28274869b108420f43478afe1f4a095c03702550c4e35985fc86131ac42f942ff805e14d2174c491075a13bc1c7801909e21002172c5850afe00bc09a429b850a0ba213bc4551b8909d62298cba80a7117c0294259807601f400880a3105a1422124cac31a920e84607421b882e086a117c7c709ba176c1c38134845b08b420d8418845b35146a58427189d086e20e8832840735241d18d4483eb103c3ef8d4283cf11844ab41db838e25020eace1d085238b437b41b39d7606ca0d6c4bd035906fe762872a8367367c0d6c4bf098226ea0bbca611282266c52e86ab1c61037e41d845708de2562066c5850d7a037c0668e7482c71d7435241618e9a0d1c141415b842620ac33686a482af02e405f8022821b0574086414b85c21bec16e4113960231da03cc1cf01da01e403d868a821f300c13b8cf904163332086c1b30bc6056c412410b839e030c07b40af808e0eec3d040a1893a1254652408d8ab21484336859480cf0b94170401d95be2822006c1570e3d000e00e86bd005e000c05782b68007007435e802f1722000c05082ba80070a5414b801d172209f4033862b089e1af4331800d005e0394314862f0b7a034c08584751cba05dc04685130742000c17f410b801a042c6ee80a30889042e227806d17f202dc0bb83a10119034e2dc857f0d0220a2033c01d0d7a00bc03382bb015f2e44050c8030b79019e0178067056e2e4435e8b990b5216f430b80de80cf186c36b85a90cde17c40df87ee80930604246402593ee24844ef897f08d627ba00ec02500ce120400e806705760124170828904b2042c0b1800d022638f4766406780920b7c00e802f0d7e019c31d80a11146168c3dd833d0b0e1f62050c02f003a012406980678d7e0b8414c81d50c8a16042c382128093007405086ce803b0094050801d0092120415d82bd0512096408582591852228c1188a0d108204346eb8b1709ee0d02024c01d0576028401281cf05de00bc12c80d91852228c6b68a0d03b60604033810e803b33fc3f28cff0d7e028412c800d0b720d4c21680290296113c31d80af05c214bc16f874f1b9a034c024801d086e228a069c02508f102be0a5863b085a16e435f80a1005e09640e780af05de0d743e883a5036a2d0c09d810e815f052c772842d06a616e435f80a1004a00bc15b829705120b4c06980af03020d3a069c1cf0c760b045a18ddd009e03dc40684430ab2034c330849302c1052e2dc8029085a1afc050802504b2003467d86450d42186c15b8297029606b43878b1703f621041a087d506a227ba0d6c2590b7200a435f86450d320b042b7414b839e35b40c0880f11450286012802f149a02840a582bd05760a240d6804100ba211441f8ed1049214d40d241ad82960094240825901e202840d683c902960aec15e8289004a0034085896f095a06620d6c14b004a12040a582bb05de02842c0800d005e161c30f85ef004a293412c824b0b7616e415e828906fe258c085896f035a21041178112835b0a5c16983450e5637d40928f01053627ba0a5c6bf0f7606b431d86bf014200944b180ed01ea00bc12c85b90b0e079c17082df056a0bb43ec8ed90886052c167833d003d079e2b581ad089e028401280ed01ea01b4006847903ce3ae4169813f056d079e16e8297056a0d140f3891f13d6276c4f181c70c96199400d41e79baa0e6c332838913b106b635f80a1004a29340d687ba83ab1afc170829903a906b635f802f04b2092c2c0858710560a640fa40a18142009474540a1804a096410182e10512028415d821b0359028610182df05da009407680f5014208b40f34203804a09640d68203057a0aec144821b88fe0ea44bc420381da03d4101821b035a080c22780ed01e203d4568800d052e100c116c8a30c761afc2d1843d0b7a110c0dc855906261652101c02503cf1afc451805f0b460d0421685bc835b009412c80a1057a0aec144810b01e225bc006806d016e2fd40cccdd5026d028635f80a10f75050624b84d4814300942dc842d005233ec4284025804a02841b388a2821714044bc40a1814206640a0802f04b206945f9810b06e906660128199077205041de8ddd0b02148c050800d005e0af415d8929026e0a5c30f82090bde0b7c32f822f1ba906663f2802482c700340cc4141804a2134451413793d2247c4f5830913c504561d7827481431afc05087ba8227375408a891f13c6046c4be40a1804a0284776828f0226228a08acdd513ca247c23e89ea8143009429185b90ad6028412c800d052e0a640898375089e136c6ee84430c8e206c41b85e1041221040e0822f1baa006c4f541138a461afc01783670bae20aa050c6bf004a0034017825901ea03c4076807900f621341b680a10b7a06943498bf30b3e16844248c1b02de)) (q (ReplayFast.packedGroup 6 0x29420a9c4d502c205362fc846f1271048e5f38bb0816f02dc6be840918f102de203842118c900a601480b71d62096a07dc45108ca25c207ccaad12d212dc53440e5829a10f2069c61917221aec10e86a4816f00a4046c0031d62097203cc0030b2500a603c80b7011a18fc014807b84b638fc131407981a60adc03d80ed011a02dc1b580e5016616bc29587c300f206dc24982ad0375039606982b7016e01ec07a80ed01e20234014884d00be02cc2d7852b01ca095c07d822705b503962d7852b0c7e18e4156853d0372368c0b2809d0a12144c71c40d385320232059c00304b9023601480b706d607cc13180b706d610640b7808d056e1fbc076807b111e02cc03c82ad037606da059c36b016e10640b7808d056e1fbc17040a785560b1c0dc408d86d602dc01481f304c602dc15a8d9506d610640b7884d005214b40f9805f01e203b407a807b04ba095c29582970512029c00681b9011a11040ba8619067208ac305408d86d605bc295805f00f614b412b80a7001a023400f82d3101a3b1470184ad024a0f141c9853e814f1b5c2d486171c2e11f2046c05f06d601ec0b782570a561064296800d05be02340ec82290426176c19a8134811b00643e0801f1c5202741e2839308d6153a043cde1155d00a6426802901e20962014c0b706d6017c1a18029000603b407a807b04ba091c08e808d01a60adc6ca827d052e0a2414c816f04ae157c043858b02b5021e07680f51b2a000c12e816f04ae1ee40dc812f072203942b5884d00da139c28684f1010e2c0c3e087cd1c96178407c8125032a02cc09181530d6a065c5fe80a709720f1a0cbc2fd18b212d41c4816b88b62aa2053c1c1024a08640cf80a704821c54389877b0e6e065a053c30b0e7e0be40e9842902d608340fc86c3014e304426f8c0c833f070439a8779032f390c3628c5909c905ae3838725042a0a9c15285410c1e09aa0a9ca3f127629143c38a38824725b46b240b3932e105c4ce83891229021e10c84190722091c08e86290856186422081750c8a0494043809f044e1a9c1e184ab05be12b40b580b302a628244f1819713b902ce0cf80b3194e326c6588ee90ec23b82059c42901661b5436f8c211592048a0a9c2430e261cdc6c68a6502a6291a069c00304ba091c08e861b056a034c07d87bf0377000c12e82dd044e057e5c8825681a7000c12e82ad040a06b40a5408d8006164c1d2869f08fa14ec30d871d1c060b5415b4029816e0dac017826301a61afc01485870b020a3c415402984c616e405b802f01a6096c1b68b5306d63b94216808d00520adc70684191ba6038c0948da30716095c701809b05a60ffc26e84a6821b19dc3368444816f043415d884d00be0974131824701e203b407a807b023a02dc14e815f078a2e4412b809f1c0606dc0fa415f85760974123811d04c6057c5c881ba853b02dc086825d048e0474131807b01ea03b407882bb109a017c129853b055a06e414e83c90f96003214ec2ad0372091c08e81ad001908be0028da2816f0434131807b01da097415e805f016e2e4412b822f05aa09ce70184fa845f098c076825d0576091c08e80f5001a06e40db81bb84ae027c27d40b78376043412e826301e20dac426806d049a0ccc3ff88c3049202da0ddc10d04ba098c07a80ed0576164c5c881ad8f6a0ac415781b90f72095a0c5c75904ad04ae0a8848a821b0af414c810d0006096c2d283d900be01f401d8e2116a600bc15e82bb109a0a24199812b05be062c0d28bf30a5a0f2419a822e8317169401785bb0b0e160430f84450fb21d646f8412b8ffe000c12d805f00fa00ec1b68b5306d62134193806d02d60b4c09583c50792380c24888c3024a281c5008459124904ae3ff85a507b200bc1a185bb0b0e160428e84451be208841fe8da3024a0ecc09584fd09c2138c0c5813313ae2b5c534418b955e12cc554412b98d635146c1812b1a49043615e8299021905de071829c82532db46d1410d8006096c02f807d00760db415d836b109a01b4086812903161ffc2d281bb0b7a092435e854f02ee06b46ea41bb8b4a00bc40182df09ba3b9407183ff04ae368c769800482530434001825b0b4a017c03e803b16a60dac426832700da14ec12683330ffe368c09485bb0f6a0dec5b6410d8006096c2d28b53057a04340dd81b505a6095c70186ac83770af415d82890ff60b4c0d280e30a3a32220c5c2bb0c4a211a086c00304b6169402f807d007638841b682bd04fa0aec1b5884d064e0d0c03682510a760ab412682d903160ccc3ff8da3021a04a612488c3025104362dd8ee5021a36ec0dc8125037615845fa88231a8a09cc6654561952e255c4eb8a9c8317062c0c281b88ab3059425540fb8c3603ea2a7cd9f0a7d152e0c48181037107d63ce802282bf0bbc42280fb004606e42c1815e83ab075437b842703e914e630d86448a6b179c64c416182c21a22298c7ab09fe1ca224fc49f037d13564a58a7f08b613521d5caa7075514a6284838e8a27003c26b45098ac21f12282c3e114e50fbe31f86410c360bbc1e587c306fa36ec6d683191e020acc27683ef0caa17fa280c5610aca110a248c49107f913565298a7f096e252a252cf010b5613ea24cc7ef056d124e337841886bb0d743f4447d8d3e13ea235c3fd0249118646e83e712b9115e2768b0c874b) (q (ReplayFast.packedGroup 6 0x8e42e14197888e065a0c2cb350ace212c59a417984722fb2094c7af1345027e13583c0803f0df404f864106ee0cbc00f409f8252027c15b82631012016a094c06d013e05e433382b706fa0ddc321863b1dba098c02d85ef0b720b743ac82c91b9a19646f880e5025105e604f837d06ee190c31d8475089e0dcc1a182b71dba395c131805b0b6217bc2dc818505ba0b8416482cf1b9a0b3441883fb03aa038c171825702f21d1c141837b04221dc4068874101ce0e841f442e3946a24e44798da1145d061616e82e1030a0b24166883105c637c417f409f84c60df40368377056a16e402e844300b6096c04f8da282c701740b1437d80da0ddc59c837286f70bbc1568a0d01c6152a0afc5d102bd0db6003801301b90dae1b383d286af18f425884c3156900a62278028854f16ac15342558ac609521a2c1cf0ff90ce60ee879a865313c41fc42c583be0b12152c4cf0a1d08961128328851f037418542818502274425989c881bb0cdc06e40b381661a92140c4c7096a2afa130c261051e0a041524207800a081a117c22f0315096656e88f682470964091821116810cb62ec83fb080225e41288ec484ab0954563420796da16bc38e8011040d0c8e19a85ab07a1061e6d18a0d030d0b963a982e4864331ac6c184151ae10c6e6d6896e85db0bb43ed844281bb03741eb430f88da11bc4af430b8046037440942fd85de174c75783d485f301cc22c42e585ca0f7447f418787a60f440708c1a82df061c0b740dd81ba0cb2172c7531b1e29e2165c3d701ba2db2163c96f021d0aae550810e83eb07d408742a7867a188212ec25d0891061e1b0835706be2e120bfc2ef04a20ab40c3817f037108166ca820508890a760db82b284c30a7413082a685030844140428f97360a74108828e854b328415242a78e8632c2152cd3f081a354a14eccd70c0232aa147cd891a9a10446bb428196d62dfc2068b8884f3104c15d426b822230ca045cb630116336a130c4230816332212ec6990d3e1a840b1425b9d6236540c5422b845615ea12ccc251c5631942088c52849300147698e02815b15e42f440ab801624d2054c0a9015a02aa120c555042908ce190835b00ad080e101839d073e3602115cdbd061d08763ba866d05f60b9210dc65505b5009e013846508c6257a10ac5191b8e07a20fcc007068107d6347868283e702546e4409f813e1d620ddcae7064e0dd20d6c0c10ecd062e2d7871c82df05bc5d28359170105be1b1835b1a8d0596126805a82bf1a9417d8626829b016c13180d704ad04be5ea84cb193103e6182837481eb25442ba895481db025406540e585fe33f2059c24f1641028606b8ac6810312741e781b880db2b4400f405f9d62098200fc01f00bb0bc402dc0b304b500f6140853504fe0a146814029843608b2012ce031b45007e014808301ea258c5268c67003e0104191802309de373c01282bb00ba020c001825d01da319c41f809b1ce50096014808301ea29346338963003e01040118dcf0646149c277805d00060974076802502de026c12b40258052020c07a8a4d18ce258c00f80410046373c02d832309e20c7c42680f10c76009422680a1080100960148478803f007c1bf801f057a0aec01480830006097407a80ed01e2258c52680251722120401e805f0c4a04fc22481b91b46127420084ff0f9638e202fceb11722129418c82d5191900f6014808317220aec001825d01ea03b40d64025803e0af415d80290106000c07a80ed025e36ac5c880e5004a04fc22481b90d82127a012c05f010200f45c88dab04fa020c001825d01da03c44b18a4d00da25bc78084a5063213e4641825707fe09243ac8e03024a16b416986a701f20e6c012814d0a8e303440f8d84829b29fc52984bb12950096012854d02c903960148481003f00a4041800304ba03b44b18a4d003e18fc07282b71d622e443e1837d029a13b427b81ff0bfe095c32a8232829b017c1a0813f07de368a072c299003f00a44b1801f056e020c001825d01da293463380e5029a3ac402f8b910fde193c32886530caa100413c82331be2095c3c78341055a28b4576414d8052258c00f8e81056e020c001825d01da03c4526806d1d622e440af82e102961d6409f82ab0eaa110c2528491095a049426a87d70299057e15b8257055a052a072c01f056e186c14380e482a719543f740e58052258c00f8e81056e020c07a80ed01e2000c0368c830b260b840a58345027e0aac3aa8b7b08f23c04256812502a5007e15a80290106000c12e80ed149a007c5c886bb025e2ba46ca818b0d49007e0728289056a00a4041800304ba03d40768963149a319c0dd82df025e2ba46ca815f0eb20b2c114801f037214b46c584410c1506ee15a80290106000c12e80ed05a604bc6ca8cb8825f00a4046808281cb0ad40148083000609740768a4d01ca2e4435d82d50ce614743c9825681cb15ac14b82b50052020c001825d01ea03b40788c830b2638340fa81c1037607e41e1855d02be026c0dc812f1d62392c22081d503e6039410a846f05f908561af83571a99039603683e101c907e601480830006164c12e83b31b4507d604180031906383412e80ed149a0b4c28e815e83e72a0434b8a870636294a0e9c41d13dd06ee7808eb0833f13fc201419794b2152452b41659a8e0fc466641619baa) (ReplayFast.packedGroup 6 0x4bc068823b0bc900161d38391000a0c945e84005849a0e441d18c11000a3024174874b0012002c298400583222eec1d18c11049a0e440028c170f12002c0208b3305263034204820b17be00d413e827f00a22fba01acb33006a02b428c81e30ad609cc0f440ad81fa1c0c3708121028e0a4c606400583222eec01a83a3182214640f1824d0ad60e4414280ad082a120c002818506621c0c38086e10f0236c40a18bc283230e8c0c88c1084e70c04138c32b030909361ca8271074635a40c98271074635a4126839109b902b614285150b8210546b787630eb61c143cc80ad066109361ca83a31ad23274057827307222e4458c80f101e61f2c5ca824d064a32f2126c20b049a33ca139c395074635a41c8897284e30e9c427419589fe0652126c6a107e1037600a80dc849701b41bb421d80da09c2010c4bf004108160308718821701b40854011800600420efc1dd0689075e177832c834f07741024159839e05620cac5070651037600380dc82531af410e410d8a42043206ac0c30d9e348c42683c8813300c410a4021838e1194010401180da016c04c855f1dea077c127824d0022139c3da834f0143084c15d401180220d4c04c855f0142148c2c583ad02de042c2f087b10d450266008866b00b6093c139859306161aec16a828e8023035402d824f05e2004433984428023016c04c812905e20934701851d0012381c008806d01aa077c15d86730d0a0d3c25481a68253016c178824f01aa1954221830b01ab01b40ca805b0a4a0934571819500b6139c2918593049e0bc404d80d50cbe3b4c22183a081ab026402d84e70a4606542c9809b044e093c17885570382113c16684430d820a0405985490c06035409441958b26139c291805b01320ecc03684d7049e0bc416f82cd08860e8432d409b99a6315204cc1d701320b5c738409983ae3bd404c809b0ce2093c33d87ef1041026e0eb81cf0abe0b6416b851d0cce065204cc1d701ae3bd40e7855f01360b5c0dc851d013210fc12787b483af075c2c981cf01ae030c115c06d01ed075e036870f039e157c0ef859304963bd47388ac7001200441698b571d26101208ac523022906666d1805a807716ac27d8323010500e628f8320806700ec0788cf6805b075c62b83fb18f6145c1f4839f18f216d40168033188201b45a6820f02ca30e2016c06d005a0114617402d87f631ec63c8b4d041e30e41f683fb18f608ac62f855303ae315c1cf802d0a2e066463c402d83ae315c01c802d185e2b445a6422b87b230bc1fd8c7b03ae315c1cf851707d201b45a68c790b6a083c61c832b1882011401941d7845631e46fb81d687f701b45a68c7904220d4c61743ed8472059462043e986b231e21eccc79042208ae0368b4c806715545df8033047608aa02ac5a300a9033601780cc87a723a41f189ec80371924259801a87a30c640c543c384c6016c2d2825681eb000c07a892084ab0f4412a83d2875b148c1bb40998f8202620c7c521075a063a1dfc8fb07be29ca1d6c55b0f590dbe00c8009044e036a1b4c52118fe2b6c3e1855081df17141df868500f100de01d8a031b7203bc70c4033806e00cc5df430d8a520064395430b85aa0af217ec3e3120907e618e831f09da07e20cac6f30136065217cc39b03710a3e15e8539056d06662da8359045503962998ed31d5102ae3ac8aee80fb02ac4c483dd1302039403e88de81cb02ac1f3898880fb03944bf828f172201f406c87b11d9903960cc80ab80062e4440380e507fe0be44c0831700fa39f418580ab07850a3e14788df17220ffc1f3898107b22622147c0e513062e441ff898100fa036425787b1130d03e6099845d188903964bf83e907c60fea03ec3ff130203941c0898700fa0be44c486b507ce237c6918b1f121a0c9c4c281c708b6139421783ed130501f61ff89810702261c1d683b1075e260c03e83671a46237c1f3898919fa0f644c5898d0c920c3203ec80707fe260418b828f0026260c48684651816360407c8d2311be039c03e8ba281f30da45d18d7f01ce16d41fe40e587fe260427d83d111be0c9c0e583e307ce25fc4c4832306660be44c2836706d2260c1ec8451131a00843bc87691cc625ec486813315ce10d44c586030d7e039407c82fc85f3000c46f83e307fe24344bf82f90b4625fc4c0844f06de0f441c08987130612bc5ae436f889e000c46f8333130a04cc65f897c85f30be473d898485f30dbc2d1800311be0c9c17c898b003e33f21e1c4ad0b46201c201838107863a6c19183150441100e4c384af13050ffe1ee83df07fb26241fdc00311bd0fe66ea8a5683cf079c53940b38eb202ca0edc1cd03b50a9e4f983e711cd033615380cc87e3019429d43c782ca043a09bc3c7026e27b21f7c91113521e8c4d343e9833225fa1eacb1f08f50e261f089b683330f844c4413787ba27ca00ec199026e0e2400e406b867601aa1e3c3db08350f065af814718550ef664185230a06139c32e43a588ce0d960c2836500ad05d60b88c0c80d705d403543a188f62cec240439b88721f321bdca8d0a922a2a04ec09d06f6178a1c7c3bd135a15244d5438b804a096a1c4c4c1097e26321bfc1dd00d2008a1bec67f1c3d0dee250838e86ab094c3f1432f93560f744d242e39aa20d8c5c342cf896a27c2164c18500ae0d543ab4283846e)))) (q (q (ReplayFast.packedGroup 6 0x16c1948247023a07820a3c2b703fe05320a1c6790cde0a0a09ac14307c60a9a020c355057500a6014822d0082051c635411f877e0f6c17e4119822a0dcc1bb80f91671045e2dc80d5005e19cc1f482fb022e081c02d41178d0a19cc2c2802f0aba0d34109816307d2057c769838b00b5042e34886bd0ff103e626d80f9076e066207cc5b90d7e000c2fa80f9069e369c00180f900b6094406489cf06d103e607c805b0b4e062a07cc003003e17d417886170c320d0406aceb100b502c617d813480ef03640ac8d6c80df07540074053848e003a00dc5a30bbd003e007801b023a014c058806f039a1adc1cc83dd00b61ccc3c18ad51d620cdc03b80870cae3acc725816b12c901de75883271b462b5406b806d0e6a1ce43b4877b09ca01dc0d98357152e073c6b68157071a398c05f82bf036e28f203bc0d70216392c112400f822e03e406a86bb00360474058806f07ba01dc08c811f1d62368c2d783350706003c191858b062a00e412584ad1bbd047e15a82d5071504661ee89b10cae255c54b8e431d62095439a832714661da473182b5147901de03b8a20822f035408e80b108ea186436b8209022d03f60e7806d0d9903e60e780d50d760474058806f00da379c06180b907ba288408c80d70b5e3ac41b6833502a2077c6cc822e81ab198c00d8053016201bc0368e350e6a1cdc3d2878501aa073c6f380c301f203f41ee811995aa288207cc3dd1539035600d8053016201bc71a87370f0a1cd43d2866301f203f406a844f18b60aea06ac01b00a602c40378663039a38d439a87a50e6e1e1407c80fd0a92035435b82650c66177434685b70ad61bbc58f40fd8a92073435b8b4b04ca18cc34686090c0a181c15e85b7116222d413e85710ada1ef207cc01b016201bc51483dd153a2b543ff8dd50a2202d65c880b481ab12b400d80b11baa0b0c3ff407185261002037c003144e035c00d80b100a604740378ab900e225b46ea8d650986042c54d4071800602c456a8a2680df000c0378a4315aa000c71a87350ed225b4555821b1cc501be00189671c6a1cd43b4806d00de186c3128ab7155611ec0dd406f800601bc227897504121b5a037ce350e621c9c39a87690dce000c4b381c5117e22f42d78ad51d622aac1938335026607bc5738e5b086a10c455b806f00e2183430880fd037a1fbc28686550ca6293c558821f1cc102c6001801b039a02c44b38a27150638d423787351baa1b9c1ed84ad0f1a03e454d8a43155616bc05a8625156212cc25a8ab913820d3406a40b18036073405883e1129502c600d805307c2287c72087330f061ce42d7811f150e31242d7872f016a13ec54081190b5e13ec1bc80b51502348c1e8825b0c4a054c1a680b082a73754247890902a62922058c0b5095a035405841198dea380c16b89a702320b54518411f87ba3acc53980b51501014e00d89d303a6000c50286b71b1a1cd43b486e7124a000c5028ad51402047c0298a06823f035c4928003140a2b5475884b914020c9c0f78e6307ba27644fc810b056a047a0e9c00303a508262f685f103c2124c19441178006289c03b83dd144101de08b8077143d045e00183e1144d01de036801b0006289c35b8933038a047417b87350e721b9c3bd8077144604cc22d81ef1baa045c256820913222af43848aeb145628941528a1480ef11d410e401b8036286c06b800314ce250c03b899d0df20f8452983dd0b5e2b5452e86c50f6231644fa407781ae042c1f6401b823a01dc5348a1b13c608d40018a6700360c840018a6707e216bc6918327054a29940018a670d6a08d406b8ad50216298c4ce87090ef20ad43b48e631471006e2d7801a87e30f8452943ed8006299c190c3dd14b9006e0018a6714d615d44a181c707ba006c52e80b514c908d64a186c508de2b5452940778c52250c0018a1b14ce08d4529854708e6294c4a18077090201b45d2423595aa298c4a1800314ce1abc2a4823504370c9c758403984361a1a016c32100722e84016432180720c84016840d18c1017602e8af480ab017402a40cd80ba03320c7c05d031d0c3602e830c8167017405940a780ba029a1cdc05d07350d5602e835482bf01740af43e980ba2012094c05d02510f6602e876c8103017404040d380ba034a0acc05d02b10e7e02e8500872b01743e6436980ba152a1aec05d0a110d3e02e835c837f01740df434d80ba1ed2143c05d050d056e02e815a80930174024434580ba1f2a19cc05d101d0cc602e87e083bf01740ef432d80ba2072194c05d0f850c9602e8442864701743c7406580ba0192187c05d06710c2e02e848c854b0174152406380ba018a17dc05d05f50be602e848485e301742f742ef80ba1caa174c05d16f50b3602e8b2a857f017474f41d980ba0762149c05d1d8906f602e81bc8507017435241b980ba06e20a8c05d0f9d041e0a88106850301743f341a78e1a069a13fc05d05f1089611284b50982131c55a4147884a051a139c839174d095609986b908b62baa126c30f172d00de02e8036847701741b44231868613ca0f4ceb1046209520c8c3b11985051e211802c82870a9c1f088ee82431afc71f40d194e62524232816080eb16cc03a807711b902b615f8e0280a3096c02d40398072147c213840f1ae90106116834d005210946c1403d9212043a01ac03d0506) (ReplayFast.packedGroup 6 0x6c4ae802712c200d405181db1282009c4b0801b12ba1fc4045893107ce23740e780bf01720364491819b05ea24f43998eb90f0606dc759895b104e0b4c0c980e48117038c2d7818b00be073c05f80b9019e348a02fc01b08c100d62ba8922804f009c4a4801b07c22572013c03512be006c4ae8941004e01cc72187390ef60c244ab4035806a009e16c8026806b01cc4ab87f101a6250432b8e2e804f006c131805b004e07ac0f68e570f660af415b86bb0a72113c06b894101ee073c6ea84ad0071009e00d895d12821adc6c687330e2224dc49181e50fe2009c051823f048a08642b5805b04c60af415b86bb01d2186c01a814d028e0d144e7804900bd00d607980d70d36094c37780a505b6029c496402780b624dc49181e50fe201b415e82b70d7603a401a80f90d0a19cc1aa8b750116009c5714035926e248c04687f100b60af4074801b0b5e0af415b861b0d76016c13180d7029a051c1a289cf0552017c01a81cf02fa06e2046c2bd056e186c35d801b12ba250435b8d8d0e621c9c02d82190346093c059815506de194c49e8e6112b5009e2118956803704c400185a3003632d407c801e8037250400d808d1ba9006e0138657003604c2046c08d12c104c6001894907c6237208cc0011bd103e629180ff0331038600c809501b5025e60982371a29020635d850b050500ee07083cd00760d0202fc03905c1010e0c98189030200dc02f83cd06720da422082490085017e01b84550087098c02d80eb009216bc56c8256806f000c01b80430066000c14c807b0d7a1afc2fd404380060ed40988097052200a402186a70d7a1afc0b78a8711f62a1452981cb03920f7c39c8a730ef60e0454084b312122d42021c7bb006700cc07783b704f6010c15c805f000616ec08b8119010200a408f4081876e017c2dd81170066046407c848080bf0ae4019805f06e600cc1db855d0b22017c1d6859307960ccc1a6863b08f5017e1db82b9008609ec077803302ee017c0148c491505017e1db85930ce618c45858acb01de060c02f83cf010206bc0d4827f094d02061e78acb076e0da406480f30102347c23c4183876e0f344a983cb06d20d3458b830282ef0edc07f84ed068605bc1a883cd12a60f2c1b480c9162e000c118859308760d3207fc55d0b2a03fc2c8405380a6016a09acde905c904561dd81f281db279c00188e481972b5409a40938ae611e4234408f941a14dc1eb4015800e00540098b170dfd01e603c801f011e04546f48262811f01e400f8093011e0d9c291802f019616042dd882b0ebd023e14f808e819701e400f8523022a139c2c7830502ee097a049c07907ea007a03cc07901fa14ba044c0b9036e0da203fc2a30b8d0136044807f1df613bc6eb8e6b008e01340da836a811301fc000859b019101fe04481930192011c04487a10112011c6d981fb01e603ac27a8db504fe024c0328023012e01fa049c08901e636d4075827f008e03b46d984f517c62c5c2ac869b04ae016a044c08900023bec26d84f1012604c472a8bf304c5024e0ae80eb01e609fc1dc8d968113011c5bb80c901962c5c3db80eb01e6024c254828d0baa09fa026c04903120f62002ca0d15c500061b38e5d06ce022400280011af601347458b9e809b01341088cc680030d9c000408986ce10dc0fc404b839e1012015c239048100161b3804d1b2239ac18e831f0002012c5fc802b09da13c40038341086e02240028bcb16b233141d380e70b6a29e400188f881130d9c18f8007063a13b41a0843709e201340258bf91cd600ac0008d91030600160058005042216d41068b2d168a0a6c5b3823d074e346c1208b70800b00146048c65173a35f4073828504161aa467a80891a36342a0c1cb5906c633120aac4990579050e20f82248267197416f4131808e0642096c1a1020103fe2dd811681d318e40a185ed0be20782067c53d00d20c3a063c3b1008e025c034853d0f6e031c07980d9061d02960c180bf017206dc185408d897e255a039c07d1226023409889b308be06f400188e300e6070c72d86e50eca10cc1f586e70ef21ba436d89d7064e04cc3048815102e2d446d78577095a033c0d8898f01d20bac05286ed0d621dbc20680ff069612242e083f30a8615144da87630d9204b40aa84eb1376167476b41bd826226cc04681bd136e023409889b30c1218a41d486330f521dac35789130866071c2668b05081e26c20dec453136104c609889a507c60e2400188e2826302340de88e31336244c23883e71baa26dc1998de903be04c44ca41df8666168c31282a305e606cc24d86bd050504c60de88e3133602344898e350e6a1e942388dd502620c4c66c84271361074e24d830c837b06f434a8b1e837b000c58f869b0b3202344898471038e26dc35786290752074c5a884ad133606f413285dd0f2e15ac34341d38efe1cec71a899a811b2df448981d3136e0f844d289b9011a26cc5c885de811b074c4cd81df11c626dc04689b083bf074c1f389b6811b1ad46c687351baa09dc193808c83a7000c47189b9038a0f8c4d241c5800633fc00f805b0aee368c19a8347022906f60e28e410e721dec23881b309c9052e15e82b70c360ab41a6814a83770a241a4416b8442129c1fb82e682bf0c2c4614041829a010402d415381d6056202fcd2300bd054633785ed0be2)) (q (ReplayFast.packedGroup 6 0x1304028895080730a54022828b1cfe01b46f381cf056e186c00282e10d7600e45c8834480b31aec02c8038810335341b18b8280f70d6c1ac839d175101c605f808880d700140d24069800a33f2033c6bf00cb000c002807a80c33ac4030405985b619d402980a706aa24b2029c227016500f626e803c80a311941fc404f81f6021a021c2d502a901060f1823d00ae0594592403d83662b8a01dc101025a0512019c0050241007e5ad8ba704462cba00ac125001d0046029826280171b2c492400991e2236c13a88ec800f190c360400580b6001c002801f0a4603fc6d14007800a007c1d78da2800b001c0cc8009075e00140418011070a0edc2c385810b120d4c01785bb002a016c15e82bb052e0a2430f800b009e0a7200ac02f020900462d183b3075e161c2c4848108f20354017833d05da026c16e82b500a1002e75885870b02168c222861f063207fc15682ff0baa356c12e4009800a098a003c00505ca16ec002811f000e10b47728e5d05ca0d4c004800b010611e40b781f480170d4c00282e51cba001c772842d023e0024017800b0332344467d80830079002e1a9800505ca3974003811f0b46020c021816d00aa06640e9814104c100262d18005005e061c4e782051a220f5c0348d95141a14ec1aa806b0372074c0418261024605fc0e84007800a0b942d1802f0afe1614003844f02b62422003c00505ca168c35e85850afe0d4c00380590012002c0668479021d002e0c381a7059500262c2857f0d7a00bc32982f1088a0282003c00505ca168c35e85850afe39741a9802f000e002432982f102c60a0410984770106043a004c00b0012001c08f82e50d7a168c0178b6d05de04d40c38d29065a04a4066803b0ce20982002cb910022000c0198005018602e40e780bf03022c2c02d80650299001601980ef000a15f40088003002a067c42082e105320a5c079805b01d6091c038806e802b00cc5c8806d0022000c33e867301e6010400a806680672e44002806d0022000c1608de7029a06ac0e7814b051200cc29180810cfa19cc0208afb00cd02061de82de80672e4400180330d0a17842c94033800600ca014c029001d010602d8247023a02040204067829a0d3c0204033803e016c123811d01ae01b40088b911b463ac40c5825b0aba0f440348de3019601dc0198067011a0a5c069800e8127024c1ba401b94ba006c0f380e1807e375200dc05b048e003c131801b048e003c4828a5d038a2b5454e8da5152d023e56a805a80c30804030808e81bb18542ed40db80da0d42069c4810051007e002801e80f304bc11e817880c70c5c0318b3e800b0014339867d0022000c5c880410006036c3188005050e2e4403c81270d0a19cc03680d3064a18641d685910aba128c016805281b700141438b910ce6036c15d802f0101036e5c8801100060abc0a64079800a034c16c867d0ce60af41478b9106490016001859301fa000c0cf806d01a60d4c06e80db01c201e407184db06e62b8c00280f31b2a091c0eb806e81c7038406d800300da0044160805b048e038c0018079033e034c0368523075a0dcc621806e81c731fc28d40e181b6135a06ec22501b7004442040d38d02034a06cc1690615034e00182990475032e290810d0b1d02964f380cb13fa036c05240cb93ce1ae449581c705ee1ce43bd80cb141e1e8c50240cb93ce032c505892b08b6375406c8e4d01a6284a06cc07d01b2130450240cb819624aa069c4bf1409032e06980cb04bd034e4f380d3014a03f44fe80db897a281206cc0a513cd034e03e89e7140a119471740a59baa2814232892a80cf0b04033409d91d605ec7274097812a02ca049c04d06e502361318d95056a052a045c72d012e08e411e8be880e7169406d406584a20194187406b86ba0272031c61d0329017e00480e080bb011c08a40138026037200ec9290039012e003806a808700bc290842d0b2a063c084403f8116000c02f84df095a01cc0ae81cf014a00fc69184fb071a023402188ab1142225426488908087073c03184ad1b96017406c800301a611e41a0839508ae080c021800b0206012c078816f012629ca021c1570085034e02e80d902720564021408d89f213c4283816b067100fe25684df00be022c03980a502ba073c6e5805d01b2000c34d85ab1b2e39546598293071a00fc283838707ee11e4101804301e21dcc0464043839e0be46b6403f839e036402e8cb307360e5409e813f000604dc2c981e9008635b401f88c2814b057402e81cf01b2000c6cc8293014a134c69186950b56034c1cd8395027e01b40218de681a713c428385cd0c621e2a052c4410fe632ca039c08b000601cc26283db065d01ce045800300e62e2c26085048117017c25682e50b46022c3298e9b014a1a0465a40a58d7a045c343408b81160f8c1ef808d94fa12fc539408b8116130c1ed89028117242c25f890480bf022c001805f07b60f84326408b80be0f6c1f18907095e241202fc05f14ee12bc539405f87be0f7425888fd00062a2a01ac7790eee1b9c3788149033a05ca013c0d900da0ccc7238e4506e21edc5a1401b803625740138941006a3b046ea83e1089e252403683750666195a01ac0350432250401389610036257471a83e70e66237438881cf01b208ac05189230aea090a01ac05f039e00d406c822a806b) (q (ReplayFast.packedGroup 6 0x76023801d007200940488065007a1afc013401b80ce0aea00bc23305920d9400088c28027014431688c2800f004c00383e314a1004e004803480171afc15e4009808200140368375066a0ddc67f828b002e168c00982bd057609f400d87ff021e1ffc00285b11bb6346c12388c3003e002c021800901d9010e0738bcd0422303200dc005034a168c60f80470022006c13782b3018e061a020c00519fe023c23d403387b6000a00ac015000a008402d8033057a0aec16981a5007e0da4156803d1c0634a201fc1b504a21fea001c00307a5002600180088017000c005403d80060f0a01cc003165100d60018258805f000c054402d800601d2014c0031201009e0018330804b000c062402380062fea010c00304c500760018084803700bc0db401580060322008c02f0045003e00188e6800f23d4001c00f00060e4400a8e6b0022001c0c9807a801f000c1c88007039e01b400a80bf031a02e40c98181009203ac02d8247023a003c0db8487012607640ea804d0059003601788448007001c0e7806d00060034008801d08f2006c6f3889b1cd601dc19f80da803b001c0e7806d0d9a003400381cf00da379c7358026801b003400dc06d0d9e001a006c00d002b01b46b68006801b003400d8007039e01b405f818d01720114075802f002a190402684750126048c174815d03b1005600381cf005e03ac02280b9017e01b404980cf0096195c087400d800e073c0368de7057600bc0384007803a0aec15e80070512008400a800d00b5005600380210176030400e82bd05320a2415d800500da016c017824703ee0c2c00a80af1c360a740fe81ad0222003c14c8297005a12041b3807e802b001c00e82bd05760084036802f03ee0c2c02d824701d603cc16a8b9105320a5c14480250cfe19d42678355037e09e400a4025800a027c0374021803a0af401082d517220aec003800300b60094014830b055a0ac40a6805f0166380c1be40298042007415e8b9105aa0094329805b048e0a6414b82bb000e27140238029055e0d541a2806f04d63a72014c1af057a016c1238b9105320a5c144828b0576001400187fb029a06ec70d849504f200e40074025800e03cc0fd8025059a0362012c05b003a0aec156822e8043007414582bb000e01b401284d90c6e008402389c515c60ab4185402585be000c00e86c1057600d40034021803a0af414c829700da016c123806f074200a200ec007000a03cc075805b005e007415b861b05c203a402c401d856a00746ca8060803b001c00e87b705320114002806d0042025402e80ab02862b8a010c0031722053200ec05b000e009c321863b012e062a003c0070532010a003c03f004e01b40218295051200740128003000e01f4002852d004200bc01e83c507920e7c26b87c7092e0374058402780da009a01fc043003a0ad4012800300b60b7c01f80070c76014c12d403f807e01b40218295004a0b0400e84190a360594008806d000a2d84087836106be044c0208b5e807f010c14a806d004a0b0400e84190a36059401e806d00860a5402d801d1bce009416f83070582106428d8229044e05945a18063021e00140368003009e25b470284b8803b010c01f8165052a00940028841003a089426b808a80fb01b4021829502ca0774144802505820014010852d0a7a04ca01fc043011a01b40218289007e09e41ba403f80860a540dd82bb00fa0d9c040806d007e0aaa040c06d1686010c14482b30d320094160831500b60b7c16282d080fb01b4021828904f20dda021c02505c1009e1bb816f002100960218027004a016a01cc00500da000c1e38b6112da16d405b402780b6010c16d829701ae2e4401c80050006095c04082bb055e0d140418087004e0224052892900fa026c2da8d7f02ea31b204dcc6f181e05c46c0408980da0b045a180050ffe057a043c00500da00441d28011000a000c46183e10149020e1ea84808103016c02182db056a0e2a021c65500b616bc021402180da036c1b9801180060084008407b800a01b403d808707460202006c247023a03ac03680c103ee0c2c00687c9062100fe002806d010500d64208167012a02cc158830a80431ad41ee806d006a35b4001803f00b6368c1bc80890576026c04e838f0756065c7218e4b0e720dec3bd872f096a04ac38483eb0041027614a800504e2023204dc003026e01f44ef84671c960b3c6ea408d80da0a540dd847f058d02260368035052a016c6d183791d622e4414b8d6d00060ad41c58d9504b60b541138759064a02242da857301ea392c0878301078208f403e89df13ee02744f84089800a01b45b0403f806a01b46b682e105b619545c88154806b00bc1ee8035018602fc05c803f02c2113c126808d01bd00d635a80030112297c4cc8035096a02d452a4035975e24fc4cc81c10146139401a811b14a502261ee8089016a38d439c877b07de38d439c86f50146041c4a78b31029e2a02046c1530c320cfc225404b817201b40258152811300fc068408780da021c1ac8268810f01b4171407181d601c2041c301074e2d8203cc00517e5014609780790b2d0086227831a8023004452b8e35039a1ce43bd80511356008454883e50efa2a4c257803f1c9a2a2a010ca571c6a1ce43bd80050022254475a80210f462a4c01f8a8b0d76054426840518022) (ReplayFast.packedGroup 4 0x10800900ce0aec008800100ce1204484806d052a000c087806709022424011800d000a0cac4614003830e0044033808c80030044036829500ce001c24082a104fa00041c8800d000a16c41398003165e2d6c5d3800b006200ac1368e0316e5002e0008391001a00142d8827300062cbc5ad8ba716f23704018821500561bf42748b7303e202b4133400780ce2422000c06700122424000800d000a001c1c98007000200340028119072d001e0338001001a0014003806d05160af413e8009005a09cc001400780120aec23f86250002061c00a4003801a00142d88ba7165e2e4c5ad8553013100060048001000600cc1ef800e800300042d1806905150006006800500da0004701832b00ca0024353830116c20e9c11e80071b1a1cd4005870705a600bc10b80e0800301b4006800500ae061400b80090b4601940348211041e016c01d8eb11bc6042c14c802d0052246c0008012801b01b403382bb003200341bb806b00b600fc01b8d288033002403c8054802b211c23d401180ce0af2006c047003a003400880190099004600a801b003a00346fb8047017a0dd4008806500b60dfc19d86bf00e61ffc1e3401b803a00340238e6b003302f403580110036019402d81fd02761afc3fd400d80ce006402382bb001a0da4035803f00b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21252 : (runProg 6 (evenMask 217) (s21252,get4 s21252 0) p21252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h76 h84 h86 h88 h92 h94 h103 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u94 (R u92 (R u88 Z1643 88) 92) 94)
  have u39 := (R u103 Z1977 103)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s21252 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4116 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R (R Z5397 u86 86) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2134 u106 106),Z7010,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R Z3017 u106 106)⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4516 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1297,(R Z5769 u106 106),Z1297,Z1297⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z7183,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u94 Z3221 94)⟩,⟨⟨(R u1 Z426 1),Z4866,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6262,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),Z7421,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3493⟩,⟨⟨(R u94 Z705 94),(R Z5079 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u103 Z1899 103),Z6843,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2782,Z7844,Z2782,Z2782⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5474 u106 106),Z1032,Z1032⟩,⟨Z2152,Z7044,Z2152,Z2152⟩,(R u127 Z3061 127)⟩,⟨⟨Z244,Z4586,Z244,Z244⟩,⟨Z1341,Z5805,Z1341,Z1341⟩,⟨Z2341,(R Z7224 u116 116),Z2341,Z2341⟩,(R u127 Z3259 127)⟩,⟨⟨Z483,(R (R Z4942 u76 76) u86 86),Z483,Z483⟩,⟨Z1761,Z6713,Z1761,Z1761⟩,⟨(R u113 Z2572 113),Z7596,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3561⟩,⟨⟨(R u15 Z735 15),(R Z5145 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1937 40),Z6873,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u127 Z2837 127),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4314,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5633 u106 106),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2230,Z7081,Z2230,Z2230⟩,(R u92 Z3113 92)⟩,⟨⟨Z286,(R Z4664 u106 106),Z286,Z286⟩,⟨Z1464,Z5966,Z1464,Z1464⟩,⟨(R u48 Z2361 48),Z7278,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z562 u76 76),(R (R Z5003 u76 76) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1815,Z6738,Z1815,Z1815⟩,⟨(R u20 Z2654 20),Z7757,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3633⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5175 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1971 u104 104),Z6901,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u49 Z2920 49),(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4444 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5724 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u48 Z2253 48),Z7158,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3175⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4758,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z6166,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z7297,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3418⟩,⟨⟨(R u79 Z657 79),(R Z5028 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1836 40),Z6762,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2738 113),Z7804,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3704⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5364 u86 86) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6930,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,Z2979,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4130,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R Z5402 u86 86) u106 106),Z969,Z969⟩,⟨Z2140,(R Z7024 u116 116),Z2140,Z2140⟩,(R u63 Z3024 63)⟩,⟨⟨(R u1 Z200 1),(R Z4534 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u92 Z1315 92) 94),Z5777,(R u94 (R u92 Z1315 92) 94),(R u94 (R u92 Z1315 92) 94)⟩,⟨Z2302,Z7187,Z2302,Z2302⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z441 65),Z4873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1712,(R Z6282 u116 116),Z1712,Z1712⟩,⟨(R u113 Z2539 113),Z7459,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3517⟩,⟨⟨(R u94 Z711 94),(R Z5085 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1906,Z6847,Z1906,Z1906⟩,⟨Z2793,(R Z7850 u116 116),Z2793,Z2793⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4266 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R Z5492 u106 106),Z1064,Z1064⟩,⟨Z2156,Z7049,Z2156,Z2156⟩,Z3071⟩,⟨⟨Z261,Z4604,Z261,Z261⟩,⟨(R u92 Z1369 92),(R Z5838 u106 106),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2345 u111 111),Z7252,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4947 u76 76) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1774,Z6722,Z1774,Z1774⟩,⟨(R u113 Z2576 113),(R Z7631 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3591⟩,⟨⟨(R u79 Z743 79),Z5152,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1942,(R Z6878 u116 116),Z1942,Z1942⟩,(R u127 Z2847 127),Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4342 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1150 u24 24),(R Z5665 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2238 u111 111),(R Z7104 u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z297 u86 86),(R Z4672 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u94 Z1480 94),Z6034,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2365,Z7282,Z2365,Z2365⟩,Z3324⟩,⟨⟨(R Z588 u28 28),(R Z5012 u76 76),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1821,(R Z6745 u116 116),Z1821,Z1821⟩,⟨(R u20 Z2665 20),Z7761,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3641⟩,⟨⟨(R u15 Z766 15),Z5185,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1976 u104 104),Z6908,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2940 113),Z4012⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4468,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1259,(R (R Z5736 u96 96) u106 106),Z1259,Z1259⟩,⟨Z2257,Z7162,Z2257,Z2257⟩,(R Z3201 u30 30)⟩,⟨⟨(R Z374 u24 24),(R Z4790 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6194,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z7305,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3436⟩,⟨⟨Z669,(R (R Z5040 u76 76) u106 106),Z669,Z669⟩,⟨Z1848,Z6774,Z1848,Z1848⟩,⟨(R u113 Z2745 113),(R Z7812 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨Z889,(R (R Z5371 u86 86) u96 96),Z889,Z889⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6942,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,Z2990,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4144,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z986 20),(R Z5411 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2144,(R Z7031 u116 116),Z2144,Z2144⟩,(R u63 Z3035 63)⟩,⟨⟨(R u65 Z221 65),Z4554,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1321 94),Z5786,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2326,Z7196,Z2326,Z2326⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z450 65),(R Z4911 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1736,(R Z6338 u116 116),Z1736,Z1736⟩,⟨(R u49 Z2544 49),Z7481,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3528⟩,⟨⟨(R u94 Z716 94),(R Z5095 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1924,Z6855,Z1924,Z1924⟩,(R Z2802 u86 86),Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4278 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),(R Z5544 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2211 u47 47),Z7053,(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R Z3095 u28 28)⟩,⟨⟨Z267,(R Z4649 u106 106),Z267,Z267⟩,⟨(R u92 Z1377 92),(R Z5844 u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u48 Z2350 48),Z7256,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z518 15),(R Z4957 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1789,Z6727,Z1789,Z1789⟩,⟨(R u49 Z2598 49),Z7743,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩,⟨⟨(R u79 Z748 79),(R Z5158 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1957,Z6883,Z1957,Z1957⟩,Z2859,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4368,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R Z5708 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 Z2243 48),Z7133,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z308 15),Z4700,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1499,Z6070,Z1499,Z1499⟩,⟨Z2383,Z7286,Z2383,Z2383⟩,Z3372⟩,⟨⟨(R u15 Z622 15),(R Z5018 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z1825 40),Z6751,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2700,(R Z7766 u116 116),Z2700,Z2700⟩,Z3661⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5192,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z6914 u116 116),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R u113 Z2952 113),Z4032⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4486 u106 106),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1265,(R Z5751 u96 96),Z1265,Z1265⟩,⟨(R u48 Z2261 48),Z7166,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3211⟩,⟨⟨(R u88 Z391 88),(R Z4797 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6218,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z7361,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩,⟨⟨Z689,(R Z5046 u76 76),Z689,Z689⟩,⟨(R Z1866 u104 104),Z6787,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2766,Z7833,Z2766,Z2766⟩,Z3739⟩,⟨⟨(R Z914 u84 84),(R Z5377 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2107,Z6969,Z2107,Z2107⟩,Z3002,(R Z4086 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4162 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5447 u106 106),Z1023,Z1023⟩,⟨Z2148,Z7036,Z2148,Z2148⟩,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z232 65),Z4568,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u92 Z1327 92) 94),(R Z5797 u106 106),(R u94 (R u92 Z1327 92) 94),(R u94 (R u92 Z1327 92) 94)⟩,⟨Z2331,Z7201,Z2331,Z2331⟩,(R u127 Z3253 127)⟩,⟨⟨Z471,(R Z4918 u76 76),Z471,Z471⟩,⟨Z1754,(R Z6618 u116 116),Z1754,Z1754⟩,⟨(R u49 Z2548 49),(R Z7486 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3538⟩,⟨⟨(R u15 Z727 15),(R Z5138 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1930,Z6862,Z1930,Z1930⟩,Z2806,Z3842⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4290 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1083,(R (R Z5601 u96 96) u106 106),Z1083,Z1083⟩,⟨Z2219,Z7067,Z2219,Z2219⟩,(R u92 Z3101 92)⟩,⟨⟨Z275,(R Z4654 u106 106),Z275,Z275⟩,⟨(R (R u92 (R Z1443 u76 76) 92) u96 96),(R Z5851 u106 106),(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R u92 (R Z1443 u76 76) 92) u96 96)⟩,⟨Z2355,Z7264,Z2355,Z2355⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z4972 u76 76) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1799,Z6731,Z1799,Z1799⟩,⟨(R u113 Z2634 113),Z7747,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3618⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5163,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1967,Z6896,Z1967,Z1967⟩,(R u88 Z2889 88),Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4400,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1218 88),(R Z5715 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 Z2248 48),(R Z7142 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4728,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u94 Z1545 94),Z6094,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2398 u112 112),(R Z7290 u116 116),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3380⟩,⟨⟨(R u79 Z646 79),(R Z5023 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1830 40),Z6758,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2727 113),(R Z7788 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5345 u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6922,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u113 Z2958 113),(R Z4050 u76 76)⟩⟩,⟨⟨⟨Z174,Z4496,Z174,Z174⟩,⟨Z1286,Z5758,Z1286,Z1286⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7171 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u94 Z3216 94)⟩,⟨⟨Z406,Z4859,Z406,Z406⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6230,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R Z7389 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩,⟨⟨(R Z696 u30 30),(R Z5074 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1871,Z6813,Z1871,Z1871⟩,⟨Z2773,Z7839,Z2773,Z2773⟩,Z3760⟩,⟨⟨(R u20 Z925 20),(R (R Z5383 u86 86) u106 106),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2125,Z6999,Z2125,Z2125⟩,Z3013,(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4118 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z965 u84 84),(R (R Z5398 u86 86) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2135,Z7011,Z2135,Z2135⟩,Z3018⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4518 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1298,(R Z5771 u106 106),Z1298,Z1298⟩,⟨Z2295,Z7184,Z2295,Z2295⟩,(R u94 Z3222 94)⟩,⟨⟨(R u65 Z434 65),Z4867,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6270,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),Z7422,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3495⟩,⟨⟨Z706,(R (R Z5081 u86 86) u106 106),Z706,Z706⟩,⟨(R u103 Z1900 103),Z6844,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2787,Z7845,Z2787,Z2787⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R Z5488 u106 106),Z1046,Z1046⟩,⟨Z2153,Z7045,Z2153,Z2153⟩,(R u127 Z3062 127)⟩,⟨⟨Z247,(R Z4593 u106 106),Z247,Z247⟩,⟨Z1356,Z5808,Z1356,Z1356⟩,⟨(R Z2342 u111 111),Z7225,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3261 127)⟩,⟨⟨Z484,(R (R Z4943 u76 76) u86 86),Z484,Z484⟩,⟨(R Z1762 u106 106),Z6714,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2573 113),Z7604,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3566⟩,⟨⟨(R u15 Z738 15),(R Z5147 u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1938 40),Z6874,(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R u127 (R u103 Z2840 103) 127),Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5635 u106 106),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2235,Z7097,Z2235,Z2235⟩,(R u92 Z3116 92)⟩,⟨⟨Z288,(R Z4666 u106 106),Z288,Z288⟩,⟨(R Z1471 u30 30),Z5990,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2362 48),Z7279,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3317⟩,⟨⟨Z567,(R (R (R Z5005 u76 76) u96 96) u106 106),Z567,Z567⟩,⟨Z1818,Z6740,Z1818,Z1818⟩,⟨(R u20 Z2656 20),Z7758,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3635⟩,⟨⟨(R u15 Z763 15),(R Z5176 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1972 u104 104),Z6902,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u49 Z2921 49),Z3980⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4446,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5732 u96 96) u106 106),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u48 Z2254 48),Z7159,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3177⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4759,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1553,Z6170,Z1553,Z1553⟩,⟨(R u48 (R u40 Z2469 40) 48),Z7302,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3420⟩,⟨⟨(R u79 Z658 79),(R (R Z5036 u76 76) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1837 40),Z6763,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2739 113),Z7807,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩,⟨⟨Z864,(R (R (R Z5366 u86 86) u96 96) u106 106),Z864,Z864⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6936,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,Z2981,(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),(R Z5405 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2141,Z7027,Z2141,Z2141⟩,(R u63 Z3025 63)⟩,⟨⟨(R u1 Z201 1),(R Z4544 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1316 92),Z5780,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2317 u47 47),Z7189,(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z446 65),Z4875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1733,Z6286,Z1733,Z1733⟩,⟨(R u113 Z2540 113),(R Z7476 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3524⟩,⟨⟨(R u94 Z713 94),(R Z5086 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u103 Z1911 103),Z6851,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2796,(R Z7852 u116 116),Z2796,Z2796⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4270 u86 86) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,(R Z5493 u106 106),Z1065,Z1065⟩,⟨Z2189,(R Z7050 u116 116),Z2189,Z2189⟩,Z3073⟩,⟨⟨Z262,Z4610,Z262,Z262⟩,⟨(R u92 Z1370 92),(R Z5840 u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2347 u111 111),Z7253,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z510 u106 106),(R (R Z4949 u76 76) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1786 u39 39),Z6723,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2577 113),Z7736,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3593⟩,⟨⟨(R u79 Z744 79),Z5154,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1943,Z6880,Z1943,Z1943⟩,(R u127 (R u103 Z2849 103) 127),Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4344 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),(R Z5673 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u111 111),Z7105,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z298 u86 86),Z4684,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u94 Z1481 94),Z6038,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2367,Z7283,Z2367,Z2367⟩,Z3325⟩,⟨⟨(R Z589 u28 28),(R (R Z5014 u76 76) u106 106),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1822,Z6746,Z1822,Z1822⟩,⟨(R u20 Z2666 20),Z7762,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3642⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5186,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u103 Z2015 103),Z6911,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2943 113),Z4016⟩⟩,⟨⟨⟨Z139,(R Z4470 u96 96),Z139,Z139⟩,⟨Z1260,(R (R Z5737 u96 96) u106 106),Z1260,Z1260⟩,⟨Z2258,Z7163,Z2258,Z2258⟩,(R Z3203 u30 30)⟩,⟨⟨(R u88 Z382 88),(R (R Z4792 u86 86) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6202,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z7306,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨Z671,(R (R Z5041 u76 76) u106 106),Z671,Z671⟩,⟨Z1853,Z6775,Z1853,Z1853⟩,⟨Z2753,Z7814,Z2753,Z2753⟩,Z3722⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5372 u86 86) u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2083,(R Z6943 u116 116),Z2083,Z2083⟩,Z2991,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4146 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u20 Z991 20) u24 24) u28 28),(R Z5416 u86 86),(R (R (R u20 Z991 20) u24 24) u28 28),(R (R (R u20 Z991 20) u24 24) u28 28)⟩,⟨Z2145,Z7032,Z2145,Z2145⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z225 65),(R Z4561 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1323,Z5787,Z1323,Z1323⟩,⟨Z2327,Z7197,Z2327,Z2327⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z452 65),(R Z4912 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1737,Z6410,Z1737,Z1737⟩,⟨(R u49 Z2545 49),(R Z7483 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3531⟩,⟨⟨(R u94 Z717 94),(R Z5104 u96 96),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u40 Z1925 40),Z6858,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R Z2803 u86 86),Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4280 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u86 86),(R Z5552 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2212 u47 47),Z7058,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3096 u28 28)⟩,⟨⟨Z269,(R Z4650 u106 106),Z269,Z269⟩,⟨Z1393,(R Z5845 u106 106),Z1393,Z1393⟩,⟨(R u48 Z2351 48),Z7260,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z4959 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u103 Z1796 103),(R Z6728 u116 116),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2610 49),Z7744,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩,⟨⟨(R u79 Z749 79),Z5159,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1958,Z6884,Z1958,Z1958⟩,(R u40 Z2865 40),Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4376,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R (R Z5710 u96 96) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2245,(R Z7134 u116 116),Z2245,Z2245⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z328 79),Z4706,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1532 94),Z6082,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2384,(R Z7287 u116 116),Z2384,Z2384⟩,Z3375⟩,⟨⟨(R u15 Z634 15),(R Z5019 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1827,Z6754,Z1827,Z1827⟩,⟨(R u49 Z2706 49),(R Z7767 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5320 u86 86) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6915,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u113 Z2953 113),Z4040⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4488 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1282,(R Z5754 u106 106),Z1282,Z1282⟩,⟨Z2262,(R Z7167 u116 116),Z2262,Z2262⟩,(R u94 Z3212 94)⟩,⟨⟨(R u88 Z393 88),(R Z4819 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z6222 u116 116),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2528 113),(R Z7374 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3454⟩,⟨⟨Z693,(R Z5050 u76 76),Z693,Z693⟩,⟨(R (R Z1867 u104 104) u116 116),Z6788,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2767,Z7835,Z2767,Z2767⟩,Z3756⟩,⟨⟨(R Z915 u86 86),(R Z5379 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2108,Z6993,Z2108,Z2108⟩,Z3004,(R Z4088 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4164 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z5457 u96 96) u106 106),Z1025,Z1025⟩,⟨Z2149,Z7037,Z2149,Z2149⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z237 65),Z4578,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1328 92),(R Z5799 u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2338,Z7217,Z2338,Z2338⟩,(R u127 Z3254 127)⟩,⟨⟨Z472,(R Z4920 u76 76),Z472,Z472⟩,⟨Z1757,(R Z6678 u116 116),Z1757,Z1757⟩,⟨(R u49 Z2549 49),(R Z7487 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3539⟩,⟨⟨(R u15 Z728 15),(R Z5139 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1934,Z6870,Z1934,Z1934⟩,(R u63 Z2815 63),Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4294 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,Z5608,Z1086,Z1086⟩,⟨Z2223,Z7069,Z2223,Z2223⟩,(R u92 Z3107 92)⟩,⟨⟨Z277,(R Z4656 u106 106),Z277,Z277⟩,⟨(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96),(R Z5852 u106 106),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96)⟩,⟨Z2358,Z7267,Z2358,Z2358⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z4984 u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1800,Z6732,Z1800,Z1800⟩,⟨(R u113 Z2635 113),Z7754,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩,⟨⟨Z758,Z5164,Z758,Z758⟩,⟨Z1968,(R Z6898 u116 116),Z1968,Z1968⟩,(R u88 Z2900 88),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4424,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5716 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u48 Z2249 48),Z7144,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z4735 u76 76) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z6098,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R Z2399 u106 106),(R Z7291 u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3395⟩,⟨⟨(R u79 Z647 79),(R Z5024 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1831 40),Z6759,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2731 113),(R Z7794 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5352 u86 86) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6927,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,Z2961,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨Z180,Z4504,Z180,Z180⟩,⟨Z1287,Z5759,Z1287,Z1287⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z7172,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3217⟩,⟨⟨(R u1 Z414 1),(R Z4861 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6234,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R Z7392 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨(R Z697 u30 30),(R Z5075 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1880,Z6817,Z1880,Z1880⟩,⟨Z2776,(R Z7840 u116 116),Z2776,Z2776⟩,Z3762⟩,⟨⟨(R u20 Z926 20),(R Z5384 u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2130 u106 106),Z7000,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3014 u106 106),(R Z4102 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4120 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z5400 u86 86) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2138,(R Z7013 u116 116),Z2138,Z2138⟩,(R u63 Z3019 63)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4526 u96 96) u106 106),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1308,(R Z5772 u106 106),Z1308,Z1308⟩,⟨Z2300,(R Z7185 u116 116),Z2300,Z2300⟩,(R u94 Z3223 94)⟩,⟨⟨(R u65 Z437 65),(R Z4869 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6274,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z7450 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3496⟩,⟨⟨(R u94 Z707 94),(R Z5082 u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u103 Z1901 103),(R Z6845 u116 116),(R u103 Z1901 103),(R u103 Z1901 103)⟩,⟨Z2790,(R Z7846 u116 116),Z2790,Z2790⟩,Z3773⟩⟩,⟨⟨⟨Z35,Z4188,Z35,Z35⟩,⟨Z1048,(R Z5489 u106 106),Z1048,Z1048⟩,⟨Z2154,Z7047,Z2154,Z2154⟩,(R u127 Z3063 127)⟩,⟨⟨Z250,(R Z4596 u106 106),Z250,Z250⟩,⟨(R Z1362 u28 28),Z5810,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2343 u111 111),Z7248,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1763 u106 106),Z6715,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2574 113),Z7623,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3575⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5148,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1939 40),(R Z6875 u116 116),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u127 Z2841 127),Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4326 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5637 u106 106),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2236 u111 111),Z7098,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3118 u116 116)⟩,⟨⟨(R Z294 u86 86),(R Z4668 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1478 94),(R Z6018 u116 116),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u48 Z2363 48),(R Z7280 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3318⟩,⟨⟨Z574,(R (R Z5006 u76 76) u96 96),Z574,Z574⟩,⟨(R u40 Z1819 40),Z6742,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u20 Z2662 20),Z7759,(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3637⟩,⟨⟨(R u15 Z764 15),(R Z5177 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1973 u104 104),Z6904,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u49 Z2929 49),Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4448,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R (R Z5733 u96 96) u106 106),Z1235,Z1235⟩,⟨(R u48 Z2255 48),(R Z7160 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3194⟩,⟨⟨Z353,(R (R Z4788 u86 86) u96 96),Z353,Z353⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6174,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7303,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3432⟩,⟨⟨(R u79 Z659 79),(R (R Z5037 u76 76) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1838,Z6764,Z1838,Z1838⟩,⟨(R u113 Z2743 113),Z7810,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩,⟨⟨(R u20 Z875 20),(R (R Z5367 u86 86) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u40 Z2049 40),Z6937,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2984,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z974 20),(R Z5406 u86 86),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2142,(R Z7028 u116 116),Z2142,Z2142⟩,(R u63 Z3030 63)⟩,⟨⟨(R u1 Z206 1),(R Z4550 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1319 94),Z5781,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2318 u47 47),Z7192,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4905 u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1734,Z6290,Z1734,Z1734⟩,⟨Z2541,Z7479,Z2541,Z2541⟩,Z3525⟩,⟨⟨(R u94 Z714 94),(R Z5087 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u103 Z1912 103),(R Z6853 u116 116),(R u103 Z1912 103),(R u103 Z1912 103)⟩,Z2800,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4274 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),(R Z5514 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2191,Z7051,Z2191,Z2191⟩,Z3085⟩,⟨⟨Z263,Z4614,Z263,Z263⟩,⟨(R u92 Z1375 92),(R Z5841 u106 106),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2348,(R Z7254 u116 116),Z2348,Z2348⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4950 u76 76) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1787 u39 39),Z6725,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2593 u116 116),(R Z7738 u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3594⟩,⟨⟨(R u79 Z745 79),Z5155,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1955,(R Z6881 u116 116),Z1955,Z1955⟩,(R u127 Z2850 127),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4346,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1156 88),(R Z5688 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2241 u111 111),Z7131,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z299 u86 86),Z4686,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u94 Z1482 94),Z6042,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2368,(R Z7284 u116 116),Z2368,Z2368⟩,Z3326⟩,⟨⟨(R Z590 u28 28),(R Z5015 u76 76),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u40 Z1823 40),Z6747,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u20 Z2667 20),(R Z7763 u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3647⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5190,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u103 Z2016 103),Z6912,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2946 113),(R Z4024 u106 106)⟩⟩,⟨⟨⟨Z141,Z4478,Z141,Z141⟩,⟨Z1262,(R Z5746 u96 96),Z1262,Z1262⟩,⟨(R u48 Z2259 48),(R Z7164 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3208⟩,⟨⟨(R u88 Z385 88),(R Z4793 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6210,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z7356,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3449⟩,⟨⟨Z676,(R Z5044 u76 76),Z676,Z676⟩,⟨Z1859,Z6777,Z1859,Z1859⟩,⟨Z2757,(R Z7815 u116 116),Z2757,Z2757⟩,Z3733⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5373 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2084,Z6945,Z2084,Z2084⟩,Z2992,(R (R Z4078 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R Z5424 u106 106),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z2146,(R Z7034 u116 116),Z2146,Z2146⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z226 65),(R Z4562 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R u92 Z1325 92) 94),Z5788,(R u94 (R u92 Z1325 92) 94),(R u94 (R u92 Z1325 92) 94)⟩,⟨Z2328,Z7198,Z2328,Z2328⟩,(R u127 Z3250 127)⟩,⟨⟨Z455,(R (R Z4914 u76 76) u106 106),Z455,Z455⟩,⟨Z1750,(R Z6558 u116 116),Z1750,Z1750⟩,⟨(R u49 Z2546 49),Z7484,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3533⟩,⟨⟨Z719,Z5118,Z719,Z719⟩,⟨(R u40 Z1927 40),(R Z6860 u116 116),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R Z2804 u86 86),Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4286 u86 86) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1075,(R Z5566 u106 106),Z1075,Z1075⟩,⟨(R Z2214 u47 47),Z7062,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R Z3097 u28 28)⟩,⟨⟨Z270,(R Z4651 u106 106),Z270,Z270⟩,⟨(R u92 Z1424 92),(R Z5846 u106 106),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u48 Z2352 48),(R Z7262 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z4968 u76 76) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u103 Z1797 103),Z6729,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2632 113),(R Z7745 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨(R u79 Z751 79),Z5160,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1959,Z6885,Z1959,Z1959⟩,(R u40 Z2871 40),Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4378 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1171,(R Z5712 u96 96),Z1171,Z1171⟩,⟨Z2246,Z7135,Z2246,Z2246⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z331 79),Z4708,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1533 94),Z6086,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z7288,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3376⟩,⟨⟨Z643,(R Z5020 u76 76),Z643,Z643⟩,⟨Z1828,Z6755,Z1828,Z1828⟩,⟨(R u49 Z2707 49),Z7768,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5329 u86 86) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6916,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R u113 Z2955 113),Z4044⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4490,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1283,Z5755,Z1283,Z1283⟩,⟨Z2276,Z7169,Z2276,Z2276⟩,(R u94 Z3213 94)⟩,⟨⟨(R u88 Z396 88),(R Z4850 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1629 u28 28) u30 30),Z6225,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2529 113),(R Z7385 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3456⟩,⟨⟨(R Z694 u30 30),(R Z5054 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6790 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2768,Z7836,Z2768,Z2768⟩,Z3758⟩,⟨⟨(R u20 Z922 20),(R Z5380 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2109,Z6996,Z2109,Z2109⟩,Z3006,(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4168,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z5464,Z1027,Z1027⟩,⟨Z2150,Z7038,Z2150,Z2150⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z238 65),Z4580,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u92 Z1329 92),(R Z5800 u106 106),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2339,Z7218,Z2339,Z2339⟩,(R u127 Z3256 127)⟩,⟨⟨Z475,(R (R Z4938 u76 76) u86 86),Z475,Z475⟩,⟨(R Z1759 u106 106),(R Z6690 u116 116),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2550 49),Z7488,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3553⟩,⟨⟨(R u15 Z731 15),(R (R Z5141 u96 96) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1935 40),(R Z6871 u116 116),(R u40 Z1935 40),(R u40 Z1935 40)⟩,(R u63 Z2821 63),Z3848⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z5618 u106 106),Z1095,Z1095⟩,⟨Z2224,(R Z7079 u116 116),Z2224,Z2224⟩,Z3109⟩,⟨⟨Z282,(R Z4661 u106 106),Z282,Z282⟩,⟨(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u96 96),Z5867,(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u96 96)⟩,⟨(R u48 Z2359 48),(R Z7269 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z556 79),(R Z4993 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u103 Z1808 103),Z6733,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2636 113),Z7755,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩,⟨⟨(R u15 Z759 15),(R Z5172 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1969,Z6899,Z1969,Z1969⟩,(R (R Z2906 u104 104) u116 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4426 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5718 u96 96) u106 106),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2251,Z7146,Z2251,Z2251⟩,(R u127 Z3165 127)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4742 u76 76),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z6102,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7292,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3412⟩,⟨⟨(R u79 Z648 79),(R Z5026 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1834,Z6760,Z1834,Z1834⟩,⟨(R u113 Z2732 113),(R Z7795 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5356 u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6928,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,Z2965,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4510,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1288,Z5760,Z1288,Z1288⟩,⟨(R (R Z2292 u76 76) u106 106),Z7173,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u94 Z3218 94)⟩,⟨⟨(R u1 Z415 1),Z4863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6242,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R Z7395 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3488⟩,⟨⟨(R u94 Z703 94),(R (R Z5077 u86 86) u96 96),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1894 u39 39),Z6839,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2778,(R Z7841 u116 116),Z2778,Z2778⟩,Z3763⟩,⟨⟨Z960,(R Z5387 u86 86),Z960,Z960⟩,⟨(R Z2131 u106 106),(R Z7006 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3015 u106 106),(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4126 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R Z5401 u86 86) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2139,Z7014,Z2139,Z2139⟩,(R u63 Z3023 63)⟩,⟨⟨Z194,(R Z4530 u96 96),Z194,Z194⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5773 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2301,Z7186,Z2301,Z2301⟩,Z3224⟩,⟨⟨(R u65 Z440 65),Z4871,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6278,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),Z7451,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3510⟩,⟨⟨Z710,(R Z5083 u86 86),Z710,Z710⟩,⟨Z1905,Z6846,Z1905,Z1905⟩,⟨Z2791,(R Z7847 u116 116),Z2791,Z2791⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4262 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,(R Z5491 u106 106),Z1063,Z1063⟩,⟨Z2155,Z7048,Z2155,Z2155⟩,Z3068⟩,⟨⟨Z255,Z4598,Z255,Z255⟩,⟨(R Z1366 u28 28),Z5814,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2344 u111 111),Z7251,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3264⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4946 u76 76) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1765,Z6716,Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z7626,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R u79 Z742 79),(R Z5150 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1940 40),Z6876,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u127 (R u103 Z2846 103) 127),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4336,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5656 u96 96) u106 106),Z1129,Z1129⟩,⟨(R Z2237 u111 111),Z7102,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3124⟩,⟨⟨(R Z296 u86 86),(R Z4670 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 Z1479 94),Z6030,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u48 Z2364 48),Z7281,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3320⟩,⟨⟨Z580,(R (R Z5009 u76 76) u96 96),Z580,Z580⟩,⟨Z1820,Z6744,Z1820,Z1820⟩,⟨Z2664,(R Z7760 u116 116),Z2664,Z2664⟩,Z3639⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5184,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1974 u104 104),Z6907,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u49 Z2932 49),(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4466,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1257,(R (R Z5735 u96 96) u106 106),Z1257,Z1257⟩,⟨Z2256,Z7161,Z2256,Z2256⟩,(R Z3200 u30 30)⟩,⟨⟨(R u40 Z366 40),(R Z4789 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6182,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R Z7304 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨(R u79 Z660 79),(R (R Z5039 u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1846,Z6773,Z1846,Z1846⟩,⟨(R u113 Z2744 113),Z7811,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3718⟩,⟨⟨(R u20 Z876 20),(R (R Z5370 u86 86) u96 96),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6941,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,Z2989,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),(R Z5409 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2143,Z7029,Z2143,Z2143⟩,(R u63 Z3031 63)⟩,⟨⟨(R u1 Z213 1),Z4553,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1320 94),Z5782,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2319 u47 47),Z7193,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z4910 u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1735,Z6334,Z1735,Z1735⟩,⟨(R u49 Z2543 49),(R Z7480 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3527⟩,⟨⟨Z715,Z5093,Z715,Z715⟩,⟨Z1922,Z6854,Z1922,Z1922⟩,(R Z2801 u86 86),Z3817⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4276 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),(R (R Z5535 u96 96) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2210 u47 47),Z7052,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3094 u28 28)⟩,⟨⟨Z266,Z4620,Z266,Z266⟩,⟨(R u92 Z1376 92),(R Z5842 u106 106),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u48 Z2349 48),Z7255,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u63 Z3269 63)⟩,⟨⟨Z512,(R (R Z4951 u76 76) u86 86),Z512,Z512⟩,⟨(R Z1788 u39 39),Z6726,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2597 49),Z7742,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩,⟨⟨(R u79 Z747 79),Z5156,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1956,(R Z6882 u116 116),Z1956,Z1956⟩,(R u127 (R u103 Z2852 103) 127),Z3868⟩⟩,⟨⟨⟨Z87,Z4366,Z87,Z87⟩,⟨(R u88 Z1159 88),(R Z5690 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2242,Z7132,Z2242,Z2242⟩,(R u127 Z3151 127)⟩,⟨⟨Z300,Z4692,Z300,Z300⟩,⟨(R u94 Z1483 94),Z6050,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2382,Z7285,Z2382,Z2382⟩,Z3327⟩,⟨⟨(R Z591 u28 28),(R Z5016 u76 76),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u40 Z1824 40),Z6749,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2668,Z7765,Z2668,Z2668⟩,Z3649⟩,⟨⟨(R u79 Z786 79),Z5191,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u103 Z2019 103),Z6913,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2947 113),Z4028⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4480,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1264,(R Z5750 u96 96),Z1264,Z1264⟩,⟨(R u48 Z2260 48),Z7165,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u94 Z3210 94)⟩,⟨⟨Z390,(R Z4796 u86 86),Z390,Z390⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6214,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z7358,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3451⟩,⟨⟨Z682,(R Z5045 u76 76),Z682,Z682⟩,⟨(R (R Z1865 u104 104) u116 116),Z6778,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2762,(R Z7816 u116 116),Z2762,Z2762⟩,Z3735⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5375 u86 86) u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2105,(R Z6968 u116 116),Z2105,Z2105⟩,Z2995,(R Z4084 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4155,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z5436 u106 106),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z2147,(R Z7035 u116 116),Z2147,Z2147⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z227 65),(R Z4564 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u92 Z1326 92) 94),(R Z5796 u106 106),(R u94 (R u92 Z1326 92) 94),(R u94 (R u92 Z1326 92) 94)⟩,⟨Z2329,(R Z7199 u116 116),Z2329,Z2329⟩,(R u127 Z3252 127)⟩,⟨⟨Z459,(R Z4916 u76 76),Z459,Z459⟩,⟨Z1751,Z6566,Z1751,Z1751⟩,⟨(R u49 Z2547 49),Z7485,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨(R u15 Z726 15),(R Z5120 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1928 40),Z6861,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R Z2805 u86 86),Z3832⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4288 u86 86) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z5591 u106 106),Z1082,Z1082⟩,⟨Z2217,(R Z7065 u116 116),Z2217,Z2217⟩,Z3100⟩,⟨⟨Z272,(R Z4652 u106 106),Z272,Z272⟩,⟨(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),(R Z5850 u106 106),(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96)⟩,⟨Z2354,Z7263,Z2354,Z2354⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z550 79),(R Z4970 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u103 Z1798 103),Z6730,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2633 113),Z7746,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3617⟩,⟨⟨(R u79 Z754 79),Z5162,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1960,Z6891,Z1960,Z1960⟩,(R Z2881 u24 24),Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4384,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,(R Z5714 u96 96),Z1181,Z1181⟩,⟨(R u48 Z2247 48),Z7136,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z334 79),Z4724,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1536 94),(R Z6090 u116 116),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7289,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3378⟩,⟨⟨(R u79 Z645 79),(R (R Z5022 u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u40 Z1829 40),Z6756,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2719 49),Z7770,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3690⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5333 u86 86) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6917,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R u113 Z2956 113),Z4048⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4492,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1285,Z5756,Z1285,Z1285⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7170 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3214⟩,⟨⟨(R Z401 u104 104),(R Z4856 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6226,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2530 113),Z7387,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨(R Z695 u30 30),(R Z5055 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6791,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2769,(R Z7837 u116 116),Z2769,Z2769⟩,Z3759⟩,⟨⟨(R u20 Z924 20),(R Z5381 u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2121,(R Z6998 u116 116),Z2121,Z2121⟩,(R Z3012 u106 106),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4170,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,(R Z5466 u106 106),Z1031,Z1031⟩,⟨Z2151,Z7043,Z2151,Z2151⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z239 65),Z4584,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1330 92),(R Z5801 u106 106),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2340,Z7222,Z2340,Z2340⟩,(R u127 Z3257 127)⟩,⟨⟨Z478,(R (R (R Z4941 u76 76) u86 86) u96 96),Z478,Z478⟩,⟨(R Z1760 u106 106),(R Z6706 u116 116),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2551 49),Z7591,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3560⟩,⟨⟨(R u15 Z732 15),(R Z5143 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1936 40),Z6872,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u127 Z2834 127),Z3849⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4310 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5632 u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2225,Z7080,Z2225,Z2225⟩,(R u92 Z3110 92)⟩,⟨⟨Z284,(R Z4663 u106 106),Z284,Z284⟩,⟨Z1447,Z5868,Z1447,Z1447⟩,⟨(R u48 Z2360 48),Z7271,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5002 u76 76) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u103 Z1809 103),Z6735,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2645 u116 116),(R Z7756 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3632⟩,⟨⟨(R u15 Z761 15),(R Z5173 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1970,Z6900,Z1970,Z1970⟩,Z2912,Z3951⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4442 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5722 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2252,Z7151,Z2252,Z2252⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z343 79),(R Z4752 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z6106,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z7294,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3417⟩,⟨⟨(R u79 Z656 79),(R Z5027 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1835 40),(R Z6761 u116 116),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2733 113),Z7803,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5363 u86 86) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6929 u116 116),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,Z2977,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4512,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1296,(R Z5768 u106 106),Z1296,Z1296⟩,⟨(R (R Z2293 u76 76) u112 112),Z7178,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u94 Z3219 94)⟩,⟨⟨(R u1 Z424 1),Z4865,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R Z7396 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3491⟩,⟨⟨Z704,(R Z5078 u86 86),Z704,Z704⟩,⟨Z1896,Z6842,Z1896,Z1896⟩,⟨Z2781,(R Z7843 u116 116),Z2781,Z2781⟩,Z3764⟩,⟨⟨Z961,(R Z5388 u86 86),Z961,Z961⟩,⟨(R Z2133 u106 106),Z7007,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3016 u106 106),(R Z4114 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21252 ok21252)
