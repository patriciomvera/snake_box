import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s29993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 945863679390810148) (lf 57349)) (node (lf 7046897701) (lf 113262784528456) (lf 7046897701) (lf 7046897701)) (node (lf 15101190289) (lf 783720898799976492) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 945863680263340100) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 3391869) (lf 1044942872669356092) (lf 13624500363)) (node (lf 131953073684624) (lf 1080943082922508304) (lf 131953073684624) (lf 131953073684624)) (node (lf 48934106603545) (lf 1008901980485746734) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135041812513980596) (lf 127552476479524) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626131) (lf 123156241842200) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986675685277846) (lf 783720896249823256) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101304989) (lf 1135020364117164104) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 972892977360470098) (lf 1007735) (lf 1007735))) (node (node (lf 990878240020267148) (lf 810743601377476654) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 1135030259721961496) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 122610043125848) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 1098959680723779604) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335435) (lf 3391835) (lf 765703200144965670) (lf 1335435)) (node (lf 102816082649227) (lf 1135020366734786638) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380672499858) (lf 819749698234925100) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200723048) (lf 972892974609006674) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973579) (lf 734172510832263184) (lf 7969939303522319876164) (lf 1140973579)) (node (lf 8929061900174174208146) (lf 774698308798349328) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426767385) (lf 981883680853655604) (lf 66526426767385) (lf 66526426767385)) (node (lf 66528306077785) (lf 882798994580340778) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 963870385950048390) (lf 837759151358033948) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 1008901980485435416) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 131949449314376) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 747674506507878412) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 878301994975412276) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442498) (lf 6641611578635998052380) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032805) (lf 1044912086343999500) (lf 8121032805) (lf 8121032805)) (node (lf 3522861) (lf 1044916484390223892) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 7748434245155675324458) (lf 13221666949)) (node (lf 59927477723149) (lf 117660831383638) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133264076821) (lf 94566053740588) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896947) (lf 828739306377379852) (lf 7986896947) (lf 7986896947))) (node (node (lf 149535729000462) (lf 981891930814890000) (lf 8560280150977884684358) (lf 149535729000462)) (node (lf 31339638464533) (lf 9297978747454954586128) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 9298140896832749518900) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 909828288926007352) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 89620667629596) (lf 10537361547) (lf 10537361547)) (node (lf 137451504222362) (lf 100063611633688) (lf 137451504222362) (lf 137451504222362)) (node (lf 1876131) (lf 1135026961187029076) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 765688906493804556) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 107214598111286) (lf 1319069) (lf 1319069)) (node (lf 12175328519691862294538) (lf 837755298235498524) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 6375833636) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 9003056024455457079316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79174032212100) (lf 3539315) (lf 972875381952970802) (lf 79174032212100)) (node (lf 11745452175) (lf 131954482544752) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415315) (lf 819750795330633774) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867093) (lf 945837294735736852) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 98960543219736) (lf 9003002018643323879512) (lf 12013707411)) (node (lf 134152768102548) (lf 9298167898639304491024) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725987057749) (lf 1135007169977974838) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852565098911132447113276) (lf 891820487486259268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127537679366701088780) (lf 927848737165393964) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11658900734476825231388) (lf 113257751363608) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7852630117) (lf 9298240000213807661152) (lf 7852630117) (lf 7852630117)) (node (lf 3227925) (lf 8560172032700990390284) (lf 3227925) (lf 3227925))) (node (node (lf 88255274414894044026257412) (lf 927843788759089210) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1810573) (lf 1134992876326518812) (lf 1810573) (lf 1810573)) (node (lf 139104396091627) (lf 882798991828877354) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211591) (lf 97860561813540) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 1098986069003108388) (lf 155659)) (node (lf 162734700691492) (lf 123156241842248) (lf 162734700691492) (lf 162734700691492)) (node (lf 131956429406352) (lf 810742495758942252) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 1062957271447494724) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652990688889487364) (lf 3506557) (lf 1044953867785797692) (lf 9887652990688889487364)) (node (lf 63225878454323) (lf 6420169578360718196752) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526426882121) (lf 8265105211006091182126) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147495) (lf 801732002264268838) (lf 8121147495) (lf 8121147495))) (node (node (lf 98966516703378) (lf 10939727896) (lf 98966516703378) (lf 98966516703378)) (node (lf 3825655861) (lf 927836086473162776) (lf 3825655861) (lf 3825655861)) (node (lf 794719) (lf 131948912214088) (lf 794719) (lf 794719)) (node (lf 909407) (lf 990910674404868184) (lf 909407) (lf 909407))) (node (node (lf 270351) (lf 927848737299611694) (lf 270351) (lf 270351)) (node (lf 97926681115941660810297348) (lf 6420241642551826022428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 134149546344543) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 7748380189865518874644) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 8560090982201348735014) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 119859854393428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133264076883) (lf 963864884029227052) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194345) (lf 990910671653404760) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239499) (lf 783715955024183312) (lf 8117540277710028996676) (lf 3154239499)) (node (lf 31339638579237) (lf 783705505637187600) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034163414) (lf 1135006070465953844) (lf 15034163414) (lf 15034163414)) (node (lf 113643491687329514818043960) (lf 1044928581165973546) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252200188107210772) (lf 89620667334684) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624059232299) (lf 819754091852234776) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272225) (lf 1008919572671791182) (lf 15101272225) (lf 15101272225)) (node (lf 8658067569) (lf 76969840771084) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 927848737702264884) (lf 1269903) (lf 1269903)) (node (lf 48933166964805) (lf 8855220867485170778140) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032777) (lf 81370236289044) (lf 8121032777) (lf 8121032777)) (node (lf 3457327) (lf 8117450179329202356244) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9666409167489918418951) (lf 3244397) (lf 891806189405831210) (lf 9666409167489918418951)) (node (lf 15906218155) (lf 1008926176385433690) (lf 15906218155) (lf 15906218155)) (node (lf 64327672045637) (lf 8265123224305089069100) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577896691) (lf 972854494453497868) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 1080971122617221136) (lf 8560262138778398425162) (lf 9731940489)) (node (lf 64325524299813) (lf 963849490866438160) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675210) (lf 1080962874669400116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 1044936277747367992) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 783720904101576748) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 1080966172666970136) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892515) (lf 131949449314388) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 8117333081340843999244) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 981884785264377910) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 85767544700956) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 115455096930340) (lf 16040943787) (lf 16040943787)) (node (lf 3178813) (lf 801734195516096548) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9664798852) (lf 3342709) (lf 1098976173398392882) (lf 9664798852)) (node (lf 96218744414351) (lf 702640708586242064) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 9297978763947629002798) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329169461) (lf 1098959682066612244) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013756563) (lf 102258473984024) (lf 9003056064037875679324) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 774704900767711256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839492374438441861204) (lf 102262635036730) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719085) (lf 1044942874817134660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736230924) (lf 963877534184423468) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 131948912214040) (lf 1515681) (lf 1515681)) (node (lf 7852564517) (lf 81372988039188) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 8707854071681992327180) (lf 3375385) (lf 3375385))) (node (node (lf 3691307015) (lf 963872585778118714) (lf 3691307015) (lf 3691307015)) (node (lf 61028197556295) (lf 981870488727535644) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177901) (lf 891810589130145842) (lf 16175177901) (lf 16175177901)) (node (lf 3342663) (lf 101159096746020) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1044953867785797668) (lf 1204357)) (node (lf 58827831877675) (lf 138551552344136) (lf 58827831877675) (lf 58827831877675)) (node (lf 102158438020456222141603906) (lf 8264952087519248678956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 990900776048754758) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049483) (lf 3441023) (lf 1062970465587003452) (lf 95118293049483)) (node (lf 92487031319405306755432466) (lf 8264843985735028801552) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769429) (lf 1080959576134516782) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 972868788104658982) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 774708756574732316) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 1080958476085461016) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 1080981565829988424) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 1044956068956667996) (lf 2105591) (lf 2105591))) (node (node (lf 778267) (lf 1008901984982138926) (lf 778267) (lf 778267)) (node (lf 47834058006599) (lf 7600833263271384809500) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 828739303625916428) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 8560090972305744085012) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 1062940778772791334) (lf 2483200005)) (node (lf 24741897609229) (lf 131948912214083) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995625029) (lf 1135001672419442732) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952557) (lf 1062970465587028060) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 9003002007648207601732) (lf 11745222791)) (node (lf 33538661834773) (lf 810727102596153360) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 9298086853637220974644) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 97865662169138) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 981874339434151964) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1008905279020367896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 8265123242996786741326) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 990868890009763852) (lf 8657969249) (lf 8657969249))) (node (node (lf 1318945) (lf 981891933230809140) (lf 1318945) (lf 1318945)) (node (lf 1477237858288345158) (lf 8043591149838238384156) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 15638249700) (lf 945837291984273428) (lf 15638249700) (lf 15638249700)) (node (lf 3326259) (lf 7969939277134040809492) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 1062942977796046890) (lf 13355786375)) (node (lf 1433647) (lf 1135026965952036954) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1008900882584829996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 1098955284020101132) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187977) (lf 1135014318145765392) (lf 9003074068540780544074) (lf 1187977)) (node (lf 93091568025198314593337364) (lf 1134986279256653840) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956382669815962) (lf 1080963973643829302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 108860778528828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 878300894926897196) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 123151745351704) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 1080981566367072342) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 828739301277106188) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 1080963977066709046) (lf 1368227) (lf 1368227)) (node (lf 1941707) (lf 85769960620060) (lf 1941707) (lf 1941707)) (node (lf 1941613) (lf 129749620613156) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 909820588183601188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033517067) (lf 3424633) (lf 972878680487854136) (lf 5033517067)) (node (lf 1071952929991475342) (lf 819734300642705424) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191327264458147414166) (lf 1080959575597318190) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676543674628493180980) (lf 101164197019684) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004497941) (lf 13086818328) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 85766739034136) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441811996) (lf 8855446063959214129210) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153060609606975708) (lf 945864782526431302) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521223348365) (lf 1008913530458210348) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 1080981565829988376) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 101164197339192) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 801722100888141844) (lf 3490073) (lf 3490073))) (node (node (lf 819750800901554310) (lf 1008913531397734458) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 9298167905236374257692) (lf 16040714439) (lf 16040714439)) (node (lf 16980484269) (lf 107758515421244) (lf 16980484269) (lf 16980484269)) (node (lf 3162443) (lf 107756703416356) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1062970465587003428) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1008919579315667022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222074355730) (lf 819749695013699628) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323242088) (lf 972888576562495562) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246853) (lf 95668450910254) (lf 1099008059235991612) (lf 10537246853)) (node (lf 133603213631667) (lf 774698305577123856) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426865689) (lf 8855274923874838855732) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 1098969577671262246) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 810737553593761820) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 819750793317302296) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 119854821228616) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 1099005861554978920) (lf 2056431) (lf 2056431))) (node (node (lf 516111) (lf 95668451344430) (lf 516111) (lf 516111)) (node (lf 98531217821732469624815622) (lf 8264916049926136627228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 909804096918732812) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162411) (lf 7748461254658811691028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 9002956955159259398182) (lf 10000343173)) (node (lf 59926403964941) (lf 981902379597906006) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 963864884029325356) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105585) (lf 666609719791747084) (lf 2105585) (lf 2105585))) (node (node (lf 1187857) (lf 107212047974416) (lf 7969939304621831503942) (lf 1187857)) (node (lf 64324987412501) (lf 8855247882485865283600) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033349713947) (lf 98964100251700) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599019) (lf 1098976174741028914) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 1008892084880957468) (lf 6107127827) (lf 6107127827)) (node (lf 138001260044443) (lf 100060390408216) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1080981565829988436) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 6272640659568023879692) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214797329) (lf 1135014320561684532) (lf 2214797329) (lf 2214797329)) (node (lf 50033081278475) (lf 9297969746852769595420) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 1062930883168428052) (lf 7315742763) (lf 7315742763)) (node (lf 3473719) (lf 8560262109091584475156) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 8707854088174666743850) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 123158389522528) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254295) (lf 1135001672419835948) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 828743704423890964) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 107213926793240) (lf 8560280157574954451026) (lf 5570207763)) (node (lf 134702591025301) (lf 1080943082922999824) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555816989) (lf 1080963973643927606) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 120955406614588) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 94568939323436) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658617006051033448476) (lf 113255335444504) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7315726437) (lf 1080983765390327898) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 990868890009960460) (lf 3440913) (lf 3440913))) (node (node (lf 3020201989) (lf 1135007172595253302) (lf 3020201989) (lf 3020201989)) (node (lf 1810629) (lf 981870486714220572) (lf 1810629) (lf 1810629)) (node (lf 13429734148749317144620) (lf 972868785353195558) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260741) (lf 1044928579017981988) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624254603) (lf 3539321) (lf 9002893914660080746552) (lf 13624254603)) (node (lf 1417361) (lf 79170474541072) (lf 1417361) (lf 1417361)) (node (lf 1777753) (lf 8265069182209072152622) (lf 1777753) (lf 1777753)) (node (lf 138554908754148) (lf 111059801817124) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 83417800140907063963435012) (lf 117658683621400) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 981870486713761816) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 981897974504865864) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 1062958372838277190) (lf 1056891) (lf 1056891))) (node (node (lf 720662262378037388) (lf 94566053601324) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1614019) (lf 1080983764853276696) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 108860778733638) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 945837291111481364) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707295297670) (lf 107214866939962) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843407) (lf 6641611587432091074604) (lf 1843407) (lf 1843407)) (node (lf 7584211047) (lf 118753631862844) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 120952453562404) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 990899676335603748) (lf 90117)) (node (lf 162731479318564) (lf 13086916680) (lf 162731479318564) (lf 162731479318564)) (node (lf 1974497) (lf 8264925065921484406828) (lf 1974497) (lf 1974497)) (node (lf 16175194347) (lf 972885278027612228) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 3416479) (lf 1098986069003108412) (lf 1155085)) (node (lf 1466419) (lf 79172890460176) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1080959575597416494) (lf 53332287348809) (lf 53332287348809)) (node (lf 138554908639412) (lf 129751499767844) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 99516339626117) (lf 123158389325848) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986675685179542) (lf 810742494416699416) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218653) (lf 117653516222536) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 990907375869984850) (lf 1007727) (lf 1007727))) (node (node (lf 990879889489035404) (lf 819750800632234030) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042054213) (lf 131949449314328) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577798375) (lf 120955406639196) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 6567788569145960087572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3490139) (lf 8560054953404329705510) (lf 1597579)) (node (lf 6862972516324592599178) (lf 1135020368882270286) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1089988771729391762) (lf 9297978762848117375020) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200706664) (lf 990907373118521426) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140973575) (lf 878287698908119056) (lf 8117513256112264724548) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 9297933711458680799248) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103972048137830297584173128) (lf 1008905279020531764) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445950943320) (lf 891806193835098154) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48929945346069) (lf 878304192388087836) (lf 48929945346069) (lf 48929945346069)) (node (lf 33539064487979) (lf 1080959575597105176) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450662432) (lf 1135039055815114824) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153058960071049438) (lf 765688905285795852) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1319055) (lf 837768497676632116) (lf 1319055) (lf 1319055)) (node (lf 963883583311200390) (lf 6715398554930970476572) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642313) (lf 1062926485121916940) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 1098959680723976212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 882786900221427845) (lf 3309923) (lf 9002812842170206535722) (lf 882786900221427845)) (node (lf 11068532865973856059428) (lf 1135024764781297750) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327403610181) (lf 1135001672419541036) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332403) (lf 76974941241356) (lf 8255332403) (lf 8255332403))) (node (node (lf 149535729000460) (lf 1008895936393117712) (lf 9003002008747719229510) (lf 149535729000460)) (node (lf 64325255864357) (lf 8264979093723850162192) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 8855446060660679245876) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 945857085945036856) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 107212853674012) (lf 12550643867) (lf 12550643867)) (node (lf 1126002723126591642) (lf 1135007169977434136) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 1080987063388209236) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 7231889365801174908940) (lf 3219847) (lf 3219847))) (node (node (lf 15100813469) (lf 927848737836482614) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 8264979100320919928860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 107758515421220) (lf 15906726091) (lf 15906726091)) (node (lf 3440955) (lf 765703198936973348) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79174032212100) (lf 3178869) (lf 990889780730888242) (lf 79174032212100)) (node (lf 16040452267) (lf 1135039058432458864) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 8264961095818015064110) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867061) (lf 972858892500008980) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 107214463729688) (lf 9003056061838852423768) (lf 14161191059)) (node (lf 1499191) (lf 1080943083460100112) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 102260219117626) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 945863683014803524) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280084) (lf 94568939421740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 117653516222488) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1135030259722158176) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 8117540246923703418892) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 927848738104918074) (lf 1368103) (lf 1368103)) (node (lf 1941645) (lf 8265105201110486532124) (lf 1941645) (lf 1941645)) (node (lf 16980484331) (lf 891806191083634730) (lf 16980484331) (lf 16980484331)) (node (lf 3227975) (lf 972875381952888868) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 990907372917112868) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 131954482479176) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 810742496564248620) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1099000917779185732) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997286160605194) (lf 3539325) (lf 1062968266563715132) (lf 9887652997286160605194)) (node (lf 32439284424723) (lf 6641530507245635469328) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106505241) (lf 8855401021365870575662) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121147479) (lf 828753600028540966) (lf 8121147479) (lf 8121147479))) (node (node (lf 98966046916740) (lf 13087211544) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772813337) (lf 94563637493784) (lf 31339772813337) (lf 31339772813337)) (node (lf 778331) (lf 8053751880) (lf 778331) (lf 778331)) (node (lf 909375) (lf 1044953869933412440) (lf 909375) (lf 909375))) (node (node (lf 778273) (lf 95668451049518) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 6641602571436743295004) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 666609717040283660) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 9002758786880050085908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3293533) (lf 882796790993616934) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 123156241842260) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369477) (lf 1008900880974020652) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974511) (lf 1062968266563772504) (lf 1974511) (lf 1974511))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 8560262135479863541828) (lf 5301985295)) (node (lf 31339638579221) (lf 783705508053106704) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777878) (lf 927840484922605620) (lf 1777878) (lf 1777878)) (node (lf 113643749955258445145505848) (lf 1062942979675488298) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028832560988180) (lf 107212853379100) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 67623924949035) (lf 98960878764056) (lf 67623924949035) (lf 67623924949035)) (node (lf 9445746397716005191840) (lf 1080977167783460942) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067553) (lf 882782497342259212) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 107214463991860) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 9297942725255005323292) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033582820) (lf 882786897200971796) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506479) (lf 8560172037099036901396) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3260781) (lf 972870983906459690) (lf 9597689991)) (node (lf 130303739125901) (lf 1080983768276009050) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995510293) (lf 981879284820557868) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846332147) (lf 990868892963012620) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940489) (lf 89619862323216) (lf 9002983996548232970314) (lf 9731940489)) (node (lf 64325524299797) (lf 1008885487811231760) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 9298239976024551850036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 1062950676256882744) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 810742494416699427) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 113254932742168) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 1135039055815114836) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 8560054939110678544396) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 981891933365026870) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 981870486714122268) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 118753631862820) (lf 16846250187) (lf 16846250187)) (node (lf 3277117) (lf 828755793682972708) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1138699) (lf 3252619) (lf 8560262125584258891826) (lf 1138699)) (node (lf 131403384971431) (lf 774698303697911824) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 927837185985019950) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582389332) (lf 91268592222244) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 102265520603160) (lf 9003074078436385194076) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 783712100156669976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839366271999406669852) (lf 1135009369000837178) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527069) (lf 1062957273326649412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 981879287706239020) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105529) (lf 8053751832) (lf 2105529) (lf 2105529)) (node (lf 6778560549) (lf 9127583780) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 8707908114877520871436) (lf 3408153) (lf 3408153))) (node (node (lf 6912663591) (lf 963877535123947578) (lf 6912663591) (lf 6912663591)) (node (lf 12322920488879339945998) (lf 9298140883638609985564) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980484325) (lf 909824987639660594) (lf 16980484325) (lf 16980484325)) (node (lf 3375433) (lf 972878680487821348) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1062968266563715108) (lf 1335429)) (node (lf 32438747488267) (lf 113262784577614) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 8855247897879028072492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 1044943972181205062) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 3506559) (lf 1098999263142838332) (lf 10537246859)) (node (lf 102816619602099) (lf 9297861653864642740240) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332287332377) (lf 9298239972726016966702) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 990883186614173734) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 878296495806578716) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 94566053412888) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 117655797940296) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 1062970467466182748) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 1008913530592428078) (lf 188431) (lf 188431)) (node (lf 98531217821735768226848834) (lf 774704903452196892) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 76972189777932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 9002812830075578630164) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 7748515307749944885286) (lf 4630683653)) (node (lf 59926403964965) (lf 131954482479188) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045651) (lf 927836086876094508) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974509) (lf 1098999263142838335) (lf 1974509) (lf 1974509))) (node (node (lf 13892706439) (lf 878301992559493136) (lf 8707908145663846449220) (lf 13892706439)) (node (lf 64325524299827) (lf 810727103401459728) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 981883680853753908) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 891810591881609266) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 981891931620196380) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 1080962874132037656) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 1008919574282502222) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 1044912086343516172) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830105) (lf 1008905283517022260) (lf 2214830105) (lf 2214830105)) (node (lf 1477237858288345156) (lf 8264952078723155656732) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 16108036326) (lf 972858889748545556) (lf 16108036326) (lf 16108036326)) (node (lf 3375413) (lf 8117513229723985657876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 1098971775351881770) (lf 11208351879)) (node (lf 61026049810471) (lf 1080987066810892384) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 9298167914032467279916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 81372987555860) (lf 16577880243) (lf 16577880243))) (node (node (lf 1319057) (lf 89620666875928) (lf 8117540285406610391122) (lf 1319057)) (node (lf 101716973740181) (lf 8043708236831480463376) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 100063611781174) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 111059801817148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025421) (lf 819749701120606252) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 131948912115736) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990819) (lf 8855446081551400173658) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 7969822179145682452492) (lf 3326221) (lf 3326221))) (node (node (lf 1400995) (lf 1080971125167358006) (lf 1400995) (lf 1400995)) (node (lf 1663117) (lf 1134992876326420508) (lf 1663117) (lf 1663117)) (node (lf 68727060930667) (lf 801731999512805414) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 945849385739436068) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 990893079265771576) (lf 9597722763)) (node (lf 1433773) (lf 837748699420622864) (lf 1433773) (lf 1433773)) (node (lf 9076798002144061571222) (lf 95665565270062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434676557187076642734132) (lf 9127297060) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46731190542357) (lf 113262784528408) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 927827290380009496) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 1080966173204283450) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606910172) (lf 972886380290703430) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506840682645) (lf 1080958479508570156) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 117655797940248) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9127321660) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 828743699055018004) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981531652258) (lf 1080966176089964602) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893165199) (lf 1080949680529866780) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167084) (lf 108858027065404) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195211) (lf 111055640952868) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1098999263142838308) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 1080977171206242382) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953375891) (lf 819749695819005996) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323242088) (lf 990902975072010314) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11611119757) (lf 13086818339) (lf 7969885260326791331908) (lf 11611119757)) (node (lf 6863008549520194945170) (lf 774698306382430224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769417) (lf 837768494790950964) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 801734201287524394) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 878300893853155356) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 95662343831576) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695256) (lf 1080987063388209224) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056415) (lf 1099008060578234476) (lf 2056415) (lf 2056415))) (node (node (lf 778255) (lf 107214061633582) (lf 778255) (lf 778255)) (node (lf 98531217821735768159698950) (lf 8855211860285916020764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161895) (lf 945832893937762316) (lf 7584161895) (lf 7584161895)) (node (lf 3309867) (lf 9002839851673342902292) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 8560262118987189125158) (lf 13221568645)) (node (lf 33538124849165) (lf 1008923975214694486) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158293) (lf 981879282807242796) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 76974941044748) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971784716) (lf 927848735286345744) (lf 8117513257211776352326) (lf 1224996691971784716)) (node (lf 33538930286629) (lf 810727105817378832) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961290) (lf 1135006070466052148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 101164197052472) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 1008913529384468508) (lf 3959644171) (lf 3959644171)) (node (lf 102816283967642) (lf 100061195714584) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925349) (lf 117655797940308) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 747674507984289804) (lf 2105585) (lf 2105585))) (node (node (lf 6509830169) (lf 837769597188259894) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519692063694914) (lf 819740899725983772) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960491) (lf 1099000914557960212) (lf 7449960491) (lf 7449960491)) (node (lf 3506487) (lf 9002983966861419020308) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 9003001993354556440618) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 1135030262339436640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 810743596075876398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 81372987752468) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 95668450738200) (lf 9003002015344788996178) (lf 5570453523)) (node (lf 101167217918100) (lf 1134986279256752144) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725718605909) (lf 8265123229802647207990) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 127552476479548) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 94562832375852) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900734477227950124) (lf 981897974504865816) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7852597349) (lf 9298239996915272777818) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 1044912086343712780) (lf 3457297) (lf 3457297))) (node (node (lf 6778363941) (lf 1135014320695902262) (lf 6778363941) (lf 6778363941)) (node (lf 1941701) (lf 1008892084881096732) (lf 1941701) (lf 1941701)) (node (lf 13429788193594314407980) (lf 990883183862710310) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293509) (lf 1062942977795899428) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476787339) (lf 3187075) (lf 9002956965054864048184) (lf 11476787339)) (node (lf 1974445) (lf 963849490866044944) (lf 1974445) (lf 1974445)) (node (lf 53332287348821) (lf 8855364992568851546158) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 115457848393764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 83418980732527781374738436) (lf 117660831105048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968418983) (lf 1008892084880637976) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 1008919572671742024) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 1098987169857306694) (lf 1056887) (lf 1056887))) (node (node (lf 8117288054694580748428) (lf 107213927415852) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 1135026961187029016) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 111059801989194) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 972858889278357524) (lf 3522845) (lf 3522845))) (node (node (lf 3825524773) (lf 1135009371618508858) (lf 3825524773) (lf 3825524773)) (node (lf 1974479) (lf 6715398563727063498796) (lf 1974479) (lf 1974479)) (node (lf 7584211023) (lf 120952655151164) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 127550328635428) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90119) (lf 3539279) (lf 1044942872669356068) (lf 90119)) (node (lf 1333122668064718884) (lf 117660831105096) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1843345) (lf 783720901215895596) (lf 1843345) (lf 1843345)) (node (lf 16175194343) (lf 990899676537126980) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957921293) (lf 3441021) (lf 1098993765584617532) (lf 24740957921293)) (node (lf 32439284441139) (lf 1134986279256260624) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769431) (lf 95665565368366) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 134149546344484) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 131952334995480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107986125593821334) (lf 819749693805658136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353181) (lf 119852807913544) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 1044950571398529106) (lf 1007711) (lf 1007711))) (node (node (lf 270363) (lf 878301994572759086) (lf 270363) (lf 270363)) (node (lf 11953940565910847266882) (lf 1135039055815114776) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257863) (lf 127552476479583) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 747678906030800916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3178845) (lf 8707628905994274553894) (lf 1335443)) (node (lf 8633913991695816810658) (lf 117660831105108) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089990970752647314) (lf 927836086473392172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 132507192107241) (lf 1062964968028889170) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154255887) (lf 774708755769425936) (lf 8560235113882099269700) (lf 3154255887)) (node (lf 1482805) (lf 6641611572038928285712) (lf 1482805) (lf 1482805)) (node (lf 15034163414) (lf 1080962874132201524) (lf 15034163414) (lf 15034163414)) (node (lf 113643749955258445950943288) (lf 909820592344612906) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598996) (lf 89620667236380) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67624059232307) (lf 95665565057048) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101305049) (lf 138546787582024) (lf 15101305049) (lf 15101305049)) (node (lf 2105473) (lf 801717702841630732) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 98966985834548) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 7600842270470639566876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121098345) (lf 81370236092436) (lf 8121098345) (lf 8121098345)) (node (lf 3408175) (lf 7748515297854340235284) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3342691) (lf 828755793951522858) (lf 1105927)) (node (lf 11068532865973856010252) (lf 1135024766928781398) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933972254741) (lf 8265105209906579554348) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718199347) (lf 882782501905924108) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956877) (lf 1008913528579162128) (lf 9003074066341757288518) (lf 9731956877)) (node (lf 64325255864341) (lf 927820693310603280) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 1008905280631341108) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 972878683709308984) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 1134996726765027356) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504365) (lf 927843783054671896) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990887) (lf 123153356161108) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 7748398199865981878284) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 107214598209590) (lf 1319057) (lf 1319057)) (node (lf 14698537163) (lf 837755300651417628) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 108858027065380) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 91263491948580) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9195012228) (lf 3277173) (lf 1044932977064640562) (lf 9195012228)) (node (lf 11745419407) (lf 1135039060579942512) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415303) (lf 8855256906177794457646) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306045013) (lf 990873291009523732) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013723795) (lf 100066497314840) (lf 9003074076237361938520) (lf 12013723795)) (node (lf 30239992635415) (lf 9298239956233342550032) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 1008908577555415098) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 972885280779075652) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280076) (lf 107213927120940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 119852807913496) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1135039055815180400) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 8560262104693537964044) (lf 3293461) (lf 3293461))) (node (node (lf 3691372583) (lf 102265520816186) (lf 3691372583) (lf 3691372583)) (node (lf 1062970471896088716) (lf 8265123215508996046876) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726061) (lf 990885382885965866) (lf 15906726061) (lf 15906726061)) (node (lf 3260743) (lf 1044932977064558628) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 1098993765584617508) (lf 1106053)) (node (lf 32438747504683) (lf 13087211592) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 7896017206044386557996) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 909835982755938374) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997285959254020) (lf 3359103) (lf 1098997064119550012) (lf 9887652997285959254020)) (node (lf 63225878470707) (lf 702640711539064848) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882073) (lf 8855446057362144362542) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147447) (lf 91268592402470) (lf 8121147447) (lf 8121147447))) (node (node (lf 810733704834072708) (lf 138549404860440) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 963864884028997656) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 138546787287112) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 1062968268442927192) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 107214061338670) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 6715389547731715719196) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 76972189581324) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 801722101559345172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3342685) (lf 972868784883204134) (lf 2483134469)) (node (lf 1417261) (lf 123158389325908) (lf 1417261) (lf 1417261)) (node (lf 64327403610195) (lf 1080958476085690412) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175177961) (lf 1098997064119550015) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222795) (lf 810737552788455440) (lf 9002983993249698086980) (lf 11745222795)) (node (lf 64325255864371) (lf 9297942718657935556624) (lf 64325255864371) (lf 64325255864371)) (node (lf 15034163414) (lf 8265069185507607035956) (lf 15034163414) (lf 15034163414)) (node (lf 113643749955257345633878072) (lf 1098971776694517802) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774806) (lf 963859940924637212) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 94905178124558541550665770) (lf 98961684070424) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843877) (lf 1135020364117213262) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 945832893064970252) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 963869287243235380) (lf 1237135) (lf 1237135)) (node (lf 57730333745223) (lf 810733699665920028) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582820) (lf 891794096455729172) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522863) (lf 9002893894868871446548) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 990885382684377130) (lf 10134560903)) (node (lf 15906218125) (lf 1080983770423492698) (lf 15906218125) (lf 15906218125)) (node (lf 64327672045589) (lf 9298140892434703007788) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662547) (lf 1044912088491556876) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715085) (lf 107212048367632) (lf 9003002010946742485066) (lf 10805715085)) (node (lf 64324987297813) (lf 1080943082922901520) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 1135006070466347060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 1098979473275912248) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698373275) (lf 810742501865848876) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 5637734424) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 8265123247394833252438) (lf 1925315) (lf 1925315)) (node (lf 3457287) (lf 8707628891700623392780) (lf 3457287) (lf 3457287))) (node (node (lf 352291) (lf 1008906383028650038) (lf 352291) (lf 352291)) (node (lf 1663173) (lf 1008892084880998428) (lf 1663173) (lf 1663173)) (node (lf 16846250155) (lf 120952655151140) (lf 16846250155) (lf 16846250155)) (node (lf 3326269) (lf 93462515236900) (lf 3326269) (lf 3326269)))) (node (node (node (lf 2885787659) (lf 3375481) (lf 9002983983354093436978) (lf 2885787659)) (node (lf 131403384971407) (lf 783705503086870544) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164759) (lf 95663149350958) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187077582389300) (lf 93467615510564) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161436819) (lf 107214866432024) (lf 9003074085033454960744) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 810733698323546136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861148) (lf 8265069188806141919290) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131228) (lf 1098986070345678916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230805) (lf 981891932693938220) (lf 121506572230805) (lf 121506572230805)) (node (lf 17181376672) (lf 138546787287064) (lf 17181376672) (lf 17181376672)) (node (lf 15906709733) (lf 91268592689190) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 9003074034455920082956) (lf 3424537) (lf 3424537))) (node (node (lf 127005875364007) (lf 981886984287633466) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 8855446047466539712540) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 972875382422962226) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424585) (lf 990893079265738788) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1098997064119549988) (lf 1597573)) (node (lf 58827831894059) (lf 963883583041880142) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 810742498980167724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 1062958370959122502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293082253) (lf 3539327) (lf 1062977062656868412) (lf 95118293082253)) (node (lf 133602945179827) (lf 6641602564839673528336) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426865737) (lf 1135002771931463726) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577880279) (lf 1044926382142717990) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 783715955829489692) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 1135001672419213336) (lf 3825639449) (lf 3825639449)) (node (lf 1827031) (lf 1008926169741606984) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 1098999264485212252) (lf 2105567) (lf 2105567))) (node (node (lf 516119) (lf 1080959579020197934) (lf 516119) (lf 516119)) (node (lf 98530627489893313900199942) (lf 7895981168451274506268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 882782499154460684) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 828743699323617300) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 8117450189224807006246) (lf 4630814725)) (node (lf 33538124898317) (lf 13087211604) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995624981) (lf 8265069181109560524844) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952553) (lf 1062977062656868447) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 837759150552727568) (lf 9003056050843736145988) (lf 13892968591)) (node (lf 29140480991253) (lf 7896017190651223769104) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626206978123) (lf 1008905279020630068) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 972875385174425650) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 1008892084880695324) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 98964099989528) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 9298167932724164952142) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 1062926485121433612) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214830097) (lf 1080962877555081268) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 8855247889082935050268) (lf 1663051) (lf 1663051)) (node (lf 16108036324) (lf 990873288258060308) (lf 16108036324) (lf 16108036324)) (node (lf 3359031) (lf 9002956945263654748180) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 8560262121186212380714) (lf 13355835527)) (node (lf 61026049810447) (lf 1080987068958376032) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 1080958476622889004) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 747678911131074580) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 107212852920344) (lf 8560262143176444936274) (lf 1204243)) (node (lf 134702591025331) (lf 981863889644453904) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555817045) (lf 1135007169977581622) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 115457848393788) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537319477261) (lf 878301994438541356) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 8053653528) (lf 68723570810909) (lf 68723570810909)) (node (lf 1597603) (lf 1008926171352268890) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 882782497342455820) (lf 3375377) (lf 3375377))) (node (node (lf 1466531) (lf 100066497855542) (lf 1466531) (lf 1466531)) (node (lf 14832722061) (lf 8043708243428550230044) (lf 14832722061) (lf 14832722061)) (node (lf 68727060930605) (lf 882796792805621798) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195205) (lf 972870983906312228) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10403029131) (lf 3473785) (lf 1098979471933276216) (lf 10403029131)) (node (lf 1433745) (lf 79169669234704) (lf 1433745) (lf 1433745)) (node (lf 9076798002144061472918) (lf 1135002771931070510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 107761266884644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801155093) (lf 10939432984) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 85767544340504) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 1135009369001230394) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 990900778800218182) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506840682637) (lf 1080971124496269356) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 1135024762163740696) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 9127583804) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 81367887282196) (lf 3391773) (lf 3391773))) (node (node (lf 1035923583015338118) (lf 1080971125435793466) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714383) (lf 9298239962830412316700) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 111057050353724) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 115454224334884) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1062977062656868388) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1080977173353726030) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605092909203) (lf 8264961094718503436332) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657386792662171752) (lf 1044946171204460618) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 6346382602072256233604) (lf 89619861536784) (lf 8560181070686570725444) (lf 6346382602072256233604)) (node (lf 8929061901273753084066) (lf 8264916043329066860560) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287234073) (lf 9297996781644673400884) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577650871) (lf 828755799051796522) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 819744752848519196) (lf 14429642887) (lf 14429642887)) (node (lf 12416639157) (lf 927837185984806936) (lf 12416639157) (lf 12416639157)) (node (lf 12986944728738600517664) (lf 123153356161096) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023663) (lf 7231790286609372577804) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 1135002774548742190) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 774704905868115996) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032807) (lf 972854491702034444) (lf 8121032807) (lf 8121032807)) (node (lf 3326251) (lf 972858889278554132) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 9003001991155533185062) (lf 10000375941)) (node (lf 59927477723173) (lf 1008923977362178134) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133264076869) (lf 1008900880974118956) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679251) (lf 747674513084563468) (lf 7852679251) (lf 7852679251))) (node (node (lf 149534722342924) (lf 107212048072720) (lf 8560235114981610897478) (lf 149534722342924)) (node (lf 33538930286613) (lf 9297969740255699828752) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 8265123228703135580212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 882806691161735224) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 1080953531236483100) (lf 6107389979) (lf 6107389979)) (node (lf 137451504287914) (lf 1008906378532012056) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990885) (lf 1008926169741606996) (lf 1990885) (lf 1990885)) (node (lf 2105569) (lf 7231871351402665394188) (lf 2105569) (lf 2105569))) (node (node (lf 6509830161) (lf 878304194132918326) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 9297978754052024352796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 91265840758820) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 8560280123490093989908) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 828760191998033970) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 1135030264486920288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 8264952088618760306734) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867123) (lf 882786899952435220) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 98959536447512) (lf 9003056058540317540434) (lf 10134659219)) (node (lf 134152768102578) (lf 8265123208911926280208) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398294557) (lf 1080963974181027894) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 129751499767868) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 107213927022636) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900734477227884572) (lf 1008919572671741976) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047258181) (lf 1135026961187274842) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 1062926485121630220) (lf 3490065) (lf 3490065))) (node (node (lf 3557072901) (lf 102265520717882) (lf 3557072901) (lf 3557072901)) (node (lf 1613965) (lf 1080949679992766492) (lf 1613965) (lf 1613965)) (node (lf 13429788191944845590572) (lf 1044926379995160614) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342661) (lf 1098971775351734308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11476885643) (lf 3219847) (lf 9003002001051137835064) (lf 11476885643)) (node (lf 16174653585) (lf 981863889643962384) (lf 16174653585) (lf 16174653585)) (node (lf 48934106603593) (lf 927837188803641390) (lf 48934106603593) (lf 48934106603593)) (node (lf 138554908754100) (lf 118756383326244) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 83418980840614172431630340) (lf 119857706909720) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 828762948696850582) (lf 1080949679992307736) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103053766813) (lf 1080977167783411784) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 972888579313958986) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489084564) (lf 1135001675037114412) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663171) (lf 1080987063388209176) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 115457848500306) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 990873288056274964) (lf 3359007) (lf 3359007))) (node (node (lf 7046750245) (lf 1135014320964337722) (lf 7046750245) (lf 7046750245)) (node (lf 1695889) (lf 783720897994670124) (lf 1695889) (lf 1695889)) (node (lf 7584210991) (lf 891820484734795844) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 129749620326436) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155655) (lf 3162451) (lf 1062957271447273508) (lf 155655)) (node (lf 162734700691494) (lf 119859854393416) (lf 162734700691494) (lf 162734700691494)) (node (lf 1974417) (lf 9297942734051098345516) (lf 1974417) (lf 1974417)) (node (lf 16040943823) (lf 1044942872669577284) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 3473789) (lf 990910671452045372) (lf 9887580933094851559428)) (node (lf 32439150206995) (lf 6346382602065745772560) (lf 32439150206995) (lf 32439150206995)) (node (lf 53332287348761) (lf 1135002771931168814) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147507) (lf 765703205245239334) (lf 8121147507) (lf 8121147507))) (node (node (lf 85771907383428) (lf 131954482479128) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 94562832187416) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 123151745450056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 1098993766927073362) (lf 974959) (lf 974959))) (node (node (lf 270359) (lf 837765199141748782) (lf 270359) (lf 270359)) (node (lf 11953940559313576148996) (lf 138546787581976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 129751499767903) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 7231871355800711905300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3244381) (lf 801731997163995174) (lf 1597587)) (node (lf 8633859947400709554314) (lf 119857706909780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056095482002) (lf 94563637723180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194349) (lf 1099000918718709842) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301739535) (lf 878296495001272336) (lf 9002956971651933814852) (lf 5301739535)) (node (lf 33538930286643) (lf 783705504831881232) (lf 33538930286643) (lf 33538930286643)) (node (lf 15034163414) (lf 98964100153396) (lf 15034163414) (lf 15034163414)) (node (lf 113643749955258445950812216) (lf 972870987127914538) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573015638421454868) (lf 927848736091652124) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 33539064422427) (lf 1135002771930857496) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248821465) (lf 981897974504915022) (lf 17248821465) (lf 17248821465)) (node (lf 8658067577) (lf 828739301008506892) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 107214463893556) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 783712102706954268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161865) (lf 747678908379611156) (lf 7584161865) (lf 7584161865)) (node (lf 3440943) (lf 7969876226739257507860) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 882798990016872490) (lf 4765048839)) (node (lf 11611234445) (lf 1008926174237950042) (lf 11611234445) (lf 11611234445)) (node (lf 64327403610133) (lf 963864886311043116) (lf 64327403610133) (lf 64327403610133)) (node (lf 111830139851395719213236274) (lf 891789701160681484) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187983) (lf 1080953530431176720) (lf 8117513259410799607882) (lf 1187983)) (node (lf 33538661720085) (lf 79170474934288) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407790235) (lf 9298167918430513791028) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 990893082218823736) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 1135014318951071772) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 102260219002904) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 1135030259721961556) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 7969759128750899150860) (lf 3293443) (lf 3293443))) (node (node (lf 1843361) (lf 963877534855512118) (lf 1843361) (lf 1843361)) (node (lf 14698504331) (lf 927827290380369948) (lf 14698504331) (lf 14698504331)) (node (lf 16040943819) (lf 111057050353700) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 972868784883023908) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9664798854) (lf 3309941) (lf 1062947375842558002) (lf 9664798854)) (node (lf 16040452263) (lf 138551552344184) (lf 16040452263) (lf 16040452263)) (node (lf 119311441649815) (lf 819750797746552878) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305913909) (lf 1044916486538067988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 107214597963800) (lf 8707908158857985982556) (lf 14161207443)) (node (lf 65424633258023) (lf 1134986279257047056) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556701) (lf 1080966172667084858) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 990899679288590404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663780156267462668) (lf 963864889196724268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 123151745450008) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 76974941528076) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 8707836057283482812428) (lf 3326229) (lf 3326229))) (node (node (lf 6912598055) (lf 107214866645050) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 8855419025868775440412) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 882803389875388466) (lf 16980517101) (lf 16980517101)) (node (lf 3293511) (lf 1098976173398310948) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 990910671452045348) (lf 1138821)) (node (lf 32438613270539) (lf 138549404860488) (lf 32438613270539) (lf 32438613270539)) (node (lf 50033618214931) (lf 8043591158634331406380) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 945864779774967878) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997286160605188) (lf 3383707) (lf 1044956066809086012) (lf 9887652997286160605188)) (node (lf 92487031301390908245950482) (lf 702640712344371216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287332425) (lf 1008901982096457774) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986896951) (lf 882796795557085222) (lf 7986896951) (lf 7986896951))) (node (node (lf 98966516703364) (lf 138551552344088) (lf 98966516703364) (lf 98966516703364)) (node (lf 3825655833) (lf 1008900880973791256) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 1008923970718318664) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 1098997065461956696) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 963865988708352046) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 774704902646890524) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 765688908842614796) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 7969795161945964691476) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 1044926379994873894) (lf 4630618117)) (node (lf 33538124898341) (lf 131948912214051) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972369429) (lf 94566053642284) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175177961) (lf 1044956066809110620) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706443) (lf 878300893047848976) (lf 8560280149878373056580) (lf 13892706443)) (node (lf 33538661834789) (lf 6715425569931664982032) (lf 33538661834789) (lf 33538661834789)) (node (lf 1835225) (lf 927840487338524724) (lf 1835225) (lf 1835225)) (node (lf 2056315) (lf 828760197098307634) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774804) (lf 963877533110681628) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 94905178124558541550665754) (lf 981883680853491736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 8265105228598277226574) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 972854491231846412) (lf 8658034785) (lf 8658034785))) (node (node (lf 999887088542466190) (lf 963877534721294388) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 57730333745221) (lf 810733700471226396) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582820) (lf 909808494965243924) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162419) (lf 8117459186528457113620) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 1044928579018129450) (lf 11208302727)) (node (lf 129753983303820) (lf 119859854639194) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135043605) (lf 8855446056262632734764) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 1062926487001071628) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187981) (lf 1134996725959720976) (lf 9003056054142271029322) (lf 1187981)) (node (lf 93091568025198314593337380) (lf 79172890853392) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029609626) (lf 1008906378532159542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019261) (lf 107761266884668) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618171440365453450) (lf 810742495423397932) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 117653516124184) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 1008923972329013334) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 9002776796880513089548) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 1008913531129298998) (lf 417827) (lf 417827)) (node (lf 1810635) (lf 1080949679992668188) (lf 1810635) (lf 1810635)) (node (lf 15772246187) (lf 127550328922148) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 882798990016725028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033271307) (lf 3408249) (lf 9003001997752602951730) (lf 5033271307)) (node (lf 131403384938639) (lf 810727101253746704) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 1008901980485648430) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434676557187077582258228) (lf 97865662087204) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1220629) (lf 10939334680) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 819740897712504856) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492372788973043740) (lf 1080966172667183162) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606975724) (lf 909835985507401798) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506572230797) (lf 1008900885470511148) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 1008923970718318616) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 97865662455858) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 747678904554389524) (lf 3473689) (lf 3473689))) (node (node (lf 127005338427527) (lf 1008908582051905594) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893198023) (lf 1008892086491807772) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 891813887665029176) (lf 15906676909) (lf 15906676909)) (node (lf 3457353) (lf 1098979471933243428) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1044956066809085988) (lf 1138823)) (node (lf 90068884532267570048622626) (lf 981897981551394894) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102158438020455122562727954) (lf 9297969755648862617644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084186217) (lf 945866978798223434) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537279629) (lf 94568939282476) (lf 1099005860212703292) (lf 10537279629)) (node (lf 133603213615283) (lf 6715389541134645952528) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972287513) (lf 837768491569725492) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577880247) (lf 1062940780652232742) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 878297595318222876) (lf 5838921751) (lf 5838921751)) (node (lf 8120639541) (lf 810743593928343576) (lf 8120639541) (lf 8120639541)) (node (lf 1827023) (lf 1080983764853276744) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 1062977064535949416) (lf 2056439) (lf 2056439))) (node (node (lf 778263) (lf 1080971124630487086) (lf 778263) (lf 778263)) (node (lf 98531217785703672605851654) (lf 8043555121041219354652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 891789698409218060) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522857) (lf 7231952420594004721684) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9002893904764476096550) (lf 9463472261)) (node (lf 59927477723179) (lf 138551552344148) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 927836089292013612) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974505) (lf 1099005860212703295) (lf 1974505) (lf 1974505))) (node (node (lf 7600842263877932630150) (lf 89619861930000) (lf 9003074065242245660740) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 8264952072126085890064) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398212635) (lf 1080962874132299828) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 1044932979212484658) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 1008895937198424092) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 1135006070465789976) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1080977168320561230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105597) (lf 1098955282677268492) (lf 2105597) (lf 2105597))) (node (node (lf 6509830173) (lf 1135006073083625524) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 810733702887145500) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 1044916484390510612) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 8117540251321749930004) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 8707836073776157229098) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 123156242038880) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106587207) (lf 9298239971626505338924) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315699) (lf 801722106659618836) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 94568939094040) (lf 9002984000946279481426) (lf 3422724115)) (node (lf 134702322573461) (lf 1008885487811330064) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 8265069186607118663734) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 118756383326268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 837764099630121004) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 138546787188760) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 9298167939321234718810) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 972854491232043020) (lf 3408145) (lf 3408145))) (node (node (lf 3557138469) (lf 107214598504502) (lf 3557138469) (lf 3557138469)) (node (lf 15906463885) (lf 8265069172313467502620) (lf 15906463885) (lf 15906463885)) (node (lf 110016824881924623630630956) (lf 909818390569893926) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227973) (lf 990885382684229668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476770955) (lf 3506553) (lf 7748515317645549535288) (lf 11476770955)) (node (lf 1974447) (lf 927820693310210064) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 927837186387722286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 108860778528804) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801187861) (lf 13086916632) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 963856087935844376) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 113255335444552) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204256988) (lf 1044943974328762438) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506572181645) (lf 94568939716652) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 1008926169741606936) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 107761267105860) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 882786895388770324) (lf 3473693) (lf 3473693))) (node (node (lf 1035927981061849222) (lf 102265521111098) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 1134992876326813724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 115455096930364) (lf 7584211051) (lf 7584211051)) (node (lf 3260747) (lf 118753161871396) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1099008059235991588) (lf 1204363)) (node (lf 102816082665643) (lf 113262784872526) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970954113218) (lf 8855256905078282829868) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657395039200723052) (lf 1062960569982378058) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1171471) (lf 107212047581200) (lf 8117477227315245695044) (lf 1171471)) (node (lf 8929043885775664726162) (lf 8855211853688846254096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769369) (lf 98961684234292) (lf 66526963769369) (lf 66526963769369)) (node (lf 1112522164304265398) (lf 93467615658026) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 14429905047) (lf 14429905047)) (node (lf 12416630964) (lf 95663149137944) (lf 12416630964) (lf 12416630964)) (node (lf 106390194929471084095537184) (lf 1135030259721961544) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 7969660049559096819724) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 1135014320159031342) (lf 1319067) (lf 1319067)) (node (lf 127008023044231) (lf 9297933718055750565916) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642341) (lf 990868890211549196) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391789) (lf 990873288056471572) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 7231925411090868355114) (lf 13221601413)) (node (lf 59926403915789) (lf 1080981571400237142) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672078421) (lf 1080958476085788716) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679219) (lf 765688911594078220) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784716) (lf 963877532305375248) (lf 9002983994349209714758) (lf 1224996691971784716)) (node (lf 64325524332597) (lf 819734305072136208) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 981883682867068980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 891813890416492600) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 1080971123422527516) (lf 10537361555) (lf 10537361555)) (node (lf 137451504287898) (lf 1080963973643681816) (lf 137451504287898) (lf 137451504287898)) (node (lf 1876163) (lf 1080983764853276756) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 6789167508031340363788) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 100066497462326) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 837755297430192156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 93464864047140) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 9003001981259928535060) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79174032212100) (lf 3539313) (lf 9002839868166017318962) (lf 79174032212100)) (node (lf 11745452199) (lf 131952335061104) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 810743598491795502) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306159701) (lf 891794099207192596) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403094675) (lf 98966985670680) (lf 8560280160873489334360) (lf 10403094675)) (node (lf 134152566751380) (lf 8855446040869469945872) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718605853) (lf 9298239977124063477814) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 134149546344508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 927836092177694764) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 95509714816837451367415836) (lf 1080977167783411736) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047258149) (lf 1080987063925211232) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 1098955282677465100) (lf 3522833) (lf 3522833))) (node (node (lf 6778429477) (lf 107214866546746) (lf 6778429477) (lf 6778429477)) (node (lf 1941725) (lf 85769960718364) (lf 1941725) (lf 1941725)) (node (lf 13429788193594314358828) (lf 1062940778773078054) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162439) (lf 828760191729549348) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624369291) (lf 3375485) (lf 990899676335603772) (lf 13624369291)) (node (lf 1974417) (lf 1008885487810838544) (lf 1974417) (lf 1974417)) (node (lf 66526426882133) (lf 963865983540953134) (lf 66526426882133) (lf 66526426882133)) (node (lf 134706416615604) (lf 120955406614564) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83418980840616371454885892) (lf 119859854393368) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107986675685277862) (lf 1134992876326060056) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16980386013) (lf 113257751363656) (lf 16980386013) (lf 16980386013)) (node (lf 1056863) (lf 1044946173352017994) (lf 1056863) (lf 1056863))) (node (node (lf 990879889489084556) (lf 1135014320024813612) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728707) (lf 123153356161048) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 118756383383640) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 1044916484390027284) (lf 3440927) (lf 3440927))) (node (node (lf 7046897703) (lf 113260637044808) (lf 7046897703) (lf 7046897703)) (node (lf 16175079631) (lf 7600842279266732589100) (lf 16175079631) (lf 16175079631)) (node (lf 7449927727) (lf 909834883244310596) (lf 7449927727) (lf 7449927727)) (node (lf 3440975) (lf 134148203708452) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p29993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x754150422b83a608aa1d2c37b07490e861bd83a087470dec1d1442586fe1092237c51508dd11c628a84708a57144429544d18a261342266c5130999132e28984ca899f144c26751df86fe477a8e4c1d3239115562aa91eea28f14548a3521781e632e290ac129242720d43b6c8730ed91a0e0da80850d06063c0af41f58b2207d2908c0330711483e2a2867a8f2721cc3c9481b9076206a3dbc8730f6d48360a181789f0f1f6c4334e0b9f0e382a905c26100f6089a904d19d0f2109be391826f035d481e0ea86bd0d6e0a8a902c0b1015a00a21c4c371071140ce819842d088e110c7d25033a06610ec21b8fa6a0673ec422790a09f131aec27e86f088470dfc2114f879f0e3e2422790329f0f10ec21b8f86a3ff10ec85148158e5e14348ff840d103e20844478883106220548d8818708b5480e2b685b0a4031cbc24884e323ee06dc41e81630ef71f443bd51ff827a1ad420684bca3fb1af419e4f799ef240047bb84352005148e2848522871b00ec1c645878b0e16c27dcc499092211fc5b74605a1563ee422590de8c0718143018556a3f720d4438c87310e147de28481b709c6147a725cedb1c9a055c7334e39a3ee392c0ad815d1c71392e73281571c9547e62c385aca3ef396c72181591db147d602791f38072017a842c25f04493e2e7d690ad085e429a713cfbf216210e486d44238cb2108a705cf8b207210e481b4dbb9b76389c21c8e0aa1073e8c84284392105108e0768422a3e300f41238068a3df151c00e81f6a3db16e40368537043221143cec7cf0f3947ae0718424a3d3005400e805ea3cf00e408391e58032017a8f1c5150a2212a28f0c7130b7e1bca8efc5130a2a107a8eec58f0b161c8a147c1cf051d476e21784391dc947661bf80e30845475e35e833e9ef3475c7bc84311ef9475e2258439201545fe399917ea3ab1cdc1b650f586fe108a38fc71f21e9474e01c8064a2570dec2c283a48f4744ac3d151d1814a09728e7c1bf0a0a472a8e6c6bd0681472e0a1817ea393173c0408228a38f1c9c33186dc8c1318343048556a38b128468751bf891a121c2458d1ca2370dd42de911b237d470e01791bca383192c327833ca37f0734038821aa37b158c1c547db905e1f6a3b2c82f0ec946ee31a86290e451d9e3e78766a3733c0c78a84371dcd46de2a185450d9144162c89104a36b03dc0b151b38ada161c8c941ef8e3207bc13851b18922147a8d7c73d038e0db28d6c7370de546ae2fe8367014a096a8d4c881110621528d3c5fd0baa187a8d2c5090e62148288fc561223d468e2b285b9039a01b48b682192343449c3c3519f80e208623d7c87b0f5d42de8cf85690aca42da8cfd0070ac24022175c36505d507d60e8805b04ce07d28cec88f0f45466e284852102c24666419877591061dd28c2c68d2309465e39885090bf60fb48cac62122561ff28c9c6b90d6e155a8c8c1d103e944160e89104a31f15bc2d6518d8d7613f4379518b826a12fa8c4c5fd0c41461e2fe81e504b920e641d8838a30b0d940f285fd04ba064c1765183807a44c401451818d6a04f419746c58d8a45fe3018722a2fb144c36387228307192433f41818302067c0c1516f8a6e45bc2ee517b859208f40f0517990921e228bbc813111e1da28bac6d10bb945ce3a087d2a2e314fc29c83a4a2df211c43d883ea2db0724016823f03c145ae2db85d8a2d30724164822f03c1459e36985daa2cb02740b58171035d458e1c385dd22c31f5c424c86b1091457e3098280a2af0b2436986708f33455c3cc515d806e453a8adc69d023e0c028acc0d100c51fc63f8915790f61f4a8aac017001e018a8a9c7f110f61e1a8a8c017001e453e0658060a29b159c019844f0715452e32b86c7054145262b482cd03c1451e34e811f08e545160db819d0a3e1df44478830a287030444088830ead1d8e3c588510ec51d3e3f8887b0e9d450608a868b227f04b489ec6ab22771dc441d88768bbf0d94089868d05da043e35587b5111e21b2084c10f00220422034c0770139019e034800d00cd176e2ef852f0bb544e68988104a26f16dc2ee513580ee097c1135133820a007c89880cd013944c606f80dd035d44be28b860f07ed1bde11b8fd68deb1bd438786f6a1ff075416b90fe8fcf20bc3f3512d8e1a1884446912b911e214a3efc87b0fe11d063a087dea2530384085512790f61e62892c2a50219202e00f810c8e8b1d1440551238afa0e5a890c0e3020d447e36985dc8fc3007c08347438e861f8288ec7f510d6202288dc3bf0e931d243cd511986f20e3288bc5dd0fe221ec42351158e521882889c6370b5d1fe6070810c8e931d243fc511181c60432887c0c3221b20dc3adc85b0eb5442e08c811d0051442635d81450999441e05280c0a20b016c0fb41998332063c35983310dbe440e3df888f10fd440616980e1053d1a0e04280ba8cfb1a0c29e867c88f7124c248847b16e543fe070864f053d43f60d081a702fd43ee38a871306f60df41fb50f582da05cc0d7507d834606a40bf4feda0fa0b247f650f387560ebc779505fa0be43cc87a8fff055241a282fd05f057e0a9c15d8fe6a1f31c3c87bc143067d43d615682c31fc143ce879905fa0be0acc1648fdea0bf3fbc157905ea1e73fa482e82b720e943c601e810ca1df43bc729802d1c7143be01580311c75) (ReplayFast.packedGroup 6 0x1fb41d8428f869e0a3a90bc0a5017d2ede55d8bb7036a48f42018cc9194e169c8d7873d038e48dc92a83070eb21ca43b68ccd09fe14ac23c9217166948f65db8abb036a33149498ccd248618e4319924f194e4a2c3ad8837247a1472921d24319894a5638e8270a487332455d92430e6206d41df928f18be09cc60a8085221d4a4e0da84e5252220dc3ad924f19924a3c62f8273182a0d5c348529189ca1cac1df528f906e1d6c883528d8be21af439a84ff0de54a2e26984d90de61aec65f528989a646b2943c6b306614a162e28224a5071fbc41b5281902e1172939d273018549fe65f84d5197149f60a29256a4f703bc0935279a47e187a93bc1bd093a49d62919213025949ce09692718eda1d62937c78f0fb949b624e80c324d744342915269a33a1d52933c0ab07d949262728690a2831b1c2684691836e02148c09249106e063c3ad80be8bff120c1c88693022e1172147c6b302660d8c272872b036e142441888330f7e1dd44288331065e058c0b286df0dba450403685b90c7e035c2ec8847224e1ebc3c28219051e1a442ff883e91171b7c3bdc77b111549960b287778eee02fa931c3c50995486e90d83bea4c304540965217a42e04ba92fc145099d49762fd83eaa4b716441d352598d6212fa92bc3c5099d494611f916d22f21772924c1b7249148e6394925123012236359888d0bfa0834429919d0f7e48e412d41998d661b7c0cc887f233a096a91bc405157606d491b5255836a0fe491b8caf0eba17ec42e8620a4a7053436384ce8c4703cc0b1461d8c461bf430e5251906620dc42888590dbe1c0c30f524f8182029c1fd8caea46b0ff491a8ca6a49b20e4925d23d0a4549268c09247a3320592922c75b018116c62b785b0a487138c65c52418bf60e441f6523fa45e148a91ec48f197148ee1c883b0a473063c19852378182029c1fc8caea46b32bc2d392338bf61882918c3bf245f20e442e522da2fe0302915c0d100cd48a62d39188a44f180412e52258f2e217a911c0c122fe1882910c0c30eef1d6c3bb521f8e8a1f6290ed1a90dbd486e36f921990a220ca905d18123db443406051d18fb61e028dec83f106146ce0a28cbea3631d2c41851a7810a030a8d1c04b009a06ba3a3c7470f01467e2b685aca337064c060510fa21e46028c5c19d1085461605f861f22ff1d7c42f5175806e027400b805ea2d3138465c5165814e03028b1c72b22af139428f514981da19641505145801a006408651418dba158436f5133807a44ca89ac03d22c9448e0e691eca23714248a2508586e2458a40ac68b10293e2e0db919a912b0c448c24893891a4502448d0331f15223e39791b0911b1ca48d345df8626177a441c56922ad22062b0917490fb1ae48bf487b80e2446a439c1d1210921ae1b391d090cb07448d9486186e246f242dc23f234520ee2de919e905f142c8c5482386e6448a3e8c031229114862b491688787074c89a425b86ce096a10bc1cd042d086e0e6821a843b073410e4219839a08621bac37507850efe284852087270dcc1c9439986e60e62176c36505d909761b3825c84af0d9c12b432d86ea0efa174c36505d10a461b1832c84b30d9c12c41e1839207820e7c1cf05210e1e1b88386870b0dc41c2438b86e20e2a20ac37708290e561b98394872f0dcc1cb439b86e60e6a208c377082110661bb841888270ddc20944bf8a1612fa1f5c50f07d512ee28584ba8efb1f443be47c78fa21f1a3dec7d10f791eb63e887ac8f431f443d047978fa21e5a3b9c7d10ee51d7e3e8875e833b20ec0ce477990761de2401c83b10051f3e41d88228ebb20ec3ae477190761dc2005c7cf00151f363e787cc8f1f1f3c3c747538f9e1d4a3d8c7cf0f611d1e4178746905720bc4154751905e1d42406c82f1019012642d804890b3216c42c480190b620023f7c85b0fdd1ea642d87a88f2b216c3ca481190e6204240bc873102d1fb643987ec90a3220c4404821910620823e0c8830f811e7e441879e907f223c41f474b911e1d2a40fc88f103d204e44788128ffb223c3fe47bf911e1efa3dac88f0f69211642888649053214441447cb90a21f2a413c86b104d1fd643587f4903b21f440e478590f61e1239fc87b0e7d201e43d88068e1b2254386484391261c32420c8910e1920fe446870c8c8f21843234537908214da3c2c83f0a6d1e0e42285368f03210c29b419d8f0606723bfc78103391df63c2819c8e9b1dfc0ce474b8efa0672024c74d0091002e3a5800a8e8f1d1c005473f8e7e002a8bdc1c90ac245ea197c363065d0cc61b18330897b142c25e445b8a1a116a22ec50d08b90fb628783ec877b0dd41de43c186ea0f021ddc3750775105e1bb84168a3f142428f451b8a12146a28ec5090a3947be0e9920a871b0de41c651e18e3247828e7c097239d47ae1bf91eaa30306f48d241ef816207ba8a6c371229945b62b2916ca2e301448b8514b83aa452a884c363230115c62b891188a2f13f488443f78a2e0fda111c1d30445089e0e98226844b074c11244c98a2613221e5c37d079544060ea9100883f0dfc20f41f783a207da0f9c1d103e507e60e881f88453074c114429b83aa0a6a14fc1d5053d109e1bf842688430dfc21041f183a207c21d3c37b074d11de28a847688eb145423a44738a2a11ca151c1d505450a760ea829c8543)) (q (ReplayFast.packedGroup 6 0x1bc2db832ca7170bbc0fb53898d7a1bba875c52521d54e1e1d48386a70b19dc37753078d3a4c1a9c1c03503c1445e03785b7222e0cb29c0c02d1c894b7e16b92de83d700d42b5838a83d3072c0f481eb0e8d105e06d8645082d4d369a68842839f00240e75371a6e207822eec5b90bb94dfe422884a8f63073c3d88782a6fb152c33c537b8b7217629bcc38b22c217629bbc62d0b65453e01b914ea6eb01440305373802200648ac53718f1a1f6c1c5536f8f6e1d629b6c5b911014dae25983c0a6d345e42ec53678c9a43d29b2c6d726954d8e3f38780a6c31edc3a6535f819647ca9aed13b02514d6e2a5867aa6b3003400c810aa6af01dc115535580da02229a9c5cf010208aa9a8c5b90f094d3e2de832ca5274a4c3dd534d8a1e02ac0ce534b8aca07848bc9136a69315f41c9534780de02328a7c051229d4d16007822aa6871eec3b881288cdb1e2c422866ca683193433c533f81da1964151533d8a4a12ba2b8c0410ae14cee42485d6a67317f412c93378f5a1c3299ac06d01194cce22f91d8a66316141d344158c8a036c20a4b2f965e135c59b438d8aee0e32997c5050de54cb632691eaa6570d8c359883e992f2eb4654834f192d10762a283a5083a11da329c6570ca54a76055929ca653025c0df817e9033029c40c8813100220c41f686fd26354c9e094876d106a148a992c14d0d8e1332965c72b25954aae0dd92aaa64704cc359832ea6431a6c182531f8e56135c1df531d838614aa926c1bd24994c6e0de8522a6331a4c08b82eca62f0a0c32d82dea62b15ac1c4488b869e222a989c835106e21c442c86ab0e0e1862988c7bd1079460e03b81d323054c3e34683130d494c3626f84dd1a8d491e0db813509b2491c28f4bb7836e2eda97cc31325f14c2e18981130d1a0bb28e2c48d23894bfe2d285dea37f46fc5bf8b5109122dba8dfd1bf238a353a247d2ef16d6123c5aa52fda5fa4bfa78fc15b02ba3c7a984c68b25f621dc41c881b0a46116e0c3845a989b4c2462684d9173d4c2626b84e5172d48ce2d29232a5fb127497e5307823e11da93ac1bb24e94c1626b8afea6071ac490d5301837604b297fd2ff1a26127c5a752ff890a121c5aa52fd8936120c5b952fb8d161a9a97cc11325d94bde07580e7035d4bd62d383b0a5e705fc8e5814104514bc624e84931a154bbe24d849116994bb639781bb093e49d2975c143035d4ba60a18340a5cf010408552e580ee4b8e2e28226a5c3050c8eb52df8c9e19fa95ec5030386472a5dbc1330d6a136419892bd02c916d641f8bb68b6716cc29c85b4a54706f427092a2a5bb443405f4b358e6206f459a4caf995e02fa091c1bd0a1203043aa875b0e9620dc0918522a5b700dc04e5221a442057a96cc5730cf549ce0dc9272a5af06341985291836e4a4296ac6b10dbd452e38b914b06014b4e04d91caa59b13840dd92cca5a3047c23a52cf89c248e2966c4932597147c90cd2190db94b263de870c833308340cc521b8e56486a963c37f06fa132a1e3c14302f9052e1e3814b099d4b1695d812ca5871ca40da85d5258302148c25281a5021ffa402c77d10094afe3bd8164a57b1de43e2488b82661acc4458164a5771db43a652398baa48e2034c03d00d14ae601e809ca56f1d4c3ee52b580724ace8d1805ea4af1aec92b52b1828a13dc0bf52af8a76152c33f52878ade19fa93fc8590c390586079816090432084419524f83720302926c0a7017d492e9378388966b17ec053918495772aec2038abb080a2cd2664c133199148d62fe9187198b1e8c30f4c5f827e05040144b35998a317c0dd8b3498bf317c6624cc9869e4a1a653c1130259317e6648abb194e1cc491a924d10b92aee62f8403157533360a2817e997f19348ec4cb98b4e18748bf80c2995f1d6c3bf4c1583c60c0a5dbc8530c3d2aee55d924f18be332492591af060e2edc1fc8729199a32fc60a850103861c942958479157632bc0538ca70b4e03043ac875d0eda1fb43c9885d0766082430e823d166a019c65c812f08963b62925cabb2496493e0dc8b34a4972aec62f83f9195e029c66485fb194e46ce2d39222a2d304b493880c0997f14040e1809b02fe05040a287350be21bd437986b70d720f2c9574c9b8286473262fccbf193609dc62f4c9b957632fc1fd8caf014e329c8b48c150c6618e466281bd176e46cc925872b199a141437986bd193649fc927524b837a492a93fc755041a467494d51b3814e47b28b4c27b197f46cc6628cbf22d233345db81c10e6e4ac41f1918d24fd4ac6269817f028a49fa955c523242604ba65fcc1519922aec8c0883710b220c440f81bd176e4aac2e885d5199a1cdc282918d0de61bd465f86af0d6e1af464d813d097e0ed49578083221d4abe1f292ad8aee19fa955c61d0b4e329a94bc5fd014a20c441b919d0eb621648d59297017d46ce13991b2a5531c4438b86f2a54f1d4c42751b398be46cc6668cc519922aec0de8bb703821cdc947918109a64a9604d85f1239605fc37981410d7208ac12751b3998a2edc04d827319922aec62f81bd038246cc951d28f23014a86071810aa53f1a54391529d8c020faa329c6530e454a6e300825aa53307048e552978472187a949c8390a454a2e017808ca367134c26b91b302fd495635d84f50de5490e2e886f2a47b02942fe9184a46f) (ReplayFast.packedGroup 6 0x5012a22c5a3288952e61b2869325924c62a5bce81056e3adaa5ac72b09c2147a940d28107d952cea598d21092e3522a59c4a109323422a32d4651a3612846af5177a2ee04b2a58c1130626519c04754af82321092a53c4a1022a529aa56c29323ad52ae0d38304a953044c86a54a787225296345845ca9472144437529383764a4aa50c7310a45527e0898128a93b1cc428d549ba9061da2a4cc7b705d9525e0c983eca5274c2c24f92928bbf168c25085dea92b1a3418986aaa927124c24f8c40a27f1a34089913ea9231cc4a2b548f8afe0e6a0a3c14d028e1092a46c49f0e5e51a2a45c11f0605177e39685dea913127498d5487806a3a8299dd33b0f11043e0879318a90b12842ef4c45988a5162a41c7b505d94afe09a92bf25a905a620690d682cf059c0c28168a70b1c643899384a9031ab4097c8770ee204ae0978187025551fe166844f26e10c2e185947f14de0c34538547f86260c64557430b957e2aec1858a82a8fb015c0fb547b891212545b15479a2920c12a3bc72f289d1e863d0885ea8eb51bc5c18d490926357aa39c05b2321498602b9260a27b1a3489e8ca6a8e3199c07a84991f7551bea378b7d09222da2a37c49f0932350a9f2c66327c9437e34690dea1e73c2c8798ee4a8db3bec78c83ab1dd951ae3318727037251a6353946790ee1dc40965465893a127c690448fa5e2123a923c49f248d3f067d5941b1f81518e2128476a8c31c9c33186a680cb003c00b8064a8bf1a34089918aa8bb1cbc0dd849f0a452bee0068afaa8b72c3c2428b0c988b127c2468c44a8b32c4c6288487188d515e24e9274a8ab4584430526185ea07da91dc48d24c148de91b87fe8fd70e4491d845d10261faa941d2830a4551163969444a8a70e4422e4c439816310c3318c40a8a3007c04e544f89364f04291544d81ea2e4a047c68d0d55022e04780030115512e1698178a89347ec2915447a78e1aaaa22c68d0c321aaca21c87110ad510642c8618a87f09ac308543d8cd2199c62c543b822a49d2a1cc017044d50de03e82268f630ddc3d851dfa3be4e92984c485261149b60dc926ca34f06d48d351238472448a842c563210950a624e942889df10c427753e980da4fa29eec02f27b94e1e0179386a1bf1c9c86f530389ae4c0aa11c49d25554b3639592cc994f06e4653488d869a223240ac48510293ee62c0942288f73ee423d5413837a504a9b8c56b26e1115e2ae8456a74707249d15433805e0e2a9f6c563226d4c3626c930ca5e3127c978524986ae4922447c509111d461e1b39186a70315ac9f65323847250ca972c03527014ac61a79322a4fb070c958525789f2495a8e1c4fb24f920ee1b891c2839b073441d43c3848e0f0a125c24b25c9145e2898516a86b15ac2259370a86701b4a18c5b9043150be01c810aa3a701448e952d18d3a4b42a16c56f0b0d160e2c085830e454c1632782d50cfd437e2489304a1ab1a3417550c9a192437c25990d4a8570b041628e84a8530c3c98054278a8e14fc2d5542580b20e8a20ec01902321072a11c5bf0ada155aa10c5890749507e02a81aea83b50747c782af1ef5507616382b11fc5506e224844f1f795066169817ca82f194c15048fb83a20dec2c8919291f323e447d8556a423121490844ef8966105c2779415904e20226a7ce7d1d6a0abc76b447b88f62dfc23d84811a9d0b4614282d08c0f181c2ab5413814a4b748c054118baa1ca430f540f814e17ec1f6540d838e1cf42955371806a4dc2a05c077045150260e0836ca80f17ec9da5405836e0592908c72f25f5115e1d59210882b115c20a471b8e3606ac19f540385aa0a7aa00c64f0cf52f665ec8bdaa7ff204c43652478e5e491a9fec07704be088a3e8c1c90fa2468441d53d78fce1e32027c04f22b94e2e177829f00324e2a01dc03b27ad03f601880fca7f70b4c89453f985a64fde07093f5807a042a9f9c63305014fc603b8226a7df0bbc14e53ed806a0e1a9f5c03f2231443e0de910ea6a307342ac93509ab7356c5fa47b181b619143d853e9846a057404653e789ca34f29f2c6671a954d563ee875326a9356e6ad84d91ac14f8e1c592b7a56e02329f0c03923ca042a9efc5c504514f761d78386900b1da409643eb900a0faa9edd2bb024d4f6605381bd24d749ac06053d7809e01929eac0e105414f4e2e285f2a7a348bc30f53cf8abe00b40f044178966105a9e6c64f01c20b5c15053cb85de43fa9c1c56b27054f2635193c790e221029e2c0470afe0e5a9e1c50502f94f068fd86aaa38b127c8e253bf82a204229dec5772777010488c536d84724db2213c54b084d2e0604085cf07952dee32782a095f7005c04e471595f61c545bb84e516f51c5626c84df1701069638a81a506d94a6e055929aa773179c20453b787c61bca40ec1b727660efa3eac81d0fa94ed63989181276748bc31053b1830e148a9d7c04f23a54eb60718426a3bf19348ef442181c610829d5c05107454ea639a850326392f665f084d717b14e9e363814d06814de62b19378a4b7016c92d53058a121384330888f23f61a9a57dcaf9260a2bea9d2d2f721e94dae037936aa74708fc3e853a184623aaa9cfc31b11254e76164823b03c14e6e35d84c8a733097c9715397844e4e562a19190a72708f47af539187ce0cb29c7c06f01114e360a284d0865b))) (q (q (ReplayFast.packedGroup 6 0x3f3232cc5c92a1e19640a4524b8086492c74b53a5aaa608e411f8e6c9d2f3c5c74181fd1d2d010e021955b19c7492cab54043880a033c02183df0e321c4caa04043aafe556c2df827507b6010c302848f21e518162c483f10c21010e24780cf04ea07149259581018e55fcaad83fd07b616fc38c87130c225404a9283df0b121bc416a82d90292010cac193a50c0a338c5e455838e321c74a6b814b295d338e671834b184d5606aad955e9a7734ec76b557f880a12ba723ce4707563932abec5a90b4e3522abdc78f03c155e62d485a717054d3e038934e885f10bc22090da9f67111c21f842d1f6555de2238e5c9f9f3f3c11a8f2a9e7308ec1178f38aab3004caac55759eae3fdc118904a9c7f08bc71f4fdd9fba3f3c21b8fd29e0f11242188f069d273a4c73f81fd1e214e9639093a4aae707148ea557188924dc2aaad5551c7655be11a8e6c8e8f011c3a355559c7a08c4ab14e3d9c7a07f4726524b8b160714aaa4f99a70615ac01a924a9f2f3e5c7cd84371f3149be9c1926f270155b62af90ecaad73a2c7408e6b03fe39c2745ce8b040207ec74a4e8b9d163b22a9fc5630aba4072859c55f0aca15ac859507b8b164642745c1fd1d1541e6390801900b254fa83bd077089e10e483d5077a0f210ec83b5569aad2397473084371cd155a6ab4844f08723c1aab4ceed08763b8aab3c03d224155963e987df0781558e75481fd1d0d558631e8670aabf3b6caaece7303fa3a32aadc581233d556601281d5270b041c16f46038e321c4c37793850cea180a97fc1e525fd555e5a88c6f199e347468d81e50e5a4bfa302c6051ef207f4748555584ce07cc18e91d4aaa738fc1198e3aa743393c9d08e82aaa308bc845465985aa1bba076c65901d9553e0188e5caa9b158c85b44819d3a08cc738447d88fa1202aa5c7190e261bca9d9c731276550160db9404a9c70c4ca7150518e6206ec93c4f5d9eb608fc7fd4d139eba41441188ffc9a0752842d193b2969f168c3104481969e340c68584811a2535167d984371f51123e2478d4516a22d9c24a8b7eaa935274917d22f0c39551e8ce825caa8b0bb43d48258aa871cc493c416183660582aa0c6f105b20602a89d51316cd54fe0a781ae829347f40a491d68ef72c1c0798c268dbf1acc099877b0dbd54f626991caa8931cbc242944924211f1e1b1868d061a0a1438687bd0f8e54ee86a818d065d4b2e330849109c24b2aa9cc47d21e554de2508ca6a8d70c64246868b022a51aaa33c11528ce4bea311c4e70c45455e393849f22ad1fae2d1868b022a1faa3d4c7a90f7143ae87590e4aa6b0f84a06505d9f2a417415a8fe8aa6717c48d6553190a21b62076c0ed08491bb627a86ecaa5f525c23b52f185264bc419f548f808e523aa96c03700c154ae0de94769a8b123c6a284a10932341a5dfc349177d54a60808178a80b04cca02544b8286512c19f5283a5060ec2a93c1bb291954962a4854f0c2151ee327829e90f70c8c43d4ca19952328c26b8ca09a773b6c1d78ece9a0712642468d02969f2d345a7847f16a911f623e848b0942125c69d447da8f62dac23e8b72aa471724115552189b2138c682551fa5a246faa8ec58907414bf633394cd16d946fe97e91bea9af539ca6b54ff8a8e53faa29d0b121d20eac86153b18b463c423ffc39107da1ffc3fe881710624ec4a29551b80ea01cc0d7403f807e0272a4bc055074911763458391292e1172a8cc5c9044d545e03e81aeaa2b48bca4e5513890a2d8a978c1a7060135169788d45092e3472a85c3132a154b36359834d2599530624984e329815446a2186a8aa1f172411254ed822a1a2c24c831929d9542e393950aaa1b1264a76550b83661264079866129c554262578474a40303cc900550792ba25642ab550580360e92a81c1e51d2954062a2854b0c21538e089868d26b925a61bf837b260e25a208dc30105fe046c8c85437867a50dc19f41498292089aa64c8350a3d524e27394c88d5b1ab4589949318a11ab635694e3187953fe2a68610a9fb04cc1a391b4a9f716fc2f954f982860a4c19f54f7a3f61aa2a7ac7190e261bbaa79c5810b55181e3058606852f0a5c19f54f18e4e19843535213a426049aa75c11f29d64c1aa77d4ef185e2c4c24b8c40a9df53bc2508499184d53be58384951615204e40994a6a9db03d4333935ca9d7196418254e9807a041aa73c37f06f611baa72c1d506fe19642ab54e38d5a524c58554e191ae23642ab497192de25c42ab4295852a0c02a6fc2cb2029537615c8fe2a42b124c0dd80f3242a47daa6dc6b5027a12f2623cc47091211f46204c479872125462348138d16204c43686aa8d27029c34954d981ea169439684990cce5202a26d44d16062c2c07b8ae8a9af442c23a46ad8932124458746a98d5a1bec35454d5828a1092a69c4f9099d382e0f28e0aa80b501428e54af88ea52bc23754d180f6089aa67cd251a1a199c6545429822650a2349c1170d25533633086631659532e358813529931b743bdc77b02c54a069408c85298f19a455d52818cc6198462d469387221a4c940416781e6059a92fc4fd24bd4d769ae86a6a98b1cbc29154c3803e006405b54c1a42a1472a5fc29322b552f608f8304a97752f4a5d8bb4a97b03c40798cb6a97703d45ee544da97651345c554bb81e203cc6055405a332) (ReplayFast.packedGroup 6 0x50fa390c7190e421c4c2c1918e901f127429144c18982107a3e3c7270f651f0e83b8f968f670794a42479d8b4a081a3b0cf35045e3d323a3c1d3049d191eaf982dc8093012484d457b8a9215042d645378a8614ec2d542d183a6563a046d2d127a250fa015c02b02ae0232167c49b0e5e16a418881e5011e513c436818729050a4695393348277072c3a341378ada18bc2f94049a17e10dc85c400b861a0a1434686b30e4e198ca9d87b310da21fc16882cf28c21a9436e86db01de00c40e484410ab2134cb0087c3256244241978291031e06340c88131026e04ec2dc823321aa1f1c3dc87bd0c2a15ec2d481fd001603ec3b088490bb1002e23c849f091a191c00587e50e861d1402485368c8f503449c8219838205f2005c00b101e1e0c024c4130c8d002e3ce800b043201243008392ac03198c3598727050a0c34a9d868d10da1a943d982cf0f6e07f4174553b8f6a1efca9d53f7a5c2050c8e593f702f9183630687229b5337ec6f8844b1b51170e35f85c3099d57fe5e68b5101e2328a1e4c6bf0aae0f2426755fd8b4a186aafdc307235d57e618e91aeabef0534363833eabeb389421c8e08abe715042a98678abe315bc33c55ef9c120e346c345c386fa15cc2e1513d862644f2af6c039224157ae0d68476a28305348a055e98a16142469e46bf8d7e1b0c2ab55e78a1e142c69355e58026009408347e1801e1f82af1c50f0a1234a2af0c25f27a1572e287850b2b95577e2248e28abbb05643fb95db905213aa2e1c5c30aad576601795c30fe20e1aaebc45f1c19189e313872286eb143c28580710b7a0dd2aded5c52b7a5722aeac019020d574e285850909f6140468a55d184a20a02ae7c23d223d459e1209166ab9b445c334916cab971f8c3a087f50fa60ef40018386ab87143c28595c2ab93142c28495c88823142c286863d08215056285850d0c7a10ccae594150821572e28585090da210cc27455c78a16143421b863d2b8e2182ae4c6d109d1571e90f8410ab8b143c28585b707754d26287850d2691570e03783bcab83056427540d98a16143406c8412ab7f0ef4adec7df104956ee2829556ab7310c49b843c18b6e0f023cbc6610cfa438a2ebc6d30ac2175a102c1e5011e08143cb8878a27b128489e539f83724e7aadbc4a12929016e02d8591074946867408eff1c9a3aa42b4802d039a46840f055b59d0239d41d58e76ab6730c46048663185d56c634c8474ab5f194c14e54cfa99e531c64f86631a1526ae4d58a3714ce199c4dc49aba98e28d433189aaa98f1984a6346518caa1944391500188664002805c43720153df6224844f1ef9440e8818330a947528c8e355ad8c96192439155ab836a0d5c04281648db31ac426d86d8a58306d496055a98202040c90255a78e56138433486b32433486428d52278156489aad2c8392635568e38386aaa887510c5a755a18d161234355559fa71e1d3c19654a5822a1234a52559da47e4622acdc1b902595666398931a8f47169439680a523121e8c8c346a38e5a4c6c41a883710e2216435187070c41022e2ed92a70115565e2358059074d56562fe80a52365564e0818099030116362c68722ab23160c2d5445d89121172ac7c1d104e156368e48270ab17168ca888b4eab131ae43795295a52a0c12ac3c5fd169d43762fe825d0f462d3a867d0cf21d212cc86e53378f4609725a7c72d169d1d8e28783670c024cdc12e445d8bf61cb42d1862110ae217440b845c81f31d8c07c558590361176401845ca6fb15cc9be85f2ab0715142d555818b461aaa278cf4509e154162a4950492b325644ae8028aacf14e42a185f28d2717ec349555b835205f2aabc5f10de952162d49484aa9b502caa68228aaa717042f94d038e5a340aa3cc11f25a2451c9e89478aa9b01f40bf553f8b0a16ba40ec73110394d561bd9354aa27354c6b084df17d953ae2d3861ca7bb15749ee53878ac64e1a40ac4d5102919662e48658a95315aca9f548b82ee559aa39c5d12a990a5634b8294a8b70c4ca5454598d3a53aa933c60124cd107634a841ca4bf1aec92f543f8d3a522a9e8c59128e50fae28783eaa6730d9c99c523586ce48d2952c50525494ece9d994a0a0770fc4a104fc7a07608040ff8fc6a07740440fd903a988b5164622945aa6ab16242ab52138e5e147a8e2d355070d42060dd9212a06f4714a894d139a2640b68168241046e08f4791502da05a3ca41198f40a05b08fca8745818b021842815c891206611142158fb49fe3422481681fd1fed3f762d48d488bbf07942ef4f4f871613a47a2c8270fad010e06880429e5b3d0c7a28fdd046a3cb421b8f369e8b08ec1178f45086e3d3a7e7cf21046a3f0a7a5c23b045e3ce40fe8f4a9e873f3c117823b1e853d868158ff103fa420279ed0b503fa40da795cf3d1e5607f47b05035a06a400c0fe90ae808718ac021524b8e624f44a4e404384f2010a918c58b03e541e639892310c3d338e14991fc8cb3162ca1f4043808616cc6714043880a010c067924b0b6609d432c954b038a0c7438c87130dde4e94a7782d523fa12bc063955307fa0f6428284f920f1554eaab8bfd160e30646178c2d25271cc40f29292a0f341e4879524b8b66492aaa0c23b1e9941e6a10801720f154967858e9103fa39f232cc7190e261962a60c1b701e65302a87c2390482)) (q (ReplayFast.packedGroup 6 0x56545a642e984f62da214bc6c1052d0a6635e91ac8333223413a8b6b0332082c08b8af5163e08345a3827f274e2da45b2872d0bfa0a641748b6d0f4a0d5c2ea92d5110e1694a2042e984fe2da42fe8b6b0e5a066410581c50e6e338c35e91fd23aa2cec14182d5060e079434686ef0b4a0ba42e894410f710a6613f8b6903322c7c1068b4716d6082c0e2811715ea23d447b8b2d06a21b148e691fd0356075c2d291d50d7a1cdc18f829905e61c8c3d087210ddd1e867dc8ffa8d8b045c57a8b2d06a209fc5b4822d16d62db433e92fd0baa4264ab3919f0d89144e0e2836c84b3221c42c94108333223413a8b1f04fe2da42fe851316da1ca43d28259022e2bd41ab85d503322d1c3de91af16ce2dac0db85a50c361e8442e81d710722cb490994bf206d1ef618e8b2d16d6075c2d287a08a2709d45b585130b4a1ef2289c7bd04f22c2c2898043165a075c5b5811715ea0d4438c85f50e5a1e842e88405166a2d9a390c7211ff52cd608b8af525122072289cb6b163e045c57a827f16d217f42d28b350a2614445b28b6709b2207259acb6b04b21cdc13f8b690b4a1cb458f85fd04f22c2c0e2811715ea475418e8b2d06a2075c3d085d1166a1af439186ef0d2e0bcc33f853b02912cd613c8b0b04b22c7c2fe872d0b4a045c57a81c523aa0c74596835103ae1e842028b670ba22d1c0998621103a214c26987bf235a1abc19847a184861e8430d425984b21ef613f8b6884b32dac3de8b6d0e5a2cec346873704ea2c7c2fe81e50b4a0c44aa28259032e1e9c8ce933910e2214c35786a50c36196c2e886ee8f7b1ef4446c27916151e9608b87a515e91ef613f8b690baa1ca459d8275163e07942fe8259233a214c958861a8f4b13942028b6684af07cc0f885432871045e08b8b6a848b0d4c91c41a5837a32e45a64117822e2db40e08257161606945a3834d048a09d453c827716d2175484b9409235e1c3c5b3923909ae134c5b28145238605fc5ac8083166909160d28b4704ae2c2c58f811716da3fcc1228b3b063a502439d888d16d109160d28b4704ae2c2c58f820d022e2db435987270d1a0914a0491af0e762d9c5b4850903ca4ce20d2cff304ae2c2c08b8b6d0e4e07040a19097281246bc387873b16ce4ba4a7c8b690a12082c59d868d034a2c7c3d28a79265213ec0f28b650d624ce20d2c2571616045c5b68ff3212e502439d8b690baa1c3ca7c8b3b21f20a0c97481c1034a098497583110b4a044430e90d50f7a217a84bcff3063a2cec84b82770489426e9179180a12f3fcc12b8b0b16d2169408b8b6d0baa0c7459d83070e4e187442b8871011e11e42478ff58a0250327f9c2571616045c84d4b6383ae3ffa12bc11716da09ec5b48257235e09e413982451676169418e867d299a1ea62d980671e31095e12b827914f11b162d2909684af095c5b3400b8692002a12bc1bd038209ec5b4811716da09cc58f85a50bfa4a3c9da931f0136134c6668b64848b2c7c12b8307022e2db43938b1f048a2da413f86c5080629e45b1903716ce079498c95a50f7509165858307022e2db43938b1f0baa17f40f285a5048a4cdc30d47a58bfa175405281bd111a461494b83bf168e020ca9e42458d1a07940c980a505da29e43dc827f10b22da42fe95fc822f070408b8b2d048a29e413c82751616075c58f8505012e4ca48e790fd03561f043d24245822e2cb40e08737048a09ec13b8b0b163e075c2f3850527ee1bcc35c82250f4909160e0873701722da43d481c10e6e0f5c5b28117165a09cc58581d70a0a4fdc5a38345048a174437a86f30d721adcaa6950f1e523fe41e98ff309663fd4996842501d605f2122c2731616045c59681c10a0a4fdc5a3834503ae02e4122808303024f84739424583ae0d14122879f10aa1874958c5a516d50f5e0a2925f09fa46341eb817ea17f1cdc3d4d2a50501045e0e091d5060e0c7459d8b6b0d1a045c13a827714f22da439685a50f522d9c9d484790d5621d442c86210bf60fe45ac47a9aa562d3208bcb6b0382475418e8b3b163e045c12bc27904f629e43d18b68822f4ac458f8737038247543d48b471616083418e8b3b03ca2dac346830704ae29e413f8b690e5a16942fe954504b2044408b919d16c6214c28a861b0f8240b212bcb1f0f522d1c585820d03ca1a3418380b9014a0a0412b87a70f561edc41c875d26320ba41768b63050604440c390bf09a6140c5b3872f077d42fe83e90bea5632c7c39b81c123aa1ea45a38b0b041a0c7459d81e516d61a341838083019e4ac453c52d78a0a1bd2958c0a504ae1e9c3d587b70eba0bb40c380bea17f29e428a81af217e020c05f50bfa17e0b7c0b692a78bce1bd285fc2d9217314140c047c1844601eca8b47a98d7a326c970944b05aa092c37747a599362d1c1a2820d1f991b1639d9409060e2db43938277163e09fc53c80a504f62c2c0e0909b063a2cec34681e50d8a2d1c1a6820d0d66095c3d387a50f6e1f0496b82ec8d8b02940a186c50e2e4ba419f820b0506095c3d482e88d8b050c05285150d8a42e410591ef04ae06bc3d38111293142e60a180a525d20cec35782830ec60ba45ac87bb07fe20e45b3848f2635426e5b6867d165a53340eb83531ffd41de24f84d30e764a4426c8b6d16ca179c35d86f29f2f079405285fd10d649a40604939863a) (ReplayFast.packedGroup 6 0xde41bd91e9095211eca9c8fbd1422136c503492f82a208642a8853f0cf2509c3a691e9125d26ae0a182a292db07048ea471b84e60dac38d8551004e007429f8547002a25b40fb831d021619fc95e818092db0704011854d12da06040be81a9028608a4138871907c61e924b6c0230a9a15446dd910125c208a4013801502160b6437a86f107c61c6483e82708e37054410c827704e61d340e085ff0aa214fc2a685f3135636ec98c814302fa440438d92b5284e4cdc4b6932f2636293299bca6514ce243c4ed933594224c9e39685a5227924be29f854d0be64c9c4978a5109aa2972993c96d264e4cbe2ea8e96a64f293452a84d71d254c660a88219284e14fc2a685f30e9a47a498c896d1d2e17544fa834d2abd25b64b6931b89b63a4a98cca6513fa288c5288a67121e276c2fd872d06c604f428780a70d6a4bd60dc945e9b7707042a880270046153400a831d021641640be81a9028608a415092949357054410c836b0e9a07042a88027003a14fc2a683790a8e00541bf826703ee0bdc18e810b0cf226ac0be8dbb02861b2439144b78046005425b8273013924be1bc837f23d246e225bc277096e4bd429f854d04e617ca25bc92f096d4c4691694eaa6071d74060529786a2075c7944e3f810a24ce7218e3f1c7524be8f48027002a4a5a25bc5ff25ea4b0c2f3837f124e24fc499850f014e24bc48f836523d223540dc811301821d543fe874b24ba12e425b8f02925f0dec1bf9307125e23544a193018e5a4ba62d2939ea5870df41bf939aa52f041c71c5289814e17ec9615279a4f2139c2728a2ca4f324ac270893a90032004495527381ee19a4a4951b189ee1d32681c49b1a0543662d29406a17712cc782509186fa0dfc35d84f90991206627d874c8bff183c8484483872217fc2418818a1230dec1be80b507ed41660d381a102f93ef61bc837f12c93ea61bc837f1f5e428c21d8fa89f5f0dec1bf8fbd075642ec21c8fae9f7b436421c8fbc92cb434c854843721c11bde37b9091209a08cc7fc46f792ca1bdc80c4965845e08f482c4801803a0de400a80610efe200477384391cc9200621a84311cb91dfe1bc837f1cc23c0c2258ee28e9b0514963445986f23b9a10cc92b252e4bd43198459145a086447b81b90e99086622c8a2d04321d3620288bc8433116451682190262050c4f38363028a28a42859297030203bc0d48a3325fa1dfc9d4924324e611e4077874d0eda46bc183812911ed1dfe51992f50ba228dc39483f911ee10145098a03256222f4053819d0efe1d3442e88010eda1864a0783ad024d116694b8219028a28a4285814313ce0d8c0d481a702624ba445e81bd2486116451b84d725120d344b2827b11ee28cc95891b12301116692181bd25ea174428586b506c60dec1bf85e714661cc497e861f24f221744298479033a20fc238845914494bf61bd837d0bea17ec1fb8a12a5eb0de41be83e4a5d34ba413c8964a5d308640a189e70a7e008c2a68547045a08a413f8a33140609d4068898d0b5e08342d38ea8a4d34934934929aa57f17448c25297819e22f410c81a92486020c0a28a290a16050c4f38363026249cc65781b9022d49ce9588116a4870dec1be80a5014e490a10cd297010623dc9588219145a46bca068307019e11e493988bca57b0f8c37a421991ee4af40dd92b1043228d4077831b0e5e4c9a95ec49f14694ac61bd837f02260454941512f816a44ba94fc34106761c3ca0c9408a52f07040bf528986f20df41f285d126054a0e4e293071449490e509912f13193f8e1648fe2a46f04fc080817ca43706ec8ab931128b53f9e7f382c915e93f9e7f38f8105663dc27f3c2b105963f9a598d21b0942126c598521b9946127c59551cf893632d28e6d23724cd0b3e34682cea33f1cc42d1849b250545fe24d85a9250545de27281b72435170603f83ca8b7f16fc2e08722a1ab127c089831326013e3e7dd8f7b056e3e3a859c5ef0bca155a84bd4bb15fa03dc59950078a764d6a802d0b32952401c2ac9004815b02b403f81ae82330464239507f8d3a0c7a83bc737271140de7d6843f1f513fce19190289fcb3dfc1588fe49f7300cc1c3409181221f823a4c25127a1073e19181cf043507369a7874903993e4e246811522ee52927c6c8210a35338e0db84d9077d2db6a5088350fda4bd25b5c5a70e621274ace4b67837a531230dd1a90c352d9634e94bc96b30fbc02d4b478ca2109259dc5450a7a16aa59ac6370b652cb61f783a496170adc16482cd1f192bd657a82b5058e41a257acfa3055e3e4a47ad093089e41fa244c68b09125602446c11326c2516a3dec313094251120b2c133069e05923dcc4df257d1e9639b932e8f431124a194721854a4dc2362c515253d0f0e32982a282bf1d5c3ba815e85d315a49ce40c384be4e541e140bd817a062406141a58d7a1cd49db92bc83330efc41084be822f2dac0cc8a79022e2bd41748b0b010a1b145b4872116ce443c3628b69033229e41748b0b022e2bd43908b6724922db439b808509a613645b281a50d76490a390c19914f20ba458586c516d2045c57a8085036a0fe45ac8b4d014e17ec05f917f169d1b160cc8a79022e2bd41748b0b010a06d42018b670d8a20dc3ad921704ee2c7a362c72f0a4641dc1df42e985d209cc0cc8a790e5a045c57a81b5163e)))) (q (q (q (ReplayFast.packedGroup 6 0xdec1bf868b0d1a229a50ac1e3244d1fae50a8a3f07221fac1bd837f1dea12cc77847eb9dfa293447f87eb149d28fe1bf8a41147e28e42d190bb276128561be8a150722290451f85a31dfd28561bd837d1ddd26c61be837f1361270e1bd837f13864c1c50a48b386f60dfc45949a186f60dfc08a8113134149d63978efd06f60dfc353921124971a344d052238c024d32905cefd0aa946d604d8180a1b328e498389caa18354c441950bd8d7a1bc284ec367132709644c9502b8722499a7ddca49228227c2796c5fb0bfa28642ff89929dfb3cb477e88f69e5b3bf450184a114693bf677e8499092e283277ec90b092a23c2779c1b91f2d2d8e2fe8a1c96170c1c1b641ab83561c8a57ac23f1fed28f606592da940b09644c649af82860cea20cc50d0a1610624d3c2c9058e3eea2aac5550e7f03442074555a3d2103e29f83790a8e0dec207911321e5103e20785550e7e5492207c40f0e7e226e78582011cf91cfe29f85472225103e207831d1d89103e1bc8ee5134e1544013840f053e353a207ce7d147a3b142b589af134e353c1bd837f260e28141be8efd1e023bcc44d8551004e0dbc17782a11d220c84023888b081e10341c487d30e821cfc1dc93c4947b0dfc78089a70aa2009c1bd82a91d6a0a7c150930706422814445840d140526be01a8e7c933717f42fd8a1f0bfe266a2dec0710b7a55924d5cfbb0872435a4d4c7170ddd26864ed9307148925ee1b28367130925d6af583f692d311e481547b9837a4b741df425984ea0962392c4f5258511ee1a891b484b311ec3dc82590e4923665858af484b309dc17188d904b217fc4ba81b912f6249c4a3893f0e5225a44a1497b84b20b8c2ff801d0a8e09cc8f481f712f6509c29f854d0be606e42698e970a02154429f854d0a8e42742ea8a3c92f7509c00e82e30a8e07dc29f854d0be6044c0dc8a6514c20c3c74b955f0d1a1c9c36994690a0251ba4bac8d9120e243c2a8801d0a7e15342a382730be653848f481f7284e4cba4b0c9ab02f1236613b850511aa09640dc85ff0a0a249c49f894311931cb44b447258f7211ec12c84d311b225843928737135e17fc18e827711920db2392c37b06fe25d4983831d04ee25ec49f8a3f2812045453091af0e4a123418d927514a925ee2ff89a112f628549748a1e92f7268405381b9018225ec3ad8837077d268639287292812251a4bdc969235e2962464c1b90382071c493893b119224fa4bac1b90bfe270c4ed89d70e4e25a413b89d292d3029c2fd85a52445258623d87b911b22684473831d0f7211ec12c84d30bfe2584493894704ee24fc2fd896904e6244a4b4d41110ba20e48c091af1275258618e847b04b2134c2ff85510a7e008c2a68547281209cc13b91af0e221c3c2f992f1045225a44d4896112f642f44ba49a98aa214fc1bc837f1a2619e4796811692d3154429f81770cf20b8246cc96913522362471c2f703ed23662a8853f04e6236448788e3121619ec1a9866316c542f686c8970a13b288c52e90d914cd26a64b489a18a0a23524b4c969134226a24d7c505123d26a62828942934325a4282891b063209dc49f94d9125525fe18f896c92d309642a8853f04e625fc4d0867b13520c648f4896912aa0c7c0eb8e7092d3198c4b483531dbd25a6a35896893530c640dc85ff06f60dfc51189db014e4c1c5228115091a45a24d0ca6712fe09cc8f4897b03ae0d4c739497f84b217fc1bd837f1352268498389af1576045405381b9091a0c6c8b447b988f6427413987b892bb143c47947b984b217fc3dc8961014e25fc0da895c9f7b0454243927492bb09dc4ba85fb0e5246cc4ae47b984ee1ee24d8c8ff228223b2445c37d06fe277c8a08a068f7314fc2a685f304b202140a88023002a02740da84d30bfe0df41bf87b9143a299405380bf0eae1dd4ad58165026a27d48a08a4c8f73096404281b509a617fc3dc888b144627f4053813306964992445c085036a1ca42ea888b2512278a3dcc37f06fa450412c8085036a134c2ff87b913620d5c51180a7017e1d6c41b918114ba46bc18e9336936309640428d131e52097c8f48fbc8f7302140da9297137226c439485d506ae1ee284ec47b04b2134c27f827304ee05440118015013a06d42ff85510a7e15342a3909d147b28f44b8509da3d2021471d893304be3ef6a138e3c947b25844ba88c9814e482a457c37b06fe044c08a88a7939e4c1c51e42598bfe22ec45788c504ee09cc28088a309fe229c46485fb09a6234439485d506ae13cc460825925a922be4578277119122be45788cc917f174430f48b391664c1c45f48af89a622bc45185ff117617ec2d2881c9b77067c1b648af8bfe22ec28784d306fa0dfc45788b306ca2334397868d04ee23242fd889f106220fc357938d11821ac428288d0913f517444f48af919a0dec1bf9307117e07042ff88bb090a36ec457831d23aa09dc46888c904e617ec92585d5114d36ee1bd837f260e22fc34584850e5e0c5c13b88c90b4a4f0428d447b88f609dc2ff88cd284e22f4497c8c91172168c45d85fb06f60dfc25b8391117e4c1c45988b90b461cb444f94432b6d12de1bc837b06fe430484e8431217911ee23d84b68e373a5c74986d72abd11ee38d896d04ee09cc3a68151003a151c1bd837f043246bca13892f03ee4c1c2a8853f0cf2) (ReplayFast.packedGroup 6 0x245c10689130aab09ec13c893f2546228a10cc4d10aaa1d3410c8a2d1492136c3e742198aaa0c9410c83eb09a21c9c35985510a7e115433c83211dfa009c011854d0cc2138440a8259054608ac837905b064648622aac4d307d6134439386b306c63bf42aa88b3145a142440c455589a613ec2aa8321004e154440a82a30a9a115436483eb09a21c9c29f867906c63bf41bd837f0cc21f3c28482590e3e1a1434689d708ee261409e811111f206ec966851f12aa20c413d874b13a6029413c889e8e3f134c38f85090e4e1acc455471f84b2134c3938efd06f60df41bf85f50e3e23fc1fb81ad0a3611dc41a871110e253c4183940891ff265c5b189888e3f17d426986b307f61c7c47f8349069a09ec4a848ff8cc21c9c77e92188e3f145477e801d0046096439d827f0e4647a405b840f05be11a438f47cf89a20fac33088150e4e1acc2a8853f08aa19e41b18efd06f20dec1bf88a71492273c285813d0f9e49644608a5507f6286447f83e9115e012247fc7270d660d8c77e884110e253c418388c49183229c3938efd1e5a210443894f10626240a3e7c8a70cc21c9c35983630aa214fc2a68547103e1f3c43f88430dba3cb41a68a5504f625c240cc5ff1426206442188bd8c02281240cc8390a3517fe77e85ff07fa0fec4c688bd146656642fe91bc902b0dec1bf93070aab3bf42aa44d1864a11541f5837b06fe28dc4a384d1260e291425b8a5d102a206452844b7880a12da268c455064a251c26883eb1dde0d8c77e88c123621d3452e84d30a121cbc47f8a230a3620c441f8601141923fe22a8325128e46c41be837f271a3bf44ba8555894a1552460c45513b60fac4608a5d138a09644cf890f0f662842460c45514a2142c192894709a20fac7778a3706c61cbc26a88c1140e20c2460c72f128513461be837f0d5e1ad49c68a50864b154429f84550cf20c841b183eb1dfa009c00e80230a9a0de42a3837f0266230451b88ff1342297439781b70a3e20c44198775143e0964115899f09a20a8c4ed81f9064a058c0778e0a864b0de41bf8329064a40fc821843720811346460845504b2267c1f589a114ba06dc77e872f06c628dc47f851f1062287c357837d06fe1ad452884d10352067c419877529fa26e48ce831d144a0ca41b690fb2536288a512c8c108aa0fac51b89a114ba04cc900890e943f1cbc2848eef06c6281e41f8a07141b09644cf4a078c0217f451183fb14c926861f584551182281c4d089c58e5a2712503c37d06fe1abc35a8a5109e613224d0c455118226841fc8a229343115446089a1138b100c53249a188aa23044d0840511a1268628783eb08aa230477783630bf604cc0da80a72316268448748ff9dde3bf41bd837d06fe134c26e84e314a2297496384c907f2100c0d387170d5e288c53284770a1e17ec3968a451086561450848c182a20d8c1f5837b06fa0dfc35987271182134c93c84df09ce10142018a29116622f451992c709920fe40d381a90e2e284c92192fd08ee143c4218a251006490450148c1918223fc47b49c38a4a0f9247fc8c111660fac39386b302660d8c0d992b104b2263447f8a1313860ff405288bc93873bf488d892787f228b247fc50f244523061a783eb02a2154429f84550cf2009c1bc801506fe1984083908288ab42443f5840508aa12de77e801d002a12ac77844558fd60d8c25b86b508aa100ca1384ff027a142c1f5837b06fe4c1c460892711fe27061f588bd14664c9c4e24927941622e44e0872d0bf6029c97a48ff803a005403083e706c624bc05381b911e6274c0898313257654da479c37906fe168c9d88ee908623c12460c50b07d6241c47c88f10e5a22ee2fd85a3225911563f5840511820fe41f5892711764ea420184ab11e6280450e84550e5a168c89e89c2918312dc3f583eb003a0de44608a1309ba13fc2018a1d284e28042d193b1215e47cc7d748c187f21faa459c3eb06f60dfc45944b787d62834526872d14521fac1bd837f080a13fc1fc88c1284e281c50b85a3096e0e4451c9307139644f447f4a0d88061faa4fccf391f9d22ae1b18efd115522ce345868d250522ae41f88310a35227e35a850b06c60fac45e881511661a34455883f1062227a455c5fb0bfa22ec2ff88aa932f17ec300899693af0dec1bf868b0d1a43624cdc1bd251d250e77e851a921707040a1929e87d70fac3f5cefd095e15521f5c403146a154429f8a0d284e0fac33c8a671216293c8d8894309ce1fac0138379002a0deca2981071f51242e1f58a670aa214fc33c9427141a28d400e837906f60dfc26d87eb28a63ea420291f323710fae1fc8a1f07d61fae292920a87d71c94a138a0d14c2266c00e801506f60dfc20283eb00c2275c98387ea87d7242c506801d06f200541bd840500c20fac466cee71dea0eac78843eb880a23340dc80a702260d943928a4f0a1628d477e84dd128606944fc813d07d61d2c259876924f61dfa8f6c5a9062254aa4bac37b06fa0dfc38b871912e942ee77e86a70d521a3452c4ef180c2103a777c37b06fe1a2c9254a599382168c4e94a4186fa0dfc41f932b0d623eea47cc5510a7e15342a3837b06fe1a2c34688f9260e239a18ac31506362aea51fc1bd23d9231639d9408915f29644538903115e3bf41bd837f080e231425681b9260e51a418989ce914f)) (q (ReplayFast.packedGroup 6 0x1a9c0779316881f117c92d43eb867e0cec1f4c5cd27e10ee6ad093ff29490ede59985d5166d0e469af80cb22a20134025913486ff347c5e684df1a290df6819889112d226aa1bdc1a32ab50de6117887a86df110c21690a2868710fc21e8429214d0c9626e84e709c6355a12cc1d503a61b1c1a14219895e4b420fccecf07563b6a0e5d5b5059251b20c2cebd1d7e0eac764413989023b2a083c3f7081101860d0836c809318dcab54027a74a4e8200ec7190de1005600e801480470f7c378401d804612bc77e873e802b008c77e801d002a12bc778402380920614013801d0a7e005401188f711da26c409c840509fe100c08388d5284e137403088f11f5e1162011c405009213fc024818507d6009c00e853f00460de400a837d039622e44ef8403251a1c7c0dc8139141602744ac85fb014e07e439683e5010a4afa0e5c403096e007400a806103960dec1bf930700921c941f580270a7e509c4e082190272041c0fc80f304b2293426e8e6484b30de42d193b108623eaa10cc18504320faa0e5c049030a0fac00e8015080a13fc201942700c2072c0d289e713be086647989f4839712dc00e8015009210140308403284e13fc1bd837f260e06141f58027020e07e40e588f71362241c47884dd276107e60138015020e20020e5c77f064904e635e87350a064b840e181430de24b7c0be40498272012452e83eb06f60dfc25b8403260e243c2028a6513b64cd446840498bfe06141b7821909ce07e4024836f0806072c3a6818507d60dec1bf8a4d096e17ec98389b113961ef4445421980920dbc2ff83eb0cc2103a024c3eb0e9a143c39386b11dfa154429f86790bfe19841b784db04b2072c36c887f009208641f4883f0d1a0ee48708391076d0ee61f58efd0aa214fc33c85ff0cc20dbc26d81cb07be43aa1b7c1cb0bfe0fac330872702721d3428785510a7e19e40c2837b06fa0dfc4f8909d114e450452484db0db20dbc43f8a4107d215541ef90d0839704e42ff818506fa0dfc0e584db1f76072c2ff84db0d9a139c1f586610e4e1d3428785510a7e19e40c28efd0806509c44581f913ae29342fd85a31c6e4f220fcc37d06fe45048d88922839717fc1f58661039607e41dc86b1081f154429f8679030a3bf400e8379002a0dec4458403080a509c03094530a4a103a1dccefd0aa214fc33c85ff07d619840fc825904321d3402483e90e4e143c0c2837b06fa0dfc36e887f107e1a14345868d09a245044eb84b7260e539c1dbc3eb06fa0dfc2018525284e296486742599c5a149471940499dfa0de41bd837f0092149486141f98bfe0fac330872702721d34287818506fa0dfc4f8909d114e450452486b10dba21fc52086011325072e2ff83eb0cc21c9c09c874d0a1e1b3c9058391039642744e788c1115e29520e5c5ff07d619849058391003a151c12c81f9235e154429f8679043216dc29285ff0aa214fc33c8185004e0de400a837b06fe42c486190db1c4e40f42b1810b05a6072c2bf82a50f6241ba1c8c37b06fe4c1c255436fa1860f7c86241398272146440a41399dfa0fac2ff84a509c2153441a8871030a04e43e189bc82733bf41f585ff094a13842a6883510e21f0c1bf837d2282272c12c85510a7e19e41c883eb0e5e12942ff8efd09c2153441988510db21ac441887fd106a204441c883d0e9a143c00e836f0a8e0dec1bf897b03f2261430080ab253a499c42183b9076e1a1434586870d12271c23b88e7022206ec3be84b90272114422990390ac600cc09d44a587220fac77e85ff06fe0df40c289fd2282294426a854d106a21c493a85190aa214fc33c837b0622276c9838a45081a12a486b439187d617fc330837f0a320dec50887cf080e23441c893070fd6276a1c8ca110e9a17fc2a8853f0cf23bf41bc837b06fe2914252839100911fae77791ec8f9f284477e83eb0bfe0dfc1be818513fa450452884d50a9a20dc42c874d14ca17ec5a7474d8e9a1faa3e1c68d062253c23a6c71f0bfe154429f8679030a0fac77e837d06fe100c1fc8a1d284e288c4f185a30cc245048718a170a4a433a38fc3f9140117fe0c283eb06fa0dfc45989e7146e45043938a290a161ac438f874d142617fc493474d946e0dfc1be818513ce450451486b107d61c9c3a6871f06fe0df40c289e7228228a428588b307d6100c51988bb14051d361bf837d030a279c8a08a290a160fac51b87271dfa28b426b854d10621ac4459871f117a20fa38fc367140915561bc837d06fe427c863843721991536397851a84333bf41be8219219913461bd837f13d64c1c4de44558e2e1bc210cc525219506160c2837b06fe12dc2019307080a086447b83259382280a10cc455030a0864280840506f60dfc25b9307080615442a6832123621b240e1851107d6134439386b306c6198412c873d07f2509c49788ff29fe1c8c3428b0b1dfa42ec43b886d0ee220fc0cb959b12b908660138015020e0c9412c89171256154429f84550cf200741bc854706fe086448f81f91c15086619288d50aa214fc22a8679125608641f5837906fe0c7418d87c2843313441f58325125619842a8853f08aa19e40138379002a0dfc086891b0692420a0c2c219064a0fac268893b1256096448b866124f21c9c359871f0aaa244c1a692cb0dba0614881471f864a134449d892b04b2) (ReplayFast.packedGroup 6 0x74c2bf46db811e07444f989f713761694a81413794b604dc370896f04f61b6a370c1d503a60d5c1a686e08db7296c52b88c30036004c529872900be24040dc857b0db51b864f789af126d1b6e0e8956b060e023c0ea85a511263a5451d81e516ca273209bc13712de1b6613d801b00261b3e02f86cd8a821524142c5ad05f904de46180210a9e074c009822d050a294c39d86cd013a24dc6898085026e0a3479446cd811e07540e881d3135e27bc10690211f9a07940eb89cd085a26ca142c22d011e09448af408f811e09d414246898b4a1882341c1d103a65552340c6810d06255c1a889208d070d141a389108d0325344d1834b1231188e311894d13460d344db46238c460d241a989568c4725f41a289fa85fb0744aaf4211803607440098210850b023c17e828504ee10222a8c5950c4114fe271896289bb1244a5a42d189ba291c168893689bb137449884d51251137626c84e3144d0b4626e8a2a850b101404782730036004c14291590a02023c20182fd0aa607542a0854f03a215240e9853f135e50342d7847905a227fca8388ef13ba029cab581b9249e0c1c3ac955f0eda0d1409689a5022657e44df42d18a02503423c84030a8215242d781d503a626bc00d801322b214fc0e182fd2a0a074431191af060e154416889e08aa307540e989af03aa07440e9855105a223aa2a8c0a7037245943ac87550eda1ff4653812b281e03bc0c0817d07ba1544ada81f912a608f4988462383a2286c4b9890513e655ac0dc830722ca557c3ac83450eda26d465395f913a114fe45b88c703aa15040e8854903a626bc2d788b505a3169c75b8ea90646557a142c08f080615040e8854904e60bfc2d78285114a2284168955f069622d2142c08f04e60bfc20185410a9216bc34080130042027417e81d503a2074c142895f12e62444053853f0b4e06d475b8ea91d024c44aaf82af10b50a162a085490b5e0bfc0e881d30c4624f429f85a72aaa0a1474046818026008404e85530a82153c2a488b7124a541c311c0850a7d009e0e980268bff2d942554555a3423c622a8c1d503a2074c0d381a92529151e93f887485a307540e9833b067a06a438c82d08a7f0744268ce3d1c7512de0858fe685ff006c009805e85fb02d430782d0851b07441428f3b051707f47ad428583a2074c118902103fa413a107c09b0bd21d1a0f4c6bb0de107660ea81d3135d04be2f8824e811f07644a4808f04f60a2a047c1e9122a07644a48279041e236c17e8983022604bc04784b7130e0754834828513020b7c077853e851707644a48279025e006c0e885490026463c108c05f2abd07a60ec89490d120bf44c1812f011e12dc4c3855303aa150436581e913020a14340906883d304bc0ec894903d2245413d89950e52023c25b89870d66084436d888511b609e445481b9041e0bf44c18999025212644c5421183a6174404d824e83d312dc4c388db025e04cc0d981e90eea188c4c5420f85fa260c18788da83d321bc0ec894905fa260c46d812f011e006c0e88013133209e4393930f00be55720ecc12f0036004c0ec84d103b709fc2a841d9825e006c0e9801303b23a7c2a3805e83b307640ed8899096e261c09782fd13060844107823305fe07f42aa828d051607a22aac1d50a82152483290670c5e16b217fc12f00360744009854700be3a3217ec1d105fa0c74097808f0aa6006c00982ff129209e402f955f250e3b7a17fc2fd063a26040eb812f0a8e155217ec1d503a20bfc17e871100c10b8e39485d50db504be46d84b7130e17fc4c08345129209ec4ca8279115204bc183808f03aa07440dc82e313062d944c789990d160454246872d28d10b8e2ff812f05c60c7a2ffc12f060e12dc4c3831d11b6260c3418915069625242ff80f313151a0e097831d1306266434688db060e023c25b898703a2074c34189490d9a09fc4ca857b0e5a1694352886d0f6a516c1918fd91d5203247a546cd8d0604bc18e898311b6044c4cc868d060e023c45482810372523420189908d071a0c344c99d03821cdc9524683933212dc4c381d50036074c009834d129209e413d805f132a15ec2d2857f9d520c8c75b412f83aa04bc4c082dd05b657cc2a6c96d2bc904be25b8987068e0d2448a896d1339023e0ea865b011e417c16e8980811f0c1c2a6865b096e261c0ea857f13020b7c18e80ef1332236c4c185ff13161264341827f132a1cb42d2812f011d1a0e4a488db0226006c0e980131152017c14081250ed21ed4a2d930b064639b411e81fd1d5618bc75445ff91b6044c4cc84b7130e006c2a0854903a6004c13c88a900be04943b487b528b64c2c1918e6d03fa3aa413d85ac824b06e4092457f8a9a12dc4c3834505920acc4a4827903aa006c009805f1cdd155600d80130aa3017c739454d803615040e885490026151c02f91132abd151e4cc81d103a609fc13c89950af613444a485a52abe413c11880c91eb514fe46d81b3003615040e88549002622a402f955f024a16b43b5876f0eea1d6c13d8683129113464cc8995097315ec2d28ffa896f07540e989af122a0cec19e88db03a2069c38b8305130612dc4ce89992a16262a12cc14d04b112de0ea81d323f912960dd84930a45116637186f90dc110b618e9408867f1c5c3888dbb067d04a634681130eda1edc438812928b6))) (q (q (ReplayFast.packedGroup 6 0x64c2a985410a9e15244b1921529c116b641c81b72349154626c882e896f023c38f81d503a22d944b3827f12e61cc446b897703f607f44494253840a25bc48881b703aa074c01391fd12ae0a2c047821504a612dc047871f03aa07445b2896711ae25dc0fd81fd0e5e224a25bc013004202740ea80270d9600940e890271e76179c818856524a20a9415a84b684a757440474205851607540e9802723fa023c01081d10026083449089ef040a1b3411882330aa2027445a8d131e760294129863313e61cc49604551804e16b42f385508b5b15042a480cf051b16b414646cd840a023c106802100261b34067809c8d9b074c0138d130bce121e0ea81d3004e47f44f984b913ed08160ea81d3004e47f4047820d124206dc01080130d0208bc11a823711d627dc397849f040a027445a8f35247a179c4f9420583aa074c01391fd13ee023cab9827f060e0c744f985a5040a26ea145c28b011e121c13d827f12de229405286cd0f56096c37e86e28d9b09ec13f88a5011e029448881b72605121e14581d30036004c3668279090e294c02f8a570af6169475446cd83aa074c01391fd011e09441408973038a17f48ea86cd0d02191a38fc1e512a51b36183808f063a235c4bb874712a5121e0ea81d3004e47f404782790d9a27cc45a85fd0e6246ac8ce8853117e121a366c01b0026017c2a081d10a92074c7438e6d1d3e07f42d6857e890f09e40e9824f05160f4c1ee82ff004e1b2c0ea81d31d5639b474d8ea51d3e521c157934a851707540e9802723fa121c4f7822d03aa074c01391fd011e00840e880130d9a027445a871f205a0a2c7a08f4d1e4627cc3178f4a8d9b08b40ea81d3004e47f4047827f038a27cc8ea87310c8e1a0418e88eb13ee26ec24f92fe890f1d341a586cd090d1d36243822d03aa074c01391fd011e09fc49e85fd0d9a1a04ab9831d11a62504183891d0e8f0794089868d2a891b3613f8646890f08b40e98027011e0084009809d205a096449b88a1051624f424385e70c37074caa08fda890f009c0e985e71a250a2e2fe8731198a46aa12cc22d004e023c12881d30696344c2f38280826f074409b41d985163ca209bc0d12abd009e0ea81d3004e09fc13c813704b207644be8729090e0cf43578284896f04147c24487826e009c13c81d912fa1ca412c827f12ae1acc142c08f03ca17f41b381d10af625dc46b85a50d1a4c2c6ee92c883b309642a0854f004e09fc13c85f3011e07440e981e503b2023c12c802703ca074c0e889f90192018a12cc08f026e17f42a0854f004e09fc13c85f303aa07440e9828504b226bc24389c9123a27644a984df06ae1ca42ea90311ffa07f430d4285826e15042a7802704fe09e42f984b713b2254c14285d50aa112de04781370bfa009c13c836703aa07445b284b712fa235c4ab89670e521acc28689770d16210443885a506365682323c54103a215240e98623a0423f340fe85ad209d12de2a0854f004e09fc13c85f303a612dc013827903aa188c18e86468aa3074c68980c91db904de2a0854f004e09fc13c85f3011e074c5318973026e07944e8848713e60d3425bcd1301921b32243c1d503a2074c19e833b0e2e52aa09bc1d503a2074c09b89f3135e24f41ab81d9a0423f141199030826f023c0e881d3041a0d348104027811e07540e881d9026e009c13d84b7119e298c0de928f2b3224342438f9714862d944ec44b785fe009c13d81d9026e074425b88c7037a1d1c525825913e615ec17e85510dae0d3c2698e97127a09343924747837a15042a484d70b5a154639581d503a2074c17e956b0aa226d41a4835513e626bc49e4551860e0c7452f890513a2127c09494c8896f0bfc01381d9026e023c0e885510e8e0bf4ab584b7063a22c4465929311391d1e13d857a8c37186c96a473f81361c922a8c08f0bfa1cac0e880a5037a4a3c8c09291263e134c39f8083247a02fc2e8875d0e3621742a8473f811e02942fe81d3049e174430f885d0eba493c47e88d30e4b07046664027811e094401382808dc3074c74f8e7305fa08cc3178edc850b27641a689ba80c707440e98e6b045e3a1a013c1d9026e0a1439580130036018c01086e30dc2027431980268e3f248404288b48dc7023c2a985410a9e15244529507014a06f4060875b106e203ca7046e183aa074c4d780130036018c37089dd116a023c0de9107221a1cac40788ea8dc3023c0e9834d041a3a7a142c0130036018c04781d9026e07540e988cf12fa06f48838755233a0a144d789fb041a4a6c1fd8a20850b25f4467802103a6004c14241d9811e09440ec86da850b027471f894483b3076413d8a63011e07540e882ff0af60bf450785a71d2a3a0475b81e5055e2764afc89b683b315042a481d90dc209ec17f828483b30764370c08f04a21b6e2018280896f07540e988ad06920d5445a89af1141076600d801300be09ec04781d503a215ec25b81d9118e232c2d28e811d2a3adc0f282af116257e445644b7811e07540e88905121216947408e951d6e079415788e52bf2237a0ecc27b0af6006c009805f235e154c0ea80250a8207440dc81d9063e19ec5b284b7136a2aec39485a5273e26b20ecc27b2bf20764af9955883b3023c0ea81d103a6076436d857f0dc227440f28e8906463a1a370c08f0b4a3e5c4ea457f83aa) (ReplayFast.packedGroup 6 0x17c00d820d03ca408200dc05f003602ec13c8013004a023c0ea81d103a60794810902706560a14396897680bf006c013809d12da0c1c05d82790e6e004c012808f03aa074402f8b65085a15ec031820d042a084c44b896712ee235c4a6872d0b4a40bc7fd90650772079c0ef81dd05120a1c09d4063804a191a02fc0bb04f2004c012808f0a8207442a481d312a60834311401b817609e40098025011e25cc1068646802702540ea81d3004e47f4097895700c6009400d801300be1b82097c1db012b054c031c063013a025c01281d503a6009c8fe827d0bce344c4ab4063813a009c04b81d503a647f401285410a9209e4243828d12ad009604a812f033a07540e9802723fa255c04e80630a0a4ca40a2896b0d6a10144b787310a12025c87e808f0bfa0d9c2a980250a8200842a7854907fa257ca8283cb2a0e02ac10885d10c3e16d442e868510064904a3189668423027401385050a82004c88c83e4833b0674047820d00c602740e98097205a186c1e883db1e86084411d80d11265084604e80270a0a4ca40a281510d96154c0ea802503a63f247e88fd709de10947e9419d811e04bc2fe8063013a07540e9802723fa0d9c0e88097080a1414994902d13f227bc0a283fd0a121cc44f689e113ba187c055885d10a6200c8ce929d24824a6c4f4822f046a2d947928f31137612d417385b4825f018c067809500c615042a480d1080e25cc2d78682812b02740318095004e074c0974137804e1ccc04e820f0bce46344b54129813a083c201896e80c7067401380bb0e660274047801b002609ec09488a5068a22b4216805f116207940314129813a009c05d873303820f5c4b6827b033a023c0e881d30252079409b820d1f8608f42f39024826f25dc4b5850b027a023c05283670036004c02f813711ad04a604780a5060e0d9c0ea81d1042225dc4b589530a1604f45b289670252235a108c08f041a006c0e881d30026017c7438e6d03fa08f42bf862f1d5506760ea81d3004e47f40ce89f683b7083c04e419d83aa074c01391fd11d602ec0ea81d3004e47f40ce872f080627ba0cec21103aa074c01391fd116a02ec0ce81db1375084604e8027040b0c1c4b641db83aa074c01391fd03a22d944f4868b022a1ccc04e81db085a268a0edc1b903aa074c01391fd2a1a27920cec1d503a6009c8fe80bb011e006c009805f03ca018c13d895682a7023c0ea81d3004e47f445a80a513e6054c4dd91870f561d7492788ea82a707540e9802723fa07445b289e913ee4c0447541378372223419182048253123408a81b9258902ee047809d04a2009c0e090be813b054c2bd809d026e084404ec1d503a6009c8fe809d124202ec340827904f60bfc49e8253128102ee0948405013a07540e9802723fa2484094808f03a257e417f82551239027609481d503a6009c8fe808f03a202ec04e88b502a6231c2bd82ff05fa0d1c45695f91162232c0f285a51fe6408a04ec2790252101405d81d503a6009c8fe80210026229445a809d04b102ee05c80bb033a023c128828105fe18dc17e419d817202ec36c4153880604a2086c73524a902ee01381d503a647f405d868104f604341a389b50172006c009805f0af6094c55d410d804e07540e991fd01761a0413d8129235e0c1c0da802503a2004c4d189f3021a26ec5b289e9020a23ac4fb848d0d1604547f380f10e5a196c9ae410d804e07540e991fd1346023c01281d1002607944f2810d01ee3dbc1578f82817704a48d78307036a023c05280b903aa074c01391fd06ce006c0e880132bf2017c0ed89bb13ee23ac34681e502260bb46b687bb0eba06740a980ba83b702e400d80130252017cafc81b5011e07540e881330696076c4ea825583ca08141918e8883b702e400d80130252017cafc81db12a609ec4e8857b04a716942bf41db8172076c191801b0026017c102c08f03a2074c0f28e8683b702e400d801300be023c2a981d50a82153c0e8854903b6538413d81e50af624142d2902883b7023c052836703aa35bc446412983aa074c01391fd011e0d9c0e8828b0252076c1298279040a27bc49b88c3064e0c8c0da81e5014a374c52b888d12010816102812904aa142413c82d104a6076c14581d503a6009c8fe808f06ce27cc46383270646029452f888d12090816094827903a6023c2fe827f049e020c1029413114220742d288ca840b04a401384d3040a54ca13fc27f02510b4613d812884a704a4129827b05a1094e0ed81d503a6009c8fe89ef126e27341a3825313650b460ed812903aa074c01391fd05a20ca44f989d1068e26d4129c31d04a50ca609482d104aa076c0ea81d3004e47f40478279065222c4947959913aa127c472432983aa006c0e8801316ca017c2bd8329116a0d1cab5831d11590ca6047928f237e5662168c1d503a2247449e827916ca1cc4469894111424ba4496427f8be2009a12ac1bd036e09e445042058d760b420edc1290036004c13c827b0d9d04a6145820512de076c2848911036e07540e9802723fa255c099808f06ce1a04191832911ae25dc397849f04a60c1c18e89530d1a04a444682551081094e01381d50a9a0b6a0edc20504a6076c4b984b912ed076e00d801303b5094e102896f122206dc013808f04a612dc13f81c512e647542fe8731060e14fc2d687ab04ba)) (q (ReplayFast.packedGroup 6 0x557a49fc33701d20a8a49ecf511fd208c4822493ba09a3d641188ff8926f15cc33c4931aaea24c47a3822f1e5d24c611a823b1fa924be2b989288ec702ac3b1492d92c20b7a495cb2103ca2cf2494c6cd0cf1247634c859290332474741437f86fe2064a908bd2924f13545f5491d923a3aaa492c2190959248e4918e6d046e39ca491c233047a3a7a490c2a50cf91d866898761046a08ec7ed48439e5e210c7ab41d983b23cea48fc5390a8a19e248ec22f1db9246eaa890569233173411249178b9a1822420d08b1082404a48ace411ce208fc7654899890e22640d74909921206ba489d1bf11aa244602d8b64921f557c74b823d048238ea486d5b5115608fc46d4909867206aa377c7330ddd241e366865305bd241655d91cf193d240e08993432615240600c83f3016d23fe03e822891fb1cb435548f98e5e1c9c6b0456b8ace15aca39901e91ef1b3433f48f386fa045a478cd5b09ca135c5f348ef8b7e17ca364c5bf0d9123b62b990070be523ae2f585e31175239e36692d891cb52ec84b8b6891c71f040f848df9176182246dce471c8923662a290f491af0f7ca0648d588f2547a469c62703ed234617b8608919f112c227901a9197112c3d048c78f42113c71346c58d8a1a6412a482f9f1e20bca6e90149187152c11446518ca2230634090f4888311142238441216122fe19383a4917b399c72e83ab1cbd22ee34d869704a922e6114854b0545172e2e58608916f42040f348b58e5a1cbc68d48b38b8a0952458c49901ea04aa234c4690c1122be32991008087010ca7d48ad80f602da455cf171dd60eac77c48a99d423a8c1d58ea8914f117c1d148a583f23b42451c07707d6088a0bac58f11c505be0ba816f035d015e03b92b900ee18c40b88057050d228683a82cd1f29227e37486cc913b2a341ab8ad09133119c1d142c5858a3ffa44bc0e100511ffe397849b0d161ffa066c0cd018a06ba448c891112e29bc07b8a68912f03cc07a8a8a912329e455980f1151d22365988aba85cb0b94264488ba2f2094a442c02d271d043e346810e90ff0b34846487d8ca60a7a263c4c710f7172c1e544c5898a06aa267c2e5099d21be19c822a90cb1aec0a74843847a210611d8f66905f3e3c16682b520d9206627284d71795043e0f28311021d20569d380ec902706ec5b6480f8e5e06f48bf42b991b20ae47ba429386ca044c9ed406185260182400c56d2a7d1fae304848720751f3e39a84ff0a55116633084e708b11f0e09782708f83015c02981ae8f7b007c08547b182d606ba3d0c7a10f623ed42248fa48f6310c42198fac8f4335147df477f80fa06ba3b5c5a506361aa23a6c0a70bf646ca3a3c1c1241909ae135952284ff15b413f95528a2319e428886490c961afa288d5830cf1121e28884868e47144495945418a221502193c511064d15262888548872314441c8471f8a2256ba056c511015916fe28885be8dc714445a346e18a221f021e1c51107851836288860c8dbf1444a0b46d98a225642367c5112a35194628886508d9b1444ad645838a22160a35fc5112375194e28886528d07144497542878a220a1a340c51125ed191e28892b48c7b14448d1426f8a2209ba318c511226918be288887c8c4f14448ee46238a2244c230dc511226518262888722835f14440d746078932538a301c51102d644e22f3c511090e0e922e1c51103a21b9437485e323ba095228ac82909d1144691591e31b02144428a91be8b7b18f49a845b58a8a19fa2d7c01f045116b611985dc884f109c1e5458d85a61626177831e8aff097c12382808af719c429a911e8aaf1574019838a8aa70034aea454f814e17ec2ea91848a9b12448fb433f884a193435b86f086031cac93b4061863a0cfc97883010e1e01822a4c6310c4d150601b92b28a7f4f4496844ef8932124c69944c183724c2c9b780be8973038416b810a896f16f49c044b58e62188205dc1b5017512262b685f2890f0164a0f447f8102173c113445b84e64a92217c3e303010ae67ff82b91fc102ce0598028879319340a391d687734d8c1cb436fa64a0f548a0432b837248b45a7432980824a82193c5890b190bfe23f868b09aa103422d888e85fb1cbc0dd917e802b005485942e9802a170a173c01507910b9600a86be85a3005462f428d802a56a2145c0150c050a2600a8606850f00548c14285802a182213fc01510c909f600a919284b300548854029802a00a212ac0150aad094e36885da842b14d44404213aac639b2108c43f06dd083e34691ec83cf06ec40741df8e5a12220eec1bb16d5076e32a84c0834b1aeca69419d805a0ba20a9c501034904ee2b387a0826f09249cc412f802a0944047920482530d3c36f40bb89be532a04ec48b1025025628694b880c719348ef405f8e5e4c22013c447085d00960d9915680430c4ca9b401b827e54a2009c1d3011e004c010820d004a006c31b8633209e344c04180cf08060fec1ee9505208e41241d588b7141249a44ff40218036004c012809d004e023c1b381d503a2141410785e7026e04a4954850b027a017c45280a5037a0084041806312be18049268caf0eaa04448ce87bf060a21ac88482e512a5018e1fd801a8043009c04e801b0e66179c8c680210a9e018c1fd83ca80c7006c01385e70421017e203801b8026009404781d103a6) (ReplayFast.packedGroup 6 0x42c0bf814520fa003483d86e294bb1b54742465783e6238c32b86268d8326bc19e833b02121b040a387a094b70abc1648eb894b31124218900c94af3a141598e6e94ab49bc81a8f3d1ec23cac0ce86d502ba1e2c529c7cb06c129465288a5305663f8a529d06d055e4052528d08d20c20adc7fb4a4f8e2e1c743624a4d84f2019a525ca0f220a44ba467c8cf215a292621990a0902b205499f4a4797be2f745dd8ba70f462a3a522c32704a9258607689610849290e2d290a4945b2ed4665834f1931176651685d890cb07cc31386bd03e607c44718627002e006443245af8b9a0cd42d783c28bcf121c0d785e7015e00a23bfd4550bb501ee03d877e80230044a284a418d9e4ae220ec0e10dbd053e20e85e7074a005c0a74a3b9c9239341d78e4494732a3c56a84df15b527c64f88ec482f305f41f081789033248c40c4a378b72288a51ace63089e3c3a48bc917281528ce2dc937883ff12bc0ff4a2da2c20e1a515c1b514fd28a60de81b714d1289e1a58cf4937b0d5c1a68bc486130c244de4a2589be3552151c0351ce10466151933f0231288e2b2936903c10ab676682cd1cb10aa615482c3055a39ba154ceb905523a124f8c9f11d79281e00c8a069443169c62a4a1f87b2503250ec57727d5258e31389629437039414f4a19a35e07fa50bc8ab047a2292508c60f225e02d4ac6428f851e26420ffc1ff166a28324f1c4c5035d07fe0ff86ac93ab160c12a430391760c0a0ffc9e303fe25dc508848f13a9284e7b29089046a41524f4d2e3126107fe24789e903fd28461f18a1083ff3b140ff8e90942327a424789e3142225dc48d4a11891e3c3424789db1fe127a64f485b2941f183c50741ff83fe3c2a187c30f0636334a506c89b1d8927a63198a0d13c625dc247891b93d2246c11e8233209527a64f49012941f02d41384a0d891e18dca9243a187f60e820fdc1fb1d8925de12f825700c208944bb822284af097c12b4a0b96720c445aa4a098c120c9c34f4a07802e053c3e04a05a4a603b2501cb530b4a2d52500d4e90fc2037c06e80cd257115fe067857e93ff08d47e549fd81ca0a8a339c7e1045119be0dc88c88a6319cc298866e8c37031430d49fba7aa417a4fcc271050127de03b82632a3127b6917959893d33f5411b8ff683f707ec73e49e393f2278c4468abb1d8a27d42d489ef157627d42d4888d0b663c2a4f1c9e9091e278c76249e993d227d44fd888d13da18dc4fb49fb83ae123c73e49f98d5a278476249f7aad627b413b93d121e615dc31993eb108127d618a8b55062e2caa4f9d147220a11bc238858f28f927c61d48ebe93df18dc78549ed9cfa07ec1008f0b0ade47e2171c35328221c0c17149eb86a6175417191a90c3927a62478ec4811b02340f893d103e60474ad849e78b4e3b224f2c5fd2a85278e78782c31cf9278618a8b13062e2c0a4efcec70da23b2a4eece711d7608f476549db847a39f24ecc9b91e1522864508fe893af039415049d59c923b5c11a8ea686130c5418b830893a7123c42049d19e42055c7b74927864a138449349a384763daa4d0cf5d2129152e2a589a290eb42ac9b8901090870dfc4d04841908227444214723807205cc0b687228f2b1e742d2879510ea23f24e8c24115e91d868168760939f17f42fd8ba485733f9c15c49cd93263fea4d9c9b303c1272e1639382939314e490749bd937a2aea465c2a12a021b7a463c62302151e8646387a1089a232a4dec31b137926ee62389ba938f30bc2d28c2c938b15cc2df86e50be5270637386bb10f721ec1f244c5898a1b8a074d47b01cb03a407281ae93732aec2d485a519490c261848b40933b3f044dc899c81e32d3464f80f11791172ea8086cc8b8f171c2e549bf81e204aa137c60d24c209ba4dec311165126ee6148b07091a30ba4d9c035136526e67e0941b089643a24dbcf6302ae3eda045c6d702ba022a4dacb3b2be126ce01680311e3926b64d6935293631a340899526935b57dc5c049258a4a24924d5c43121ad233e937844920291106220926f1efa233c7c049a58bfa41424d1c53d0be52686854926f201d267e2d385a917e5267685a844d215d04a62738128933346dc3134997a28e03b429f4995802247924c9c993058e0abc7c84993a0ca0ad47d048f18a3223c22e1c5eb0b8522c618c88b0902712744094043880e010a2d6c5650b5923e639688f8932306dc8b1498f8c9e500a4c6c73721791536397854c927f00d498a46578cae24fa4c5c72d262526261aa9272930f0344a9249858e5a48ca4c1c3492b4d260634e94788517004c145497da2b607b4a72497b858e0b247cd444192f6110481b497ba15242b42268fa6919710d446590a692ef150c00b919092eb50747ce8ff7056a41824b9c7270cc61a924b8c25908e525be63981e519a5231e71388c723fe1e824b5c25908be0172371c6810dc50efe39590c1077d1b16362860892d31ccc3794967ab6a22f416388a492c71f048c849618c9a0b7a364c1450d911f1e6288b0f183a314c61587c71805257e1c7926692bb040408180288d9306ac0a186c892b339cc9378ece92af3aec76d8955840239ca4a9d33b03c107ee0fd8e9092a3189c0f9494da84a4f4499083a08a7f14fc5b2494984623a7a4a3cf31046a3f5a4a2c23b045e3d224a1d0711fd608ec7a94941aaaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cca487c76104ae243a545ce7d075a39da335c6a10cd5298678c8e67059a3a0252bcc4d14ad28ae0d98a2a944f45f417995f6937b26f45138bf694bf2afc0f28aaa94bb3a5c10982372abd28b62ae83848d3716fc522460d8d3618324fdccb70cde32aa085c5090a1a143c69740dd82164a8406e48ad84d222b22f4c5e9140d2286915956a857f28b445082bf0576406a4b2cf9f1ff20ad4831465592ca195466384db1979278e4fd82c48a9f1ca42a748978e6248a2305c05313c517b630585ec81671464059426d8b9209b2263c07f098d07560ea88969167074c4594a5b836a49921dcc373077122de24e88b68a2315bc2884603833e180a4c5c48d28cd0ba62b982e88f2f1b2c3cb497d92fa50fa493cbd9124e262a480c9011ebd25964b28cb494b34a640bf814127bd295e6298c4909be2e624a3d04704623d520a5d2530d76052c9ef4901a0a608c47ff44d792022fbc5fb84d717d124ee18d812a8d2f1a5c4a3893a949f0f7c0c04a47aade39ca405c00f101528a600890f09203240427284d91ab9037606e847692f7456c254493d92f624f24ffc4d12abe3a4c52a815d172525ee11d89fe829317140a49284928b16bc3044681988a294220fc0ed083e10945b282650d0113d60dd8a2883d31cd427a81e884db09b4a684697928a24ea08dc5450d2e046a450cff90586424a162c8a1144a25ec1628f7492f70afc15e8f80914322844bd8fef05963dca51cc02f256d28b67f69072944b0b0415d82c31f4526ae4d591b8934f3b3475e84371d8521fe43f89a729be3dea503c3db00b921fe7ce887f1fed281650291488cdb4414897866c88773edc870843b21a5278e13481f088c3118c23089e2939f1a340899468933b1f848908970933334242d28d0a8397072c452496b940e46424a6cb65129923d647a8180925b0cd420e46d98dca1ba436c491f8e0641e2480ca251ac523e60db85228d4f1cbc35348f58216037c0bf48df8066394a421c03d21e21fe406f833a8b97172c33f410385e20bcc08181ab035d1fbe3f7884291972b445ab8d010cde348a45dcc9711762efc5e948bb86aa0d1c67545478e5a16942a386a490870b2478c47ef85921ef60fe8e988e3f296c52b471394c246da360c1fd1ca919b69e881f12462014c1fb4611855e41aa00dc01b125902ce47c872b0e623592057c0af016517fe14485ec803b1c4c00e43c381ca0f0a22ac71108a90b960ab8f7e849b17fc18f405d87be0174308940c80bb017412685b30ae648ac257827906d6102424785f121e60fc4494424d80ba09342f8867c849b0f7c308940d0c22017416c82a50ae6004c126822d07be123c0c085f107a2210c9a0891f05c9184602e8573095e149c13985f1123e24a42f283f90c2118168828e928bdb0e7448e417382e605b40d7458f96ca233c8a34441801e1ef21d8ce8f03fa3ba202ec3df00b90b462b4866d03c107d688281f511bd0a7613e86f0820706bc19b89d680bb1104a0685b3088209cc1b5824d053a06040e1817f01be472c87e927d2456004c11685f100ba0c7c085800d020617bc2f283f91176232c18241039332464202ec18108f205fc0a080ef20fa43f400985d1060e0a9418e81030b1e0b4402e838f095625ac52a81170bda04ac3b787ef10b20ec4a758fdc8bdb29746864343949e2964545429d888250342d988f5068648ac124824d06d209e41b58273133a233c2f6829d274e0a7408b8109063e0bcc17882ef0b7e12ac23b86050c120cdc0d7809f07e63a4c71c840f14722f745ef89cf06550a76360829b0e3e0a7407283f52a011b06177955f0d822ebc5e0834917c117b600985ed131a1bc438b87190d6e09f436f93ef13ae164c00f8900933b0c741698e39148d23d61a1922b049a09e413985b311ea042415c8e39175d23d618e82df148e154c0f8955f0d833a4c0ae84d0881f34345e484df1a090d0e124834314be0c7440a4343888250342d9827306d609e41b4922b0492093411685f10686042436087a10572267451688f5151e2294207955e945b28b42d38c9686875034152831d0b1e0d0c52ac9ab1d250d0e255845f1d262954a3688db114a1b540ae8bf517562a4c5fb87a3177908461a1821094bf233c52f4a8f9952139c5d64a8ba0024022527d01b2016400a524c2d3021126ae7838ee308663bb24b2ccbb09ae32ca1a1c34312ca11245244965868626ac856465589aa1384660433f8e22293a19ecf89067d051e9d380ed028d08464b28211216210ac86d4147867a0cec32a814691eb23d47cf4a678b4a1872532c5a5231129860a284ca93172fc426d8be4820f0f4408346c98b4a262a220d22b06d20dac220831d095e09cc2f8858f0b66298a2c7c1f311c607c4918858f0cae1514364800d00324e1240ac2d3102a1e8252ace9314aa3a142248e74898b4f440f988e32462163c0d381a9098a11da52ed55f1d26295452e4a5f82121e82467ca6101d91b8e0c091cb27a911062f285ef04e60dac13c83692456004c126822d095e0c7c45d8a651576297c22086e30302472c87e91f929e6107418246e3863e1104531818127a21b8c46a90f3119e259252fc117196a316c52f8ab294cb0c7c2d98a6327a20bbc46a8a5094c7123ca9244418212110471c8aed17422ecc0ee8bb494c34e9c8a44a5f93365172371c0e30212) (ReplayFast.packedGroup 6 0x43c5ce44bf971e2a1c04f8b99092606ec5cd87312b322db4947874d0b4e20c441b838f17122e449d9881f0eb644bc381924f076a0f140c78b9709aa12fa087c31b021e2a1c04f8b990e5e2e4c249848ba5da4aac0cac193031a0654091410f813e2e645c98493080e2e6c3988b8f03ce20d44388b9d095e168c0879495172a2e34968838f1025043e04f8b99080e2e6c3988493037653b45c582752ae60c745c4810f1719027e40095fb171e17d45c480a50372027c5ca8115091645a2195c0a50bfa0caa2fac5f507f22e422fac277173617d413a8a868beb027c5ca81b9014e03043aa87fd24822e3a04fcb9d171e027c2fa81c70ede2e6c13b8b890c020ffc5c8476f950e1c1c25086130b464c9c2fe85fb171a2e245c880b500ce16cc18d87951d92078c18e88c3141d17d62038b9b0bfa163e13a8b88813f027c543840717362d3c42b876d0f2621c42038b9b0e5a168cadb8b8d09420c6c3ce82090ed604ac0f1891c813f06e404f8b8d264e00845cd876f04ee1d6c0efd1071711027e39e81c70372077c2c781e3287e2d9449c86531716040c04f80c10eb21db44588b928b1f163c0528b8904ee2e6c46d8b4f06364894103458f83720cac0608b9b0eaa09dc8ce858e83bf077c3158b9a83bf244c5ce85f5171e2d3c42b88710b461cb457495b7171a12843c9876d063608243ce81df0256078c5ca891d859a24e45c54913973a17d45c78b4f10ae21c457484a10ed520062028a868c231cc491f89848b1f21ac5c4403980720714200c3a7118d0fc64c386ad12824a1448743a7a0fa0422193c6e1067206ac2e4943682eb2d8c3044039807200f4007800d02ea100413a93d104f2101c1938b63128220043b0432784ea4f4413c836b080e0c9c45f83f10b661824aaf869d074d100601c827502ea4f4413c836b001e0034203858f044e54642e686090c2216cc45f952508021ab2477c6ad2a49184623283268b1f10142578175001a163c998803904ea05d49e88279001a54945948c448b1f00e401e827502ea4f4413c800f001a101c2d9891d063a163a0bac3fd02e916364f4884082eb101c2d98279007200f413a8041001e0034abf891d063a4b44308817509a2557c4a0824125c63a5a0bac27906d600f413a800f001a0714203858d02ea4e5c8c889310ec214e448987cf11dd184620388db13765494844901121e616343088c08923b07c4a92955f074e53ba40ac5b904351a7e7a189468cdf443405e45af80ce2862134c5851659015e134805681cb4ddc03380e488d3117c48e440f80a247ca072c40f01ca12ba207c0e50bd218cc1408409063a0f4452540e581ca235c29385e90ae6103c33a86e5002618cc14082850956178c362440f81ca17a41e1c63326f90e761ce847481cb0f8c3198a55095e2954292866f0bd20604072831d220a0a04133825104ca25dc2938529054a0b7c1e193a7131a0f441ed89ff084e2054207869681cb18cc52a84af0bd20a94140825101ca098c1e88bc081cb2954292866f0bd20a04128831d0a4e0f440728455054a0b7c4a28bc081cb19bc2f48a55063a152cab3828107a2094415282df1782149c29485c523de03944a285af035e11a434f4bc1928227fa52ac63314a92ef61d48ef6958f0bdc0f94a558cde235c1ef848f148f06044db899f1e1519be1f18633148e0f44204866f0bd20a0418e8a4b9496123c5de4a3b9a7628ec11d8e7c948f19bc46b49498e6a13fc2f5829c8ce7070c979466f895e19cc29385250a5218cc1ed85e9054a0f441fc828104a227fc33788a900b62502499c933148e08ec4a4466f85022504255826704ca11844d581171a1233dc563866f1a1527fe46d85548d874c9c61146738a4e149429485e90b8a4bcc36186f10d7a19ca361c5e90a4a14a42e292f30a4e18cc1ed956707f247bc5e0828112ee098c25587e108c21b0c4ff842714aa103c7494bc18aa60e9202ec63300b92efe3e08174977b25dca924bbb895e54925dac2391c852ece23384ac975712bc7854ba58b4e35924a6d3d112992e8667d929b18dd088e11382230b9a43da5b5c5fd2b152d8e2e68226969b43f48e586e0936f2d3478f89b6969b3e747ab8159210d2d1e383947691830bc446048c396ca047c460c8c3035d11a629384688fa33aa47408eff1cce1f4478c44d79a664a6c64744cf8e2a135c250837e834b0694ab384ce860b275c182446388c6230259ecb3b250d2cc638086a4965310041d143a7921e4b8caaa4327864e0e9a585c3af1d0121be1008ee8835701f40d585cd10dd267e4cf8bd10b4a2f3a4ccd57d133122e645c8c3c95eb531ca1e8c1695db06ac19c89168ad715ac85b4adb88723c0a56ad3a720ee141a555c98d25092a4e1208e7294430f6437a48b99802306c1678c408b6b14e42da40e580fa039419988b891a3099c46848c380fa0ccc46189d6939b0cfc23b410f8b4a043a0a4c14927a5271e2d2896e91b7271c2d48a20915356d4454823111b50b0e0c295b5058651b24c9c9931fca27324e2d25b04e2283ca8e407f81d601fa261c7170e1e2712213d5b511b608ec452407f80fe130c2134a8b95262a2a335c55b0cd52a4e5558abe95173c3c5458a9320212a2e54582b71d691b0e99291c904521b0c2644abfa96e3c62555c3ad15163acc15b8efa95270adc8354a8f8482)) (q (ReplayFast.packedGroup 6 0x71444f945d2a9223e42698af1169a2502456c27904ea0cf459a83fd019e03442038b5319fa346c6388d2128ba20c48ce92272536078c1058940894b09e413a833d07fa033c0688407094a2d4c67e8d1b18e23484a2e8831233a23fa19ec6ad067912961fe80cf01a209d44818731122631cc67f8b550bc202ac456825d0f5620e42528d0a915b2d540dd8c7312de23c494d87ab1072200c45694a0922716944898c6b169617f40dd849f2765244e4c2885d10a620e48ce945d11fe2c6a481c3fd019e034413a8cfb1a3a2614429919d11e22e8247fd29b11e308dc5da48b1900622b64af88d4913f101c45a849f16362d2c5a98a030156465c91a838f11aa2ce219ec40718562c1c6168bfd11b606ec19e4883880e30ac5838c2d134a2ff241ed1bf12e91a2639686888df31be45984735908a220a34cc2ef131d13f627e80ec82a702d40a9414b8be2052a1bfc73506fd0bce38e82f2873b1a641ce47b1836e28aa3bec053115901f6203807c8e7f05c43d8414f8a8a053a38ac1c114b107d6af2899c83a307440fa45d98ac61762376c6e51381052e27c814a8db30c4c481408b8482022a2bac4fb0e7d11fe27f955686cf20c48ce883d06ce1df412e811118290dfe35d86ec84af17d4976424ba3364bb2113d3c70d49034e0209110812f1cb43948d2480fb09d444f83070b8a0924113801704ae559c23f824b27a615d41ef83fd074a1014942925300fa5344244809701a2034c0d781370222557c74984d106fe1b6438a815d084e52445cc489f8b8a0924113801704ae559c24480d1232255aa12bc24904ae0f7c5554513867e12b204bc1bf0b8a092404b83df25e5095e13a824904ae15cc982814884af15cc12493d30dd2144a09bd1ef026e095c03e82f50ff921f612391ee9027009c21d4037806e4dd2400d22b1cd11f0e0c0809e8f2b0b64257873982121cae00e867c88c7193423146d991e2544a34fc739263908ae123929904e608aa34bc4fb03011a4e01793e286ef15cc1bb86d88ce72654a9684af29d2013402581c30f6118f676682b71d5d040e32981028c4f08ec157926e8b7b2aec60885bd1819186e38b87110c4e2b1a179c71105e621f2301c65f0cca45ba2e0c72f093649aa241cc271536306c61e8c39090630ca110c01f001e08843e145038f324c8a278d22b1d7112ce30d8a28885f4514025800d0c0605c431e4183830618221ebd35307c90e7e04d90b9277a56ea1a1d45d093e53da19ec5fd276507b638889a8803b100c00e4153938a44ba00ec3f902a600749d485290e6a140c0c0817d2552552c09f833d236a026457681ed0f860a020f6c01d275214a4281817d0352054caa592a920b21cd402d81ed08c211da19ec01d0a06033c0c041538a0610bc00ec01d07a2054a13fc3f91701054e00e93a90a521cd428183d70de60f4c35c817f07f2170205bcf450715007600e8503016e026c40940b78be2007692f93a90a52140c05b817f027e007439a8503265a0cf200ec50324be02dc40984050e6a00740729408803b140c9d4925f016e14a40bf813f04fe054c00e942f187639e473f84b31cf5007628193a924be02dc40985eb0bc60f6c294817f02a6004c39a801d068509fe13f85030dea497c05b85030bc619cc146d22b126509fe92f80b700264ea429487350a064ef41f285e30bd605fc00ec01d113d02de20283f90a0602da0a9c40507f2497c2818153016f0f8c04986f525524cb40f6803d0026096423b8631292e0e7c05b828d0b6907b625593a882a7101400983f90806054c9d485290e6a140c400872b034e06a40a088130bc617ac9ef889f08aa07b4230847700b627e20f6d25f0a061cd49d484050026204c2f185eb113e1bc435b93ad129205040a993df07b606a41fc840308f20a0413889c5245609fc0f684f1135630fc61c8c27153630cc3498c1a89e305040a9850310264f7c1ed85190d96054434b88a90d3e1e549c0844909e1227e37286c50955204e37a93bd07c9200692f93a90a52140c00e817e8f2b39441188eac803b1c7400983f92752140c0d3801d23c2552c99685730f2a11dc2554795a8424d5433a93588e57140c9d4852902fd1a5e39a850302821a5c9ef958911fd16f64f08b03093e1cbca1d43f18b7a18cc39588d707be03941f883e30ada1e523fec369035d1e56247810900ce291a3b7c36914351cae2de85ae8c4b06d404292208bc317ec2fe8c7c842343d410845bd8a7215b40688a190b7a0c7413a81f3080a298a2dec3df0b7a50341f885750ae615b406880cf0072123c4db84bf10fe28ec5d645bd81a228621f8c5bd019e0f7c1f8401b885a006a1f8c5bd0ada14e40688a1904ea4a64a06836b030200e421681f307e116f631983df07c614f429d93f3281a10241e8912f0b7a496c0c0872523d627ca2dec1c1281a4bcc50784088207040c50d458f8a7a14e49c544bf830226dc04f43778e6615bc37285e10c4a227c4ea430586ee16f2180c6830609077e2038066813f027c574410f8b4a1a8a04fcb8f03be2e6c04f8b99021e07742c7410f950e027c5cc810f173e1cac0ef8b9b03ce20dc42c875b106a1fb424e85a7097e493c30e926d076620ec0508a38832b1cac18081952845077e04f8b99021e2e7c3958b8f03ce20dc3ad8407150e06ec13b81de8beb20dc0c99244821f) (ReplayFast.packedGroup 6 0x163a2c9cc6d0c2616cc64285a30b260074643867d250248ac78c4593813a2e9c0338f0b1db604242928e6702b63c422c7cc61264e2c7a2c0ccb727ca352229bc5d520f110ee0098376804f10ec0138fb3100110ee013843b100210cc7d8447f81e64dc2172cf3305ca3fea1fac6e70cf90c9617b825f0355074647d81d085e70f14897424d82d625740b8848683d3249c986832527ce35020c1c0ef05bd057e0af80be829f0bcc61640ad8e7a071c20287cf07f207a427f814f2a9602b41b68299080600740c183f50b6a0932234c1ad2a5d09360868299003a071c4b5824c87eb2deca618102849b1cf40e3824d06d9060e379836d0d72552c14c87950b66004c152831d00ce19dc432837d095609f4234822d03060f7488c9345049d060e0c183f513324dc474043f59ef20fd456d8e6487eb50d4adc8e6083073ba472e8ee71dc610d44cc40ad8e7a13fc0a786f30d72552c9548299038e1f3c1b681e90f2a100c2d983f9080a004c00e827300ce060c1528677095609f423f859308ce14dc056891714ba0fd229bc3dd2232003c114853688ff019c13985b304be11fc1ee85378ec238e404f447f854a20641fac8db1cce3a0477494351e21060e0e387cf07f21cf41b681e909fe053c14c86f3255204343258183095502b637680ad07c9060e2da831f023e107c23b805b292e275c5b2414f838e1f3c39e836d03d20fe420284ff003a100c1e885eb0be2039426193050cfe172c0c181490c9a4704133939b07ea053ca8e43f58e7a071c1b684ab28b20c7a179c085179d07a627f86f50e7a071c1b6840501ca1bc435b81e908fe100c1ed85b307f20074084831f24560df420f87a1022e26645308abb13f62aca0a4c2630291087e0d9949e82eb0b4c07082f306d2163c178817506d6087c2ee8b3b0a6e4f5419a83330c1206bc1fa85808bbb18a449686be8b1f0dac2c7417585e2230403d91ef04c205d431a8536843f087c131841c8b1f44044578629167515ee405822889af340c2d18b4680c7117c03144a58b1e50021afc443088a2002191c241223d086e19182af0aca1b5c2dc835f0f921f2c893878b0436000c0f0445d84e607ca1f6d22b1cb50df604e8280854f0a9c1be8fff047e42621bec23b0482407a153cf3727263db2136c2bb054e0af47b8417584da05d21b3c68d0d4d0d0e3269332867b117c9b342fd867e25c2167c3650d1a511a13ac485242501c611b832300e220520eec24103b908d684790e90da6439a10cd37f0a61076e0ed837c804f204c013844d086a435a0eec6d30ac215ea0e7c5610ce23e1c41d41c58da615842dc85dd108e449c3d7863f039d062617a88e282c30634419877502c104aea4c87a68223214c8ce87b51129031ea0885d50e524872055ce3b15263a0a04ec40507fa09d4203833d025602ac6468c7b1646324439781bb0b520c6c17e9457013a51dc1c7811119161a14a8440ab82560cf41fe8407015634dc5c18d5f018e4a6c3d387ab0eda200ca149267205633741c782191aa1031e09580ab080e09e462a80cf01a2082c49940ab82560cf459a80cf01a209e420380ab189e16a472685e11e2e3b6c03e82351d5102ae19e80ab094209e4203872f28ba20d43f68793018e236c18d83b306864aaca3f8208818f02ac19e8b35019e03442d4831b28ba20d4438872f09421aac3838831233a1e4c72692ed0412064c118825a815704ac19e83fd018e034413c81c5080e2c445be8b5f0b520b3c284849b0e5e18040558b3f0ffe2dc434e811f035e04c40c48afd036e23e41b3831d16660d442578ed68313031c0e2812b080e09e45888b3504ea1a0c5a486e1041a12bc82a412b867a0ff459a80c7019e034413a8279038a12942d1812b093607742fd845d130a184442e8853031206ec0db8839100646741f6949d071e134c36482cf04ba078c26b8b05161a027c34e811f1272516418044d789a6135c577821915ed1b2624d85a304ea09e45758b0109af09d413c81c5169a12bc50941dd8936168c0ee8bff163a517418d8e4d0bc21b220eec49b03ba225c2fe8b0910ba214c6818839233a06240db949d04b62bcc269820d25322d12095c33d094a168c3968b3507fa034413a84d718f22d743d9918909420c6c66b885716d63b243b6831d02563b6c1658cac89af0cf425285a30e5a2cd406380cf01a209d413c81c508ba261442b879310e21dac5908c89063656dc26b879d1d92318c75481e3063a23045b2476b930a214c8ce885d1006215c22e80ab21ba499c94d838f09ae24ac10c8b6e89af21c43c987ed0eda168c250831b0ed639341d98209025608c4a3f44a5867a2cd41fe80cf01a209d413c85a7094a323c6998c511c9a1784a758f1710ba0f6c4018ee924ce0ea426b45e184823b6a26bcd33191e47341c78c5110ae214c3f6919d0766135c1c0820b115112962d385e10e6212d442e88531072200c8ce81e7164a2d840559267230e49041c78b4104322dca19ec3fd04ea1294456833d18e633fc68e8b550bc202ac39881bb0c3e48d44f2885d1162334a19ec407116a22b4252827507fa299c42b885d10a61edc43888391006467444f945d067a2c6c50a8b4a913f169467d8b5118de0c6cad0889524ce343c667838f04310cf625288ad14ce217441c85a5080e22d413c8275067a2cd41fe80cf01a2))) (q (q (ReplayFast.packedGroup 6 0x11342198dab00963802026c27f00da17840ce80b7089210dc31a8d831c46012e8f995ed009a012c39f40b7833a01b400180b71c62373401a80d303b902de00185e106fe00cc05b83a286ff09fc0ce837f000617846e88da51ad657248f991f5104a01446de87410afa37121bfc0030bc200d405b8db91b0e4d7c0278391085e01446ef822d054a38549c193d70af906762f0806d008e367c224819d006a363213fc0cf008e0e820eec3d31c3502de2b380b6833b17842b380470006368c6cf80b7816e5722069d5c50fe22182036c04700060f841e78da31b3216dcae287df108e011c6c680470006368c2f095cf1b25011e2f084a30ac201b4023802f2b8e0e2c33887d9105257240698e17079e388a069c06d008e178425185610ce2142c28480d3033a0f3c6d7821503ba38642928d3d09f61b220eec5610ce2077210ac50f0a12341c1fc8cf683bb0ea46bd91d31c190676017856107161f6441495c90fba1e3c6e6819d1bf5034e2f084a300da011c017856107161f743c793a30fb220a4ae480d3079e3732069c02f0ac20e2c33887d710921f6442280d303ba37d2069c2cb1be9011e03684a30bc2034c13f83cd07b2011c0778410808f1784251806d01a609fc1ec83cd1c36572441588671052212c368837f1b5e15c40238e1d1b8e386411f82150cd510466e38e1b1b5e572429093a286ff09fc069806d094617841bf8e170822202441395c907b2386a1bfc3cd04ff034c6ff806d0946000c2f0850f087e381436895c91052212c9b68de10c9609fc1bf83c51a59192eaf483c52bc510fe35f80d380da1784251850f065a1fdc41495c901a63814287850b087e13cc300c3f91a4d10fe28585091a7a13e46a386d31be10c8e6a191b315ad034e1ec850f065a1fdc41495c90e8a10447118dcd0a1e0cb43fd878f0ea600b411f93a322da4d1c6da82a502a2034a036c4a30bc2143c21f806d06461b9c70283cd1b9a192c70d432380da128c2f0860107b20c8c35fc3cf1bfd0c8e28785b7065a1f7c42383231be1192e19687fb0f1e158411f95cc8c03158428784430c020f3c70c91170da637e2300c2411bf115f6287850d291d01b699e843f00d9156e56e853da366354a21fc5e10946158428786d1089210cc226843f008e38041e68dc90a66385a21fc43f08921b442b0850f1c060f346e585331c31011e25185e10da2134c2b080830a1e011c2be853d1b4a0f342ad453d8a1e0f349dd853d266637142998e0c8afb000c6fe807f07c9011e36884d30ac2011c6d58dc30afa2cd4703457d83fa37549d78d76808f0f3428780471b4a156e6d78533847e445a023c50f0a1a15c49dd853b0a7a47ac92985331b8e373c19691170afa1fcc11682390e8636fc1cd8873008e36f2299c50f047e445c70e81fd1bae4ebc6bd44e980de143c28595bf0f5d128e00183a3a456361a03fc45f07de0e8c085807f0a52121a1bac72323cd04ee314860080070f6c00185e102760f8c6ca95c30ff61e3c35f8dc2800704ec2f08567000619c422483df00db48ac6c1400386ea04ec2ad806d07c617846c580030892128a001c00309470f7c6cf43a181a2359a001c50f0a16143428480030fa61f643a087df100e20a41de83bb082213a400285331b361b2c1cd83a11b2d000e2b3850f0a160e2c00183bd1b261fdc36a88290c950dd609d83db00da0f8c2f083f107be1b842b386e70ce236746cf84a31b4218b41ba81eb1b19128e28685090d420ebc25187d514591b9e22195de8dc3142c2848d951c06381421f95c30fee20a4275815d1be104ee2ad83db07a20f8c2f08d991bfe36bc09d83df1c3504ee2858509027611243e987d9100e20a420884eb1c2e0544364d5ed1af50e86999845f0a8a0e842a5455b87b60f441f185e10a1614243d0855b1bfe113c370455b8bc20f8c03683d107b61bb42ad87a10d921dac376855b0f421b2437347af8a161424ae047a18a1614246ca844f07be45346cf87d9105213ac0ad8d928ddb1e843768d951b3236842b6862d07be45346cf83758fa61f643ef882906ea192c6c786cb27a51bb63d0850b0a121bb46ff86e187be453470d86e10fb11e86227876b889a0f7c70246ed8dce159c33846e78a1614241ef95c32bba3812370c1592bb51b2622786708d7f06746f84671ab861fc4a194629a2e64d22036c3e300da1782290c78f105901b6124822d07be0f441ed85e900da14846ca8d931b22367c15d95708a4300b431486711c3637942908dfa8c5337846ff8df10a4318a42904671827611243e993710fbe0b24ae18df480db36346e18dbf1b8237342b3806d0ce11aae6b582011b0919c6224815d0d25192e285850909d118d6224844f1b6918a68a983748c2300bc300c563070d17869158d888bbb493c9388126825704ac43545cb8d06275a2dad3b90b0a44ba07cc03101f207821d6d0f3075a0ebc5de43ad9dc20eb47744593837220d441b876d0eb604b40c9924e8b1f1694344870711f9083e6428c6d163e128404e8aa9041e31dc053924f0eb21db440b879310e20084a538c6118fe16a418d893b0412081c35482cd03c624e462d420f990a31b410784a1163d083e2c78c6d190a320404e8aa9101e0e3c1078c610b5206f43978b1f095e0c6c44992d118fd163e2c783ff1905163e6368c850b2646bc04e8aa9063a) (ReplayFast.packedGroup 6 0x106c222839d136a1132063c00305ce13e41ef83cf09a60dfc0bd802f0cb61c2438286ff0a12031caf18d4707f6350c09d81570dba221c42c8df501a619c42ae86188277003c1bf817b005e36bc0698db8818f0b9c1ef83cf001e0dfc25184370a1e14240798b5d02f6111407b837f02ae128c1c182e709f20f7c1e784d30e121c1428483fd07f604ec0428ae1018e2b7a09dc4d30992003c0bd838106fe000c4d9832d0f0e26d43ef95c31c3e387409d8e0d08be12aa264c37f02f600bc001865b0e0a143c0c5819b0dfe371c6e8959f222e450c36e44a385ce0f7c1e7850908ae03cc5a8447182ae11146fc4457801e05ec1bf8daf1b72158caec42e782f60e04173850f07f614240948bd7071a003c22b446f8ae61ba42f18a4485cf0b9c094800f02f60e04287850907fa2f5c1c684579b52578a173c409078a04a4384818b03361bfc2848457071a0b9a22bc00f02f60e041bf8df507da36a42748dfa871b003c1bf815702ba36d2094c00f149e04a41fd815102f60e04001850b0a1a14241c683cf09f61414ae98d4d1aa6355c69e841b088a10e41ce8511089a38d4afa83ab08be3852226c37f02f600bc2ea843f1c3a385c09d95d6873b0dfc0bd802f1c560e7470c441b801e0dfc0bd802f1b5e36e41cec5d5087d0e3609483fd07f605ec1c087090a16062c0cd86ff0a120f941e2855b1a290a26007817b0702000c6dc95f5088a106c715833d0a22385412ac3ab1c69058e007817b1b72112c71841298a1614242878d31001e1a5a085c4451c31003e007817b070209541f280030216113422b864d23b204a41fe801305120fec384818b03361bfc284839d2bee058c173cbcd152246cc5f642558006115c3268255126d0a2632684fb028a0f942b990fd05cd04a612a844d0216003c077817b0702143c2848d291a6a0a2492983e519da1744094872517ad04a60c586ff02510a26284810b0a1e34a422680030e0a06440c586ff09f62f5c0b18989071a32b212ac00308ae19348ec844d0216003c0bd83810a1e142492f86bb09f20f942b986e90be2178c0a58013067e0954362869b0b060a24af68c35115233ea22bc00f089a05ec1c0800308ae4e6c26483e50e1e1c644974457889a003c8a0810b06fe05ec01787090e0a143c28484d307be13e427d816317b610cc49a8bd717e22f0c1fd8bed08ae10fc1a680c688af05ec1c18003089a003c8a093cd06e2385c70f8deb01b619142e9880d0f0214442cc8e1c82c7113427c84d3021603bc001865b0e121c1428781910316066c37f850908de058c3bc88890dba115a237c10b0e12143c0c5819b0dfe14242378ced07fa0fec6728ac3236633c2237c10b089a142427c87090a1e062c0cd86ff069e115e69a83fd07f6347c57091b31ac11136085850b0a1234542868d4d00064cb4007837f1a7a2ddc22b8497228e386471090ff0899115e23c850b0a12042c5bb850f1a6203bc0c5819703360ff42ee8adc889b37b4ae18419a23a036a1c6c2d72bed042e20283f901de143c285818b032e066c1c68b5b19f22b4c0858d26871b000c93e838d0211042e24b85dc801f003c0858003071b0b648d7410b8212000c395800f8a120e34287800f19ae34a4287850916ba03bc284850f1a66000c32d818b0dfe13bca71400f8216003c001915b08321e54968441982160e340078910871b042c001850b0a120fbc1c683c5265a4c1c66d438d80060e341e2932c871b0fbc1e7810b01de0e341e2847901de142c0c58197033614241fe8add0bba2dda1c6c0030cb6142c0c586ff0a1211bc2388717034e133469e8d550c0e2dda085c50b0a1a142408583c51a99003e00183cf279a0b5c87f850b0a1a14241c693250972003c20c83f907de4c1c6a6441980064abc1e5438d879e0e321cec2d702110e3600182d70212000c392932c82770dfc0bd802f075604ea0bdc37f02f6106400183cd07b60e341ce442f885e36e221bcdaf1b72085610a8da4886b37342748dc6885f38c42748e1e873b000c6b595ef042a35ea196ce19042a38aa06cc43501b10856287832d0fbe211c3fd87530e12062c0cd86ff0aca08fc44291b322d505ee21782151b560dfc0bd839d086e38121cec50f0a160e741fc84f319f10e760bd8509042a10bc6d5837f179a055c6f8417baba610bc287850b073a070c0bd814507f233e21cec42f0a16142468a8145038205ea173c2e7095e0e7210ac42f07b2060410a443fab861d3c9a3421586fe0f6410a843302b2055c6fd421587b20f341ed850f1b6a36e46d78433042a139c6d285650a6510de0ac84338a1e14245e383f9179910be2088419a45635da208d3bd00050e8e9a48d84874300748df438b8d9619f21c4c5850b62000a06dc64501b610621bfd22b1acd09fe1d7855d07110776288819d815a12ba05bc50b0a12112c01985631e9d012e3f187f52b89011e1d5862908ad000e023804b016e000c1ec8d9e8007011c05b819d1b16000c6d1804b0bc21134ade83cd1b31067605b8047033a366c0018da3009617841ec94151b3d06760258047000602dc6d185e10a1614246b383d9079a367c6cc86d12b8a1fdcaf6882902a213b205bc3dd009501b6a458e10809b57146ff404b80da011c00185e1009a36547048e05009656f41e98dfe809701346bb806d1c0a011c6ca827f0bc2)) (q (ReplayFast.packedGroup 6 0x3e0078007007a000c287850902ee004c12692a1118e10447008e0507e610a439c8d28801f0004003800987ba37f2002c4790002001c00180050c9a002401e91d9001e005c02386cf006e11ac6f94047800e000c32691d90026038c01e802926b2005ca4591210a56093438894d6806f001c001864d23b200f4000850f00f201dc25c86cf08d637146f48de306f2383200bc1c32241003e003803d002e003c0b89120802f001c00980e3007a000403980af0052578c02a843d00d9003e003803d001e05ac890400f800e000c32691d9002600f40008509035e0474235825929160a1c6e28e110122378c21e8df3045e30f2004c007019e35a40008dad006e001a002c001000e00146d68063006e35a4002c00f008e018c00280350002001c0048d851af2161400b82691af6034c1f18d86802f005c0254009800247cc02880091c1d012e009803d0032016402a8631045a012c39081048097016400c803d02d605c42f340098026001c01e91510002001c287850b0a1a0f4c0f587d30fbe201c209800901aa0ef401480511c19011e6b58001000e032c2078dc4801f48ac1d780070006142c2868d7d085635ac49f87d3100e104c06d80d51ade0b5c9fa4005800e10ac21e83e11c45000607d8007000201343f987430afa031c6ea4001800e0f4c1f08047009600043f187f5000a0ea471595c51c3100163a087d3001e001470c400f8fc61fd4287850b2b9614bc1dd40059c3e386c2b1843d0709000600383d30096143c285850d0afa003c1d4839507260014000852d070e1f4c3ef83bd1af6013c6eb4063819e001a025c0630006012c28886cb008e001c285850907c201fc0bd8e31285a021c6ef8db90afa112c28a87e480ff001c1f080630006012c28886cb027601fc06c857d0fc61fd4ae28d7b1c36021c05b8dae81b335b46ed8087016e369a031c003009615bc07d804d0fe61d0c2be85871ba9012e094800700960f8c07d8162809704ec07d80631bfe012c06c4063800e04a40c8813b07563874ae287f30e8615f4031419183220eac6c2419181f635da0c5c01d095d05ee0238d8682c70954704404d800e0f8c1e9804d1c1104a609480fb000e000c1f183d31c1237fcae287f30e8615f49a48dd5285a381a094c1290fc61d043fa87d32702011c6e895c52702371c09dc3d3000d04a6003850f0a1a0e54022915d0a1e14341c98579000616c41d1410b847a272a07fc3e1000d03ee1ee800681b315f46ea8007018f013c6bb4087800e0344339407fa85a000a031c04f1bb9011e1f18006801f001c6bf804f1bb1001e03183cf018e5034085806306fe05ec2858509008e001c007815909d6209441488070fb2036441d83d100c6385403f8e24801f003c6d681291ad1001e1bf817b08f2018c00780030276001c6db83d11b7220ec14487d2800f0dfc0bd802f0e121c14287850b0322062c0cb819b0a1a14240ac84eb104a20b441491270e821d9c3a987d90afa20ec0f594330a5e14b41cd8005000e4a2c04380ff01f603043ac87550eae1db48ce87bf0f3e566c12e82ab057a0cbc10e8242808f042c031800f02f60dfc6da8d83025238440238e2f05ce1d041e887d3107638c2094c0c70a4e018c00183ef00a240ec8b888bf0d9a579c35d8678821705ec094844b021638a421c8e23042a38440b1813b1c5d058e0bd81290896042c71484391c46085470880030c9a0dfc2b785110cfe10ec152816305ce1fa43c7916d1b990b9e001857d285a376a094c10b001e05ec0018db51b6610c46d882151b5a04ec6db8129104a0a263a0857d285a369a10ac07f00c504ee0bd855d06fe00bc1d58629070d04a6001800f02f636d41c0850b0a12144436584ed071a36a2085c00f027605ea031c00f02f604a4031810b0277111421e8db482170dfc094810b2b861f7c3e9800f02f607ac21a8da48217018c23c8129001e05ec1bf850b0a12386c6d7810b02b213ac41487d903d6371a031c129001e0dfc0bd80030a1614240318e1b1b5e056422584eb10521f642ab883b1c3a0a2470f40638252003c1bf817b005e000cae187f7105204ec03180d3085e0854144c62d087626d210ac17b06fe19c42ae800f1c5e1ebc6db4063818e14a41bf81292b861f7c3e9800f02f6000c10a8db5086236c41448db70aba57646b483ab00c636b2144c12902f60e041448002842b04a40bd83810006112c21c8e23042a38bc144c51108760f9210ac0c70a5204a40bd80030aba3ee46c183ab1c22018e22f93ab07e6018a09dc00f02f60dfc7148db308961eba094c0c709e604a4063850f0a161802094c1290275042e007817b021636ba09dc0c70a1e142c1fc850117a904a60638525001e05ec1bf8003025236bc6d995c308561f7c6d883f907be1f4c32684251b724f749c380191b6e44ac6d6412982f611c41bf40c7818e142c2848d150a1e34c41fe8add0316066c38486ff07f614f2063c7090a1e062c0cd86ff0a12031c69483fd07f60c8c68340c785ce0f7c1e7800f06fe031c6d78db9042a115a063c129018e05ec1bf8157087237da094c0c705ce13e41ef83cf02520dfc0bd802f0a1e14342848be317ae10cc5ed8bf105120fec5f685d5083610fc21c8e16818f0b9c27c83df079e04a40bd80030a1e1434284840b018e2f8c5eb843317b62fc414483fb17da) (ReplayFast.packedGroup 6 0x1394147808502c902de15a8eb0816319f42784091974a349202bc0cf0136033401e83e3012205dc34f8b3502e205ac10c815127f602dc05888a300ae5492066c177012205c40b5809b281a0f4c1f18151007a4fec10c803d081202c4451912f090e0752062c6810b7902c6247891b1e1a39f47848eb51d4e086c76b4091895612bc04d817702d605c401e93fb01624a844639359018a07544d780cd08ca06b400e873d07a61fac3898090819b41fc06e40b18136024c009816b02e200f412c895d035e033405886da84eb121497d91fb04e90e161c2827080bb017412743a3807219f21d0c73723190ace45295b5057606120e2c2b303890e7620385ae84df2efc1374389862626c20acc08302b10a1e215828680ff169403f4189834e062209bc5c5026d0326064917481cf039c1c440398072010a1cdc0352a9d006e0e0801a84df09bc4b1439588c21942069c0d31cf90e4e0d6846285270a4c567438d93fa0b7a1c4c46b11b2565a1c2c26304521ae4304438383821cdc22d416189c653040b0851c86ff55e450143798cfa02e43d44377a2761aa219fc357036e13942ea85370e0645da199c72d14c90cb62d486a8819701dc01f40ab819602ac11f823b1db90c9e2bb93048257079409542c185820aec1f6432387c60f84379430395462c546188c570d86316217bcfb721c2403ca3f90a8827704ec9728e74845f24f479f8f27045e3d4217ac49d0b2652220b1d44d02c50bce292825c85db12bc12e42e795ea310a168d3d106d60da417a82f705de0b441be840311aa12bc48d42d184be0c9c451415981de134c0ac87c283ab004c8f8807702d605c40ea80291146098431142cf87da417416082ab1fc10af64d082ad855a268c80e42ad847a2a3a150c08f15750a4e6928d1d17a24924690417b8dca05ea148c30712ae16cc183863712ad0a2665f8ed4850f0ea420a921f127d03c62df91ef00f64f7c131890880fb01f407842858212064213fc67d298e2002134c99b2b3109769158ec483f707ec8fc8a0c84ab14d4168424da4562862124c2f30811090e31e8e70846700d446f4033806600c473a4227a976087608483ec843303242a042158b52399a075c0eb29a907ae0798b3680070a9400182c483a70b1c1648800837f00c411e82c726c906961198a36816702cc291419b89861ba4366846e832f0a449bd4191a45639620bdc6e90c1105be0e083c682c7042440041498cd22002023c047100905060f2886b0e0e0bb209dc02f006a38ea094c129144a0ab2094ce712856394a03ec12902762bc2011c31b0d1a435408981e52935002601181410c66074c2e2807d04920a0412f8263235e1cdc0a493b90bd6144c30486b704fa17fc00441498c6615b42d583d10b690506124807d0c661714244828104be2282011c24900fa18cc2e283f10be61cdc50c91d5033e455411491d70d7a008c1f1836d034246bc19986bd0c6617140e986eb0ae6193c1e885c31166069423783030b0603b487f89cd095246fc25f8fc7128504ee07980f71655048e09191db1dc61114780412981e603d45d641239cba398c2158e608217545425a4105981232a42ea8ca481ff19bc5b340fb8da608642eb40f9863a260206dc0190dbd0366315860881ab3bac1d78f1681a72c2c73a40d187c21c6a065ce4f1c7608f472140c7811a55aa003c007152d02de201848e815f2a8454b80071539024623b83f308d1023e54a8c1117f206f424d928f16cd021e07683c880ff06f4397849f06364ecc97692ab0e16064c0c6812280f30b5446080e880c745842d6405988ca2822021c0430cee016432782a1027e4f340e093c280b325b402c90ff1936010c33b853b0c9e0da4178868310fa141437140598d7a326c02186770a7625b418f91ad0e8e0bc443e816e8087193c33f82d512d900e637583e3030200e494c93cc8073016437286e900c618242f886eb07c606042b981bf008600e2036d22b03fd00e601c836c80b31b9403185f10a920a0437286e900c618242b985f10a92052437583e320fa43f402c82670cea4a540e0831f06d9018e03186eb07c641f40c086330c921c7400985f111d6170c87f92e100da47244fc406d8dd60f8c83e80130c921b94237871d07ee00749dc80638dd60f8c83e818100c6192438e80130ae61b942e8801d037e01f42f8817f0282178c23785c3067e09c41bb93bd095a163406883ad1105018e00985730bc60cfc1d0405984a2023c14240558aca035c07c400180020b3a028c001044d0136000829280970004995404780021d2a01bc0010e19005e000883e801f062c33e4009895a16ba003d2f914d500167728f090896398a001c103057100060078389000a000c28585090012000400b8d7f1ad603fc3ca8d831ad2112c0f587d9105213ac0ad8d748003000400380371ae2453c6f740378d5600dc000804704023712023d14f000d00de00080071c26453c6c24005800a005c59a8d84800b005c0028009088a00cc003827f0fba1e3c6b583e31b0e042c6ba4017800e453c007c001245635e2004c001000e002407d8007229e35da002c007000600140078a1d1b55003e002800f000e05c400b8002801f0014003800f01261f82007c003001e005e9de8003000e00f489080371c020b5c00b4037800e00f495087f91c02005e6f384190099)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc0e2430f861e282a0acc761049e05621a7c02f0702020c055834f02ca093caf088a50bb216dc1e78ed2869f020c055802f07020f3c1fd8ed300b616dc45285d884f348ac76d426f80ae47c210fc9c3081107665ac88a483571f04061415f84be186c10f4147a456557a031c06310c104ce16c80ce821b45ec0a3878b0a6a1cd2026c131021a0132098c131015a348a098cd211a2e09e456686cb0e4e09cc8d78b53149a31c418381b90262334418e8ca50cc6262c68880210cfa265c26d933d1e2904c60dc811303ca4c2c3dd8771296604b2086c5b304f2020c13991af0e7a071c27983f9015a348c033801f01e21c6c3be86590c36040e0c481ab035d01360e3873d02060134098813319ce1b1c9d391af048e09bc2d981d8809b0d7c13c8acd014a008408181b5009a329407b815e809b09e456681b52bf234845a98cd1093203cc0264103838e1cf48d78273003e0434691834f19ce4e9c91595f70b66091c08184d086bf09cc63843478f5620e45b342cf9432101c46291e68463390474e82311ce109b6167826d03220b1c1588fde865f0b749de82da8633007c00443138ad20eaa174d22b05d20c4a0a3c23d0da6051a189cee52aee3bb2174c35f14690b9e01791c485af247c1df42cb895e11ca14ec4af07590a5601c82d70cf90a3e02b91ae8503010425c422787ce26b210fc077048e27dc5b1836b0c110856177836906d6195a0a4c28f1c8103d607a814884230e6c0f0420d814a0794aa341d180ae43c20cdc2631289060e0c1819b10020b24729419b858e0b2c742418387da3b7c1668e7282f748ac1398a1882a7246c9f88840828f15944a94137806a4d2a066c0a70bf6465492e403380663dda025d2a90c5d011e18e838c804b11e4a064021804232dc6a48317004a054c5ee8b6911ca04240a3801f044e0d1c6779077167a48ac10a8d08804b054c5ee8021196e352c1aa822716d100865b482a502a62f7404e8ad90096011c0108085143e52cc2d9899910e9008604e80251a922b640108273041e02940f284c08097009409b8d4b1a92054c5ee8d43019a196c1c4402182a62f740b2809d004a352456c91a70eb21db40108d08808f027456c8d49004a0c4409b8d4b0e4e054c5ee81b508f2266489f4025826e352c6a4815317ba027456c8a2f19b22da418e806119de0d3c09986b3008e34e48ad8283065e1f1441c8025235e350a023c13306c60c6c39381b50d160454246923b273e3e4c4c580470ed216a42ce85a10cba028c05387bf00960ee42dd8cc8826f2da409b8cd91a924be40568d42826f0c7409b415382a6352c0bd87271a9105ee0bd8d4316d2342404e8ad9030632dcafc8d4919b2266489e4183813a2b640bd8d4316d206e415283f91a5645943ac88711a920c640a98d49296616044cc86a882f735240a98d4b1a12027456c8b69063606520a9cd09013a2b6400e8d431a921cbc4b6830705ea2da2066c2a516d2352404e8ad9145e28c46a19475019a0094677883500c21db466c921b0626087c1418182829706f40f385f5116d051e08488e5032104de0a3827302ca2da404e8ad912da57e403091d517ba350c677819f034204dc042834b052a052c69f92471a91052e39b809d15b2004c35d860d24ae34ac0538a5b09a646b417486f0828f083c4b695f900c24754ab9814717ba350c677819f15b20594106834b010a49a45db8d2b24ae34fa0a3c273041e2da44b68bdd036609e48d78ad91a8602946a485c11a1104de0988133295a33ba078c24f0501039e3bd809e81cb533c40040cf80ae12ca00fc01f015a18cc50383c3003e18cc2f488d709561cf40e3854b2ace16cc04e806701ca0f7c1f183db07f20f4418f907f023e0a04078814b050209440e385b300ce4c1c09b841f119e051ca6780cf01ce22ec480414b80b6525c180894102c504dea36842705cd040e1778656803f007c3199377013a17a4140813706d60da4128826504ce03941f1840902060f440a9866d0d3a05ec033893301cf019c46d8abf0aa9007e2f4809d0c660da41b5828101ca0f44204912f141e007c5d9838501e1007e04e863307c60f7c14083db0812283c38a85c50c1e02d41e8912f06d20dac072937700260fc49e9819b0296074414e898d003e01ec2a285ed0af6039c10891bf000626648648cb282f705ec4734385a0fe12b2003c007154107462f5819b03a211544c6838484ff1b2c13f43f787fe530a047cabb011e30221e4d3d1220a496c4be914682c70b9c0b143c7aabe08f474b43bd87a60fda06ec1c101b9059e273808502cd03360da899123320332011c0230173027456840239a3e008c03f8d228047347c24f831b04ba02e4033827b04ee30c463a802319aa0c7465481d71cf90eee35491fb111d0eae2b2956c87530a944f1429d80260a721bcc58524050a3e71d82011c99092e07092e6843713dc06741659622027454f8c5502ca313c0dd945d106e1d6c18d824a82cb059439e801d0436027454f421b987e315c62a86610e4e30b424b81b903aa307c21688db06f1075618989ce82cb027c0b28c5703aa304c1aa822683ab07548d7816518ae027c18e8c1f18aa542c61f41d583aa313a0b2c16503ab315404f849f187e03cc2a688350eda24ea0b2c0ad189d03768e58057078d033e8d781c1028a1c9402b817c819b) (ReplayFast.packedGroup 6 0x2cd434c955e81f3022c1528e73166a09e406782011d75022e59a8038806f0f6476740178ab208e404185d10416184c2d3859b013a005c078824f04a2256c89140178c2a35cc07c86430c2e190401b87ad0c8a3b542ca82391ce6005c0fe82a5056a022c1f683291d9d03e631d809d0c26165404185d104163ac44ab955f002e03c417782a504ca1dba06dc37123a21842062c5b904f23b3c2ae802f26f6176442381d9114a1f7c769939100b5022e2ac85a70c2a1844173886b0a0500e673989572abe007c76e80170072022c128825f1d3e16e442d8e4307ba288c01a8ece8117007c76e803904f239cc2af93d10116390c8b68789109245ac76983cd114a256205bc36906bd025600f804d01e1022e9e88067003e3b7401c83dd12b1019e76883dd03f100e600f80ab02be248a00bc2790b4a2aec4ab827912aa557c739855f03fa184c2d3801f1dba185430b859b0b4a00e40458819013a007c76e86130116019c74f85b91ae6072404e8273063a2a844bc8c21162602f408987590eaa1db43db8017024a1e0c018957a8073027400f8edd1ce6022c0338e431d3e16e440c81c927a23b4410a836b1d622aec18e81f112a2011435780950f0e4e0c01c409586e61d043c28399072e190404a876318cd022e0268aba80cf020c2e88e9f01e2094442d404d84be186c18e836906d6182c9188102809748ac0258edf0f2a0c9c05b83ec80970a9491582cd056e0fb41258eb080730f74767400784f6001c0ef8a19003746bc257400784f618cc13b8005000e1d8400d82990096089200dc007000a18cc27f804c800f101c0338007063e006c13b800501ea53bc045801d001e00e46a782a0811753bc04f8109289a38e499e8e6280ab29ac5808b13160a2c2458781e5068e489a003c633003618dc20382d9063a0b541528277060e196c00281df29de03140038b130b52399c7408f171d6e392c02a400784ee001c06d8c0517f616a41bb8ca6800f101c55080070b522a74045827881b706e405280c10eb21db44388ca7065a3082062d4ef02622c1c54c8bfd185e306400e81b903ca039c36c401b8c6e031407c82e1024603e431981ed20ee09dc13d86ef12321ccc14580c505be194c002840706d20c74023801b0ec2481c08c899529860ffc62280da824718cc09140f98c661bd499e8133018a09ec13b863320ee4a9c377839d06d20c7c07c81db0c661bbc203891929ea001439987611816000c15c887f0dbe0fdc62241338c662882062c633018a048e99e86f4818b09ec13b863320ee001439984070c56048c084841d27c2110400e82230189048e13d82770c6641dc0028733080e1bd437782cf06ea24641b4831d0ec2100c35680db02da238ca9240db90ca5492062c27b04ee18cc50c831f0ec203e4062400587c20012024c0c91431001631986f5080e019c06d8005024609dc319840712d21af4201804904f62bec0088a1903e22dec4bd40db83be0f740028637063e1ccc1fd82770c6604cc29c954b12d2100c35e80f5053a0e9406d894c8267001439986332a9623da002c67727d609dc3198407015a0a6402584af26ae001413d85ae800b123c257840700ce18cc183831d05b2246c13d8131000a22e2091c2770e66101c00986330806024c04c809b00722cd4aa5804b255246341fd896d03821b341ee813303be05f482c837b027e062c18e84af0cee2584247815305fa048c241418b83be07043198407063e0c0407a894d05a2259c047414f858e0ac4737408b8c66184c25085a913de3c5c726852501163c4207ac403013a03d413d8307095e16ba07ac27b01ea02744628131029e12bc8a3873b04ee18ac07c853f144e03b20a7c067095a46fc0a740239a4a008c5ab414f82723b5a098c131185504e631989db1e1903d613d814f013a2d4468e8acb179a06d407a87590eda48ec687869d00ce1cec615808503160c7413b862b027218220c5c09d15962d445e695ff194604941a8818d0c4904e63198e4107d204e20a7c14f17a2027454681bd02c22bc20a7c27b029d058612b945c829f027403386330262053c53a8acf28ba127c39788350eda02744df8fbd15622b2418e89391d9625dc240414f891e04c404281b701fe2d540b08d0a8263027454c86ad160e30bc397848a81eb45941fd8cfa809b12bc4e940438086348418d8b528087010c8d78d210042010c68d849105d9010e0268d23015a34845a98d1b00860c7497c8cd0809b2d4c0218021009a346c24981bb296a20d43b6831d1a424354668404d809a11e45a980430042027418e8d21159a3344393866103720752026cb531fea053a021c04d179e008400f80430316348c5a98ca50cfa03d402b8669095e49f409882a71859010e0218021194a2d4c0268bcf003e027410e935923e64b5c691866929663c3a10ec02128e23482021c04d179e0874652801f0cfa010c9708ce7068a0e0c0b2421d96a60274033804d179e19f400e94651dad0136652821d06a205941c2804d095d0e16652821d06a2059401080f702a20e145248b53149a52cc7314385994a08749df941d29662d4a10ec021194a03dc0a8821c82cf4b8401c86f4829f2f3c0268021179e30b41ab81b3080a0fe45668cfd014e053c3bb816686c7007cab5435f863a238a11bc1e90a0e3a4a00bc1130d1e005c32182ea838b)) (q (ReplayFast.packedGroup 6 0x1f743a9802f002e4fa474e4013870203ac08e8ec71ce20a8c00b823d0dae004c031877f1d3a184c2bf8038802703dc7388017047a00f408e8ec70702112421e843100263b3412e8ec3166a0d0c071818501364494937411d87020f84075c0eb1ce103de1c08e7101ee08f400b40f79ce203dc075c0eb007103de7388ebd03220f84763844b02a24dc2009cebd023a2cd4ab580f7089610f4218819104ba3b0c01e8a010c9a08bc0b892a10d9e004a0a8c2c7002d047675e8ecd134e113c224819129163b1a07bc3e11d8d03ae72080eb0c2616cc11f8ebd005e158c4f3838724de1f7415287530f9a005c1648627058e3b34757819101c22dec19080f7268e0d7476086d7079e3b1a07bc2a5277d03ae2e88e41122a3af473880eb1d3a00bcaf0801701ee176c8b386cb1d9a2cd40c2892124dd03de75e884d109e1f6c3c7938122f627c40c281dd1d9903ae0178563023a28cc0d28151054a03dc142401381d61f04009432d8e4e169419687070e06528c352432d8e4e188442b885510e22144196434f8e3e005a0a0c7590eaa1edc8ce81408327168c39684a10326217c43c95a3169d064e3af8773249e064cacd42758e5e09d2154c19725ad0a7e0cb87a4853707dc8d64243a4563c6a0b3c19702cd08be0d0839283f718ccab341f786ea00520f9c3a1032f007400a417b845a243a08ec239032d016602c860882370aa412140d98c720362083c85d0d1100562578b352456046c00a811f023a06b4319836303ee16442c58106802b046c0bd95b108ea1a5400a835082f748ac00f817b1432007c2f285ef079105ee1bc83708237046c00f922b094e286208dd22b0bde129c8df8633003e07ea00cc11b07f212bc00c411b869e00642938529003e0db2004c009045d00669bb8019003e0dd4915888d1419006608d801f0032417a08dc01f24560d7c00f922b166a15cc00c863311da19ec4e48273023607ccab5401986ee0dcc00c829f28f60a6c2a2863302f611742a5437786e6006414f8545003e48ac901956a82f70f7c4c6401986ee00641b981f1003e05ea1bbc01f24564ddcab54375803e46ba1b9c8d706a24ddc1b885ef0bca48ac00f83c911aa28321b8c01f11410d7e2f88a1886a3007c126434f8c660ac21a3ca3f2b310d1665d8021175e32d49248290867b3e2c0c787b88297052c597432d8df2471a13fc109059a09fa143c25325f20a1a193c3170b4a1a24383897284670c7413981f0813b2344469403384660e6c0194095813a0252057c09d015d015604e805484df0274137421f813a087a149c09d0525023e04e808e81e30274078430b813a2272065c09d01950c0e04e8302849302741244107813a041a009c01312b900fe04e803e860302743d842fd813a297a176c09d1195004604e801085cf027452042d1813a13d2034c09d00d10b3e04e8afa859b027444840158026005215bc09d06150ad604e864684fb004c13e425980260962158c09d08110a8604e8a78853b02745404291813a2aca145c09d15790a2604e8ab0850f02745574257813a2ad2129c09d156d089e04e8a6e8053004c0144225813a2a52111c09d14d5087604e8aa083fb027453941f9813a2a220edc09d1549076604e8aac83ab027453b41c9813a2a120c6c09d14e9062e04e8a9883130274562417d813a2a9a0b6c09d1571056604e8ace82a70274536413f813a29fa099c09d14f5049604e8a70824702745414119813a2b02081c09d15cd03e604e8a68818b027457140bb813a2b92045c09d14f9019e23c853f237d012ea0585c9122d011687c940880732cd4ab5403785aa500200bc0171d9e00d41ed8edc806b00d472180371db22cd42e88e7312ae557c01c804507da056415a825f042a3ac2022c0171d9e39cc1e68ed3006e3b6401a8e43166a255c01c804b1dae0a94aaf85d1015616dc1948ed508524dac3fb87df0e8a211c20b88811d624f2c76f4037806e005e7398035002e02ac18c8932802f0e0401a8e43166a255caaf8039003e0a9476e80671db2005c0628e9f07ca578412f8ed103b22cd41c080351c86007c76e80c51d3e00bc13c855d070e1f4c3eb87411092094c2ed8edf0d9627248c881f3008a0bbc1138822802f2cd44ab801f1dba00e4aaf80351c8609e400b8e9f2bc2097c768861b06d208540c48eb1056e0ad476f83ed0f2a3b5c23a82870511019e01a8e43166a255c00f8edd0072557c01782790aba019c30b80170b4e3a7c1c3825f0fa61f743eb87df0ea6212410a8eb1079e0adc15a8ed300de4d1c9c793ed01760f02033c01f069d00d61f18edd1ce62cd4045822d048e3a7c1f083dd1db23b3c01a81031dbe019c1f68291089650d475d8063054a0ad4aaf86cb094a3ac2033ce7307c63b7404582471d3e0f8476c83dd1d9e040c76f83d31da62cd407c843d08623b5c76a932d01c60cf42588067096d03e673983e31dba022c1238e9f07c23b641ee8ecf02063b7c01a822d26e203e40314103806a1b44224806281f30a941c5408b81f2027408c80111ce6040c045411981160a9408c8123019e2862091ce7301160a941f682cd056a3b7c1d18eb0823302641f0808b054a39cc08c83ed05820dec82c82cd056a3aec76f8eb10c9e0da42e5410387da0b0416682b51d763b7c0818eb08233022c15280cf1d7644a400782a88207) (ReplayFast.packedGroup 6 0x46940428137092220dc42c8035000a0c542d28a670d121a8c2fc85f70cc2197c33288e111ba45ba04cc137092206dc01a84e3234a20dc42c8005044a253c4a585a514ce1a2435185f90bee19843014085826e12440db803509c6469441b8859106a21c42c74005800a00d609b816d157606940de831502c100164468abb026e00d411381bb050e12bc00292d1071e467c1444005806a001455d8137044e517441a876d0376095c08a923b024e081416640359576021409b803501fd00160428005026e08b4082828b0e622cdc9368035848248ac01a4085810a134c09b801501321bd432d814504ee0a2432d8abb026e1a8c2488904828b2aec2d1849b0c3a215c42e887110721aa4a5083070362475204cc005026e0a2c05c8abb0b46126c4f64085826e021413b909a810b04dc55d8253026e2aec2d29548800b04dc36580050512089c2ea873103ce20dc42c94ea800b175409b81bd000a134c16b909b0b4e533a002c0850baa001409b8731002a02640c080ef028a052c91c823b2031052e09b814b1941051609b80151ed232849368b2e813302142ea8137037a020c8878cb9194102161188005002a051427d83c524c6021404c92a1038205e2042c4fb028a06540c04005826e02145dc81eb09c200120f5cbb90baa426c2d38bac810b04dc042924903d6330426c910e83d70be409b9249010a1cc41e282f7193a494c269833d03d6001217bc13724920d2c17b869085f304dc92480850e6232c405387b905ef138c65d425389220a420cac4cb06520f9209bd22b05ee08b465181950b4e094c00a8273166a317413c85fd026e055604180a50bfa3c5c0788e81041645b48d5878b0f5646743e5875d10a6030488a815506c104de0ca8ca30b4e005478b822d04a602f4726875d07a60f7442e8e811dfe3ba488a813685ef328c0ca85a7002a304459a827924563c5c11e8e8085eb09cc0ed42f384a2023a153c661054d0bb63cc8610857f07242ea822e850302e42ea8042812302e42d48090817302e468f83f9050102e605c80431a4a01fc5ab428185023492159c22d011d00160028344812b001404a4043800a010a10fc005043d0a4e00282928043001401040f1800a03c2048c0050121059600281648563001418140b3800a02ca124c005049104160028104854700144cf429d800a2662142c00511b50a0600282ec84f700141bf4277800a26e212ec005076d08fe00294b284630014158422f800a0a720ffc0051691077e0028cf283bb001459141bf800a2e0a0b6c00502d906960028b32832b00146614185800a2dc20b8c005167d05760028afc82a3001464840c5800a031205dc005017504ee0028cca827300145d44131800a2de2095c00518c904a60028d58823b00146af40f7800a337207ac00517e503ae0028b8481b3001466f40af800a324a04ec0051ac9023e002837c80cb0c8499f405583d2141c17b4047800a46fc256897513b1007605280a12861001600284032456007201dc8d5095e226a003c0eb1d2d001601d83070806001c13d8277000a0fec05786ad02621f1c04e805480770c7413d803b000b0014319922b015500ee01d8637080648ac3568bba8077023c3158639008e1b341fd805b01ee03d431b803b00ca48ac95689670f2a0eb2032c26d277a047201dc62b0c72011c36683fb00b603dc07a863705de0bec17c80d907ea00ec95682b280770014319806526e600ec8a5887a823b4ebc159404787f6016c023922b07b203dc07a8637124a0eb2023c3fb00b603dc07a862b0c7218dc002863302520bbc17d82f901b204ac08e83e5008e171c032937322960f2a095c6530c661bd42018005057e0ea419a917d049e1d84a048a5682530fec02d80f701ea18dc201808f05724ebc2578a8a811f0fec02d811d011d011e00286330c2604eca3688a5008e56d445588cd111645ea047c0f701ea18dc201827704f648ac023808e823b100c0028633007609dc13d80ab011d046e33182a681ef0c7c9158309001103ae36980d59d0a1ef478c409d832a0bd46038c230df61bf4089812a808f0014319890c800b077c002402f920e011a002c6370009008e04e8270800b0fec20183dd01d6005c00283ad00b609ec06988ef0c660352002c3e1080603ac0178307000a18cc011871b02be09ec40c813081ab08f406a813881d7100c25740e3942e56d2031c605119900be201801d84f607fa009d22b0013002475e801307b63b2a009ce710ba2002475e89dd003a39040168013002e00bc0c8828107b20f347578ec71d820abc9b2402f80123af4017801700123af40df83cd1d8100be1ec8ec68027004c0948ecd003a390401685d113ba002475e83d9079a277c9a58ec08027002475e80411d9a15c400980171d92007472085d113ba4f3c3c4884900123af42b286d3079a44dc760401d80120f7475e4013854a44a408d400980263b2c1ef801d1d9a004c7658ec70892018c15283e31ce200249b8401d80263b2c1f180631ce20a9459a8ec900263b2c00a801d005e3b1c071926f1d1608b44bb823081c70ebc179402f805e004c765857308624d04761401d9c8239c40098ecb002a00741ef8ec7002e057411d85f1013d018e00980191d9500be0178ec700260f7c765402f805e004c1f18eca805f004c7658319166a3b242ae8e412866))) (q (q (ReplayFast.packedGroup 6 0x216441887bf09b204d40918491004a07f435a834b280a0cc411c8a66804b008409f822f000203e419f81c90e62002c0458ce310661dd426c8135060211ec0028123092220d4438801520ee018432d812506220d9a010c0ad03920afc1178729000203e41ab800b0116137c96a888710b2299c091400b800203e411780210446002c05681c9057e0d5c1fc81d50bf6048ca08885510a21164150400b8016000407c813f0042088c117833f039100861398153004e04fc0108005045e048cafc833302220492010c00b0392009c09f827302a6000407c8355045e048c19985a50cc60c5c42b802110e2134c01286a8804f08bc00581c904e6054c00080f9252220dc42c88970319002e35d84f905350006013813f00020014091800b054100d61178273112e054a013c0ad00020a8400281c90246198c013822f031a12542d189eb044646bc139830716d6054a013c0ad03921ac410d808a800300a40e4822f02461cb4013857504e6022c0a982a10d62136c2d285fd006a1404afc91af281a04941838479000100d6117813f0922042a013c02904460afc0e48123045e169401391af027e048c11782a109221384aa44027844600a40e48123003e009c02b82d9054e0a82013c01f024600a411182bf039200d409381fd069a009c84c403582460c74092868d060e08bc0148223057e196c2a3402983820aa4282819707060a7c4b687370cee0b640b392a9246e0604ac9827d011e012c04981ef0051009e33082a08017199c248800b006a0214013840b0846021c058805f030a566441a887101fd017e3338035010a009c205800b0846021c02f40b180be04ca043c2a5055608140584027810a12443978087004e06f408795990a3e145c26a8130804f00d40998087010a1464254800b01de12443978667054a0c5c97d887710360bfc04581170cfa13ec0134087906a21c404380350cce061418b9210810f021401a800b092214643338115095203bc152896d0cfa23cc1ec8026810b00d4042866705a22bdc18b9448806b021424885190cce021c06d80f902ba566441a8871006a041457740db8a32002c07780ed010e036c34282cb034e06840bc40db840a124439786670d4e21dc41c811709aa146a043c0ed010e036c0b384fd25c1036e0768087081607cc09b81bd01b604c40ff84d529b62084447413789221cbc0fe808b027a135435a8f8d0979036e10284910e5e199c0de86a32b32135c2cf8597106a20c441b881110e2207c42c86a7022e1c04383868709aa12f425d861f08a2536c0c785b711d2036c3dc408781da02142488667054a03e40ae9599106a21c401a8aef010e45248ad8115860e03fe2d286a8810f146400a829920ee13e404340ed810a12443338137021e20cc41b885110b203b457f815d05c6027c139826915d503b633385190922002c152867d022a04dc087883510e200d407f811f0d3a03bc257847504620fbc09d84fb01da20ba09dc0ef054a28144174137801603bc0428491039203e44c181fd024f05bc1f08746822b124439785190cce041407f830d06ce21dc41c810f0392138428d410f892206f4acc84dd01d503fe248812502e22d0c270824501fd002e1528667022a19f440081090a3200542488127045e072400584a9026643942ea82230aea022c21081688017045409381c9021e0a94333867d10020424248872f026e049415b800b0d1a0d9c86f81fd10da061c3da82eb05060c7c02241378a32146c41a881108a6102c08241278cce124408781bd111e20d44388035026e05c44088453081614640828137037a043c3338127030903fe582826901fd04de0878137037a223c41a883710b221c419341378cce124408781bd111e20d44088453081621c401a81150a322d0c0828b75024f0c5c13a410f8cce045424884e10392043c0754115810a1244333811509aa045c0ae810f01f1045e0f9808b021e04c208ac2a50cce1244042872f0a3620dc41a881108a6102c438803510b2146408a82050d4e4bec383897f020a1a240c2411588160424577810509522bdc7db840d09f22be2082c4af228d021613d808481ff09cc58c40858cce124427181b7062e0eea01ac30d06cd0086331832c800b00140108116800b03fc00280ad0cfa2aec01a8085235e0c1c5268277166a3c6433094cf03262cda042c105000a02b433e8019010a533c1408242810b00140568019020a03fc33e8abb0b46021459b825d299a2cd4876408581fe2aec0428034820b03fc55d8035160630244f0819281ff0014056813b298e19f49158b3504ee3c62010cabb006a327c01080858636064a01ac035157605b400280ad05161694269940d235e11e459a830704f21b5c36a951114cd00d655d816d0512168c00291af166a007c056828b052219f424a82350a4a1e5a002c08505220014042820f026e06f401a928f111a5662002c273010a00146054085800a021409b8225006a2aec03f8b02810b09cc04281db162e04dc01a807f1575026604d81c125a646d447a804104e60f5c1274085810a001409b809909a6135407f8105013e07cc607410585361aec1c18bb081ff04dc04c84e1010a00145dc8c170aea195204cc035157604dc248949d106e216419940859576026409b81b7006a138c8d2883710b2021419982f4810b04dc0db803509c6) (ReplayFast.packedGroup 6 0x1140dc80bb0bbe0762028c001168603ac3d18b26808b16a42508031022652c409686fd0e5a1da4057820d017500c606c8119065631a2010c04b2bf616a400582a524562cd40138009003e0b6416a8f171d02005c7338eb70aca00c406b81e10f1a1e2c3b287cb00423c2c99e8f110dae056c1b04021892a128407e400ba456012c0568b35000a002c2d48059002e0b24740400b801648ac0278009002e012c0568019000a2cd40138021013a3164048810304e63254052924f0eb21d543c9919d041246ac16482c7055e082c78c8e671d6e03c49e6828f108500869158017000a0d541a480450b4e0a8c0ef80dd00420a7411f86690a4a3c3a022c0ad003248ac59a8f170da60162005d22b002e012c00c8519166a09ec78b804500161b4c028404584f648ac002804b015a2cd4022805501d5011659a804b2456013c00b827b015a0004002802700b62c541398b272b0e011442b81e30f26082433e87ee80b7015400240598cfa3c6202ac66300a3008478c404fabf6012e02585a9166a48ac2478baa8097123c025808f009e169c59a922b1755013e00a811d02a2031405281bd01821d6c41b80b30a3a1cdc26986f30d7604a426c838301e9012e013804b04e60592025c027009609cc2d3802718a2087439893b329422db43a68703106a20c441b838f068e30dc3f6881f0eb621648978249031e02841d980bd29d60ed462585630aa2066426a8692809709cc62881bd0439011e4378ebc808b17f43ce920910d500fe0da81b30001009e15981f7166a48ac01f8027103100fe014803f0b5248ac59a827903ee011478b823d01a5011601f8029166a16a41ee827903ee0ab201fc04f050202b41188035141e2cd401380ad166a00d49158a62804f48ac130804506d2009c01f84aa804f07dc013922b008a0c740bd403f806a08b4461831e804f0f7403b8261245601141378263006a08b41b583690022009c025822900f21c5c01f831d16ca401c0568046807f08b41b586cd006a01645088051007e06741404045806a55aa01bc2dd20be0012014d22b005201141b58b3503ee00d4116803f2abe297412084d10022502c4de85cd064500a6915804506d60da459a803703ee00d4116808f002e00fc52e80ab047a098c02f80250022394c740800300f2169c0a781df000a0d340148090808b46bc116806c806f00dc0568044809f48ac01f4045a4560a0401fc1f7006a2cd474b40379a1600fc01b8d1d02b2010c0fb9181106e216459a8045057a187413c823d07c2405a022c59503ee00d49158e972abe3a4c12083e109a100fe68e8159008607dc01a822d050202e414984e1259e426c1a6859519d2070400881430e8e0ad474b40379a3a13542718d1917a21aec8e18230806b00d401b828c807b09940744037845a097c0474035806a007c0af804f103100d6116801127fa013c8d78015103100be16d826d0009009e01a836b06d2000e001802f0009009601280cf000a12cc4b6802701c219f482f4027a7ea00965008101011e05ac1478057038200f40978391035e2864254809304b100460088023140200f40e08057008a0a3c0bb84a9011e0384894890b025e01dc12c86828047023c01183e102dd008e008802307f212ba011c01100460b3c45383a50a860dbc02d942104420f2c01381fb0a7244ac06482512ad60da41b588bf007e297413881a900d208c4012827b006e1f4201fc05f06722262011c0c9004e0f740418023007e014405c8043002e0c2c1ab8bc70a9e06e4578403f8106059404f803f031630940da85fb014e02fc3ae8107185d00fe1ee80c9007e2cd44b388a5117a00140ad83e1063a018a028c03f003e2cd4071403fa35e08c2011c60f016a0ef2008c011028601d451e814d166a008c0139535046d008e008814300460b3c0614023804e00440a1819f034e0b9ca9a814d035207dc04780230e320cdc1388049077a4414030800512ea2cd44c983e1007e133c37b403f800a059404f8a5712ca0d542d28c588047004403a803f011e06a40a182cf147a2864011860f009354d4118403f8022050c03a8a3d06d62862008c011143200fc0e08218807f0124008c011004e01a401f82d50cf900fe008805f00e601440d181ad05ce00fca9a8027274e07dc56a81e90dee0152034c3eb04c20cea008c051002201a49fc833a80230144a9a8027010a0da40d7801100c20bc408f883d0009004659a80c90022263cafb833b035608da042c085000a0a5c18e8051059e00440478369035e048404393a706821c5c38c8271220a52ba043c05100220b3c0428005063a0da40d7812106d6023c16f95350192009c0fb80cb033611b41b7850703d201547898ed9047a39fa02ac6ad00a9021615282b9063e0bc43fe405f84c2023a028c3e101b900d616282e10009009e35e87370645009604f83dd1402009415280c9166a0a147748e6708fe3a02012c0ad0cfa058a010c0ad0cf9002e5c380ad16fd0006005808b000208bc01082230542009c0e487290d62009409f81230cc209fc8d795f904e60c1c092815306ca1a342d285fd00a10096139822f02a617f4012800101f206342d3881c804f000407c80ad027e048c2a6883710b200d40c640258016022c00080f909b2137c09f80ad03910086150822f004204fc398800101f2002c0458ce3106e)) (q (ReplayFast.packedGroup 6 0x394a00bd525143e123a007c003045a0014127800f05aa006c80280d30066013c139831d002e39d474b82131cde0e1c2dc87d3210a449c38d807107aa39e200bd53503e248c49e8823100a60ef2007c00f002d006e1ee824e801f000c00282df045a3a0c7408e7d1ca63a1473686a1088e1b4c2dc80fb0a62166c4318869060a1f3473d831d00ca0d6a001c1f7000648ac007808f04a2006c50c802f004a003459a82a50072097c01e401b801e008c012801b000a0c740058b35006a0062011c00f011e0944011802d00162cd4152922b25ca401401a81e124de1e1c02c9127009a00a2016cb35000a013c157800f03ae0a1491580031d6d008e0078b35006a00c418e800b00330594142818b185e2c1c60c872d037253bca58400f845a000c007802f006e2cd49de805b0045003e116800f00320a9459a800b24de09cc18e83dd00b202dc9e8923103520ef4024831d06d60da426284aa8033003c002809b0212006a007c22d0006003c01682a5065e2cd400c403da456052401e8008805b003c011c0230009003e127800b0096003c11682a524de013459a8058801f093c025800b045a09cc59a804d054a010c1058307245600042fe836b063a013c2688e97005a45b43c6878b0f121d443e58849008a096c3d38793001e0b642bb80470056055c035835906c20c8436595231251003e0278001008648ac01f8007001e1e7405c81e5015a333a025c273000a006c006922b00060c7c29f847d1a9d00fe9158e9701aa001c12a911e80630014001922b069e4ef400d4023a456005c15d80088037000c9158017058e0abc72b40038046193c001801a8047000c011824b000600140e9804e80374ab4011400380060f740114003854a2cd4915801b011e00fc00f82d305aa0da41b5800b006a00c413382650006483459a828501ce399a018c313245643bc01a8030807f46bc00a808f04a20a9459a922b2ad605244bb803e80370a9459a922b045a09cc0fb801b05a60b5404a90ef062600c60f0804f008e001c268878b02ae294a00dc27324562cd4ab591af003602340184045814a02a4044403f802600f691582011d52216c78b4023966a008c01ac1f7006a48ac1e34023808a48ac01f8023000a0da41b5804f009600f487f88af04ce1fba01ec005058e074c01e80468097008c002804f058e0b2401f805106d2007c022825124560bbc0258e9700b2011c06a800b0426033c9e685b909a20c841768216809f48ac00b4047a456013a011c03f003e4014022825124560a9416a82d304221e1c893805106d20dac18e800b008e013413282670006008c0148f992ad20e541744029a45600a201fd22b00a2286402d800d007d006602a801880b700641528055801649ba028c2730089012e13088c0808b012c022801f00a2038402a817503a203c202ac04b008a014410a8005028e015414a8a4880b348ac1d84055a4561fba028cb35008a085402580052456051c163804f8d82399a025c045003e0a9416a82d30016023c116831d042a2cd4023d22b0ad608443c587cb108a00ccaaf8e97000e03541ad8321267e55a47cc810d0a6255845214045808e48ac02591af001a2cd4022404b966a00fa023c08f235e012c59a822d054a49bc00c4045941a031c8df403fa45600141608191058e255a018d1bf141900a67228eeb26463a8200cd22b008d003e00785a5000217f400c93b3093e4bba008c1c125a6004494c402184e60006000800b18e50006000800b00410006000800f8016010a000c001000a003c33180ad0b4a48ac59a8058801f02b40058c74800302b48d7831d000202bc0ec8c69164e4c9c05c40018062003c0ee800115d600fc46483f91639003e8d7831d0062003c18380ad008a083c3308499290203cc014400f815a16940ee80af0272003c09540458e5a1c9c0574031a35e007c056808f0016026c280809524562cd438d8c7480532e8c0fc81b92961008658d8c7302fa010c03f8c6e803306f40dd8000801f542c1074007800e557a006c00d0a4a0034084800f094e119c0b983f304610036084800d00320262007c109001e0f7497380df095e14040e1817e801f003499e800f003e015c02e83e50b9e0204115400f966a48ac0078005058627d4004400d895e009459a80ad038e19f40068525004201042004021a45602b400c8005039602e4010811b0051008691580ad003256cc1f283f9076a0594a36818b012e309414280cc801b006439e81c7004a00c4311802125ce00341fc821f1132131c45f40318a4a0e9a010c1c7118d002e02591af004e2cd4025922b001600840188045015a013c139821d162631640dc87290e9a0fe461b404fa456005c0188b35003e3c5c005831d00960084056804f02060bf436b8e951e220f8404a404fa456005c0188b35003e002c18e8307004e012c0108045054a02b40278e4d02aa2c9464a81b90e521d341fc8c7c809f020c05e87590eaa1e4c8ce820703c601440529187009e2d02028c0d11929013e0dc95951de61ca46704045818a05940df81b904e646bcafc8151060e03dc08981e502823a5490b8083012900c6010800b0096009c14285a704f609cc8d78151018a57e418380a501ee044c0a0924e804316a459a922b009e002400f8f1700423c64005804b015a009c18e80170da60ac413980510062) (q (ReplayFast.packedGroup 4 0x314200bc00b161d004e005818a8023169c007400ba456001459a800b2ad6004c18791af00421d2401d4005803e2cd40024003800639b2000c25f0001003e0018e80801b000c73c4007800639da002d22b0016003c00280270706005a002c005001e02e401180110a020014152801704e6001c006867d0305001e00282a5063e19f4003858900ce2942008c005001e02e4011801106d60da400282a5002e0c7c04d824f0e3605fc87e807b04d60c92007c00f095e006a011c00305020d4c7fe401b8006003c00282a5021201f42478f7a801f00141528109015a0a9403e800e8033000c741400f8cfa0392002c005001e48ac0058027002e006499e819d0e3602e200cc00b008609cc00085fd063a0c1c0f19105012a08cc918801900a61e441de919d244e21ac0c440198006080a007c005001e002c18e80270031005e00182851d01003e9158003000a003c16982d9002e09bc02695251d2e1344737800701aa18fc00d8e75001602e405681ed237e0e7c02081f48037110c0e740178006001400782d905a6005c74b955f042639bc0e280d4802f003c002824f00ae154c119400f845a00140078247009a3a5c139831d0016005c00184d12abe39d430887dd0ea61f3400d8e7926a60c841ac804305ca271c4e8401b80061344aaf806f0056) (ReplayFast.packedGroup 2 0x5235e009c59a801f0012002c915956b000200840088015002655ac01080110e6211e40078019068e4f6400180a3003a07343cd800d0fce2d6441180068013005c91580090636006a005c00b05e500860058164803f002c126401b8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29993 : (runProg 6 (evenMask 217) (s29993,get4 s29993 0) p29993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R Z7251 u82 82),(R u1 Z3 1)⟩,⟨(R u20 Z985 20),(R Z4560 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 Z2065 104),(R Z5320 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2826 63),Z6547,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7694 u94 94),(R u65 Z239 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4748 u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2246,(R Z5490 u106 106),Z2246,Z2246⟩,⟨(R Z3016 u106 106),(R (R Z6761 u4 4) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z491,(R Z4106 u76 76),Z491,Z491⟩,⟨(R Z1390 u95 95),(R Z4937 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u102 Z2389 102),(R Z5767 u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3237 63),(R Z6869 u4 4),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4314,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1712,(R Z5053 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z6012 u4 4),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R Z7052 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7296 u94 94),(R u65 Z29 65)⟩,⟨Z1063,Z4646,Z1063,Z1063⟩,⟨(R Z2131 u106 106),(R Z5350 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6655,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3978,Z7754,(R u15 Z302 15)⟩,⟨Z1286,(R Z4797 u124 124),Z1286,Z1286⟩,⟨Z2262,(R Z5546 u100 100),Z2262,Z2262⟩,⟨Z3085,(R Z6783 u4 4),Z3085,Z3085⟩⟩,⟨⟨(R Z562 u76 76),Z4142,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,(R Z4962 u76 76),Z1447,Z1447⟩,⟨(R Z2478 u40 40),(R (R Z5786 u100 100) u124 124),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),(R Z6901 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4372,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1812 u100 100),Z5088,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u20 Z2662 20),Z6091,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3534,(R Z7125 u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,Z7417,(R u65 Z70 65)⟩,⟨Z1096,(R Z4688 u124 124),Z1096,Z1096⟩,⟨Z2149,(R (R Z5401 u106 106) u124 124),Z2149,Z2149⟩,⟨(R u49 Z2927 49),(R Z6719 u4 4),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4032,Z7791,(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1302,Z4837,Z1302,Z1302⟩,⟨Z2327,Z5580,Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z6821 u4 4),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4182 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z4989 u76 76) u124 124),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2529 113),(R Z5846 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z6935 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4432 u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1896 u38 38),(R Z5131 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,Z7171,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3841,(R Z7583 u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨(R u88 Z1158 88),(R Z4724 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2218,(R Z5436 u106 106),Z2218,Z2218⟩,⟨Z2977,(R Z6742 u4 4),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R Z4067 u76 76),Z7845,(R u65 Z440 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4900,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2360,(R Z5652 u124 124),Z2360,Z2360⟩,⟨Z3202,(R Z6839 u4 4),Z3202,Z3202⟩⟩,⟨⟨Z693,Z4284,Z693,Z693⟩,⟨(R Z1526 u32 32),(R (R Z5034 u76 76) u124 124),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2546 49),Z5870,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3415,Z6998,Z3415,Z3415⟩⟩,⟨⟨Z889,Z4482,Z889,Z889⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5177 u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2781,Z6311,Z2781,Z2781⟩,⟨Z3644,(R (R Z7216 u82 82) u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R Z7256 u82 82),(R u1 Z12 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u24 24),(R Z4574 u100 100),(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5330 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2847 127),Z6563,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3878,(R Z7724 u94 94),(R Z270 u38 38)⟩,⟨Z1242,Z4753,Z1242,Z1242⟩,⟨Z2250,Z5495,Z2250,Z2250⟩,⟨(R u63 Z3023 63),(R Z6766 u4 4),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4114 u76 76) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1396 20),(R Z4944 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5771 u100 100) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6874 u4 4),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4340,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1736,Z5073,Z1736,Z1736⟩,⟨(R u113 Z2632 113),(R Z6027 u4 4),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,Z7329,(R u65 Z34 65)⟩,⟨Z1074,(R Z4656 u106 106),Z1074,Z1074⟩,⟨Z2137,(R Z5376 u100 100),Z2137,Z2137⟩,⟨(R u88 Z2892 88),Z6675,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3990,Z7759,(R u15 Z314 15)⟩,⟨Z1290,(R Z4806 u106 106),Z1290,Z1290⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5550 u100 100),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3095,(R Z6790 u4 4),Z3095,Z3095⟩⟩,⟨⟨Z588,(R Z4162 u106 106),Z588,Z588⟩,⟨Z1456,(R Z4966 u76 76),Z1456,Z1456⟩,⟨(R u104 Z2498 104),(R Z5819 u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3266 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4392,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1820,Z5099,Z1820,Z1820⟩,⟨(R u20 Z2667 20),(R Z6127 u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3540,Z7133,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3813,(R Z7435 u94 94),(R Z113 u4 4)⟩,⟨(R u88 Z1106 88),Z4696,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2153,Z5408,Z2153,Z2153⟩,⟨(R u113 Z2940 113),(R Z6726 u4 4),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4040,Z7809,(R u88 Z391 88)⟩,⟨Z1306,(R Z4862 u100 100),Z1306,Z1306⟩,⟨Z2342,(R Z5584 u124 124),Z2342,Z2342⟩,⟨Z3175,(R Z6826 u4 4),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4254,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R Z4999 u76 76),Z1507,Z1507⟩,⟨(R u113 Z2533 113),(R (R Z5850 u106 106) u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z6942,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4450,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R (R Z5150 u100 100) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R Z6211 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3598,(R Z7189 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3849,(R Z7587 u94 94),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1167,(R Z4733 u76 76),Z1167,Z1167⟩,⟨Z2225,Z5442,Z2225,Z2225⟩,⟨Z2984,(R Z6747 u4 4),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z449 65),(R Z4073 u76 76),Z7850,(R u65 Z449 65)⟩,⟨Z1363,(R Z4905 u76 76),Z1363,Z1363⟩,⟨(R Z2369 u38 38),(R (R Z5670 u100 100) u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3214,(R Z6845 u4 4),Z3214,Z3214⟩⟩,⟨⟨Z697,Z4292,Z697,Z697⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5039 u76 76) u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2550 49),(R Z5959 u4 4),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,Z7032,Z3432,Z3432⟩⟩,⟨⟨(R u20 Z925 20),Z4490,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1989,(R Z5185 u124 124),Z1989,Z1989⟩,⟨(R u102 Z2795 102),Z6415,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3651,(R (R Z7227 u82 82) u94 94),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R Z7284 u82 82),(R u65 Z21 65)⟩,⟨Z1032,(R Z4588 u100 100),Z1032,Z1032⟩,⟨Z2104,Z5336,Z2104,Z2104⟩,⟨Z2855,Z6587,Z2855,Z2855⟩⟩,⟨⟨Z281,Z3883,(R Z7728 u94 94),Z281⟩,⟨Z1260,Z4764,Z1260,Z1260⟩,⟨Z2254,(R Z5506 u124 124),Z2254,Z2254⟩,⟨(R u63 Z3036 63),(R Z6774 u4 4),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,⟨(R u20 Z1403 20),(R Z4949 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5776 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6878 u4 4),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4354,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1770,Z5080,Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z6055,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3508,Z7104,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R Z7351 u94 94),(R u1 Z43 1)⟩,⟨Z1082,(R Z4663 u106 106),Z1082,Z1082⟩,⟨Z2141,(R Z5381 u100 100),Z2141,Z2141⟩,⟨(R u88 Z2900 88),Z6695,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3998,Z7765,(R u79 Z343 79)⟩,⟨Z1294,(R Z4816 u100 100),Z1294,Z1294⟩,⟨Z2295,Z5565,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R Z6807 u4 4) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,Z4170,Z618,Z618⟩,⟨Z1471,(R Z4975 u76 76),Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z5828,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R Z6913 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z758,Z4404,Z758,Z758⟩,⟨(R (R Z1843 u4 4) u40 40),Z5110,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6147,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3561,Z7158,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R Z7442 u94 94),(R u65 Z118 65)⟩,⟨Z1129,Z4708,Z1129,Z1129⟩,⟨Z2157,(R Z5413 u124 124),Z2157,Z2157⟩,⟨(R u113 Z2952 113),(R Z6730 u4 4),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4048,Z7817,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1311,(R Z4867 u100 100),Z1311,Z1311⟩,⟨Z2347,(R Z5614 u100 100),Z2347,Z2347⟩,⟨Z3194,(R (R Z6830 u4 4) u94 94),Z3194,Z3194⟩⟩,⟨⟨Z671,Z4260,Z671,Z671⟩,⟨Z1517,(R (R Z5017 u76 76) u100 100),Z1517,Z1517⟩,⟨(R u113 Z2537 113),(R Z5860 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R Z6971 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4458,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5155 u100 100) u124 124),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2753,(R Z6227 u82 82),Z2753,Z2753⟩,⟨Z3620,(R Z7194 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3860,(R Z7638 u94 94),(R u1 Z213 1)⟩,⟨(R Z1181 u95 95),(R Z4738 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2237,(R Z5470 u100 100),Z2237,Z2237⟩,⟨Z2990,(R (R Z6752 u4 4) u82 82),Z2990,Z2990⟩⟩,⟨⟨Z471,(R (R Z4084 u76 76) u100 100),Z471,Z471⟩,⟨Z1370,(R (R Z4911 u76 76) u100 100),Z1370,Z1370⟩,⟨(R Z2374 u38 38),Z5702,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3226 u94 94),(R Z6850 u4 4),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z708,Z4300,Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R Z5983 u4 4),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,(R Z7040 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R Z964 u84 84),Z4500,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2009 104),Z5189,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u102 Z2799 102),(R Z6495 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3661,(R (R Z7238 u82 82) u94 94),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R Z7288 u82 82),(R u65 Z25 65)⟩,⟨Z1046,Z4636,Z1046,Z1046⟩,⟨Z2109,(R Z5342 u100 100),Z2109,Z2109⟩,⟨(R Z2880 u40 40),Z6611,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z291 102),Z3915,(R Z7732 u94 94),(R u102 Z291 102)⟩,⟨Z1274,(R Z4789 u100 100),Z1274,Z1274⟩,⟨Z2258,Z5529,Z2258,Z2258⟩,⟨(R u127 Z3061 127),(R Z6778 u4 4),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4134,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R Z4953 u76 76),Z1410,Z1410⟩,⟨Z2454,(R (R Z5781 u100 100) u124 124),Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R Z6882 u4 4),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4362 u124 124),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1789,Z5084,Z1789,Z1789⟩,⟨Z2653,Z6071,Z2653,Z2653⟩,⟨Z3517,Z7112,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7387,(R u65 Z63 65)⟩,⟨Z1086,Z4676,Z1086,Z1086⟩,⟨Z2145,(R Z5397 u106 106),Z2145,Z2145⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6713 u4 4),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z353,(R Z4012 u100 100),Z7782,Z353⟩,⟨Z1298,Z4823,Z1298,Z1298⟩,⟨Z2313,(R (R Z5570 u106 106) u124 124),Z2313,Z2313⟩,⟨(R u127 Z3152 127),(R Z6817 u4 4),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4175,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1493,(R (R Z4981 u76 76) u100 100),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z5840 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z6917,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4420,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1886,Z5114,Z1886,Z1886⟩,⟨(R u49 Z2707 49),Z6163,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3577,Z7164,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,Z7484,(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),(R Z4716 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2199,(R Z5417 u124 124),Z2199,Z2199⟩,⟨(R u113 Z2958 113),(R Z6736 u4 4),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4060 u76 76),Z7837,(R u1 Z415 1)⟩,⟨Z1330,(R Z4886 u106 106),Z1330,Z1330⟩,⟨Z2352,(R Z5635 u106 106),Z2352,Z2352⟩,⟨Z3198,(R (R Z6835 u4 4) u94 94),Z3198,Z3198⟩⟩,⟨⟨Z689,(R Z4274 u100 100),Z689,Z689⟩,⟨(R Z1521 u32 32),(R (R Z5029 u76 76) u106 106),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2542 49),(R Z5866 u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,(R Z6988 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u20 Z876 20),Z4466,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5173 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2776 u38 38),Z6275,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3637,(R Z7199 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3864,Z7651,(R u65 Z227 65)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z4744 u76 76) u106 106),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2242,Z5484,Z2242,Z2242⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6756 u4 4) u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z480,(R Z4098 u76 76),Z480,Z480⟩,⟨Z1381,(R Z4916 u76 76),Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R Z5763 u100 100),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3232 63),(R Z6854 u4 4),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4307 u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5048 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R Z5995 u4 4),Z2594,Z2594⟩,⟨Z3456,(R Z7047 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z969,(R Z4508 u124 124),Z969,Z969⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5313,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2811 63),(R Z6515 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,(R (R Z7244 u82 82) u94 94),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R Z7253 u82 82),(R u1 Z4 1)⟩,⟨(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R Z4564 u100 100) u106 106),(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5323,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2834 127),Z6551,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,Z3875,(R Z7696 u94 94),Z247⟩,⟨Z1235,(R (R Z4749 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2247,(R Z5491 u106 106),Z2247,Z2247⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z6762 u4 4) u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z502,(R Z4108 u76 76),Z502,Z502⟩,⟨(R Z1392 u95 95),(R Z4938 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2390,(R (R Z5768 u100 100) u106 106),Z2390,Z2390⟩,⟨(R u63 Z3238 63),(R Z6870 u4 4),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4318,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1726,(R (R Z5054 u76 76) u124 124),Z1726,Z1726⟩,⟨(R u113 Z2622 113),(R Z6015 u4 4),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z7055,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,Z7304,(R u65 Z30 65)⟩,⟨Z1070,Z4648,Z1070,Z1070⟩,⟨(R Z2133 u106 106),Z5351,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6659,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3980,Z7755,(R u15 Z305 15)⟩,⟨Z1287,Z4798,Z1287,Z1287⟩,⟨Z2263,(R Z5547 u100 100),Z2263,Z2263⟩,⟨Z3092,(R Z6784 u4 4),Z3092,Z3092⟩⟩,⟨⟨Z569,Z4144,Z569,Z569⟩,⟨Z1452,(R Z4963 u76 76),Z1452,Z1452⟩,⟨(R Z2479 u40 40),(R Z5787 u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6902 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4374,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1813 u100 100),Z5089,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2664,Z6095,Z2664,Z2664⟩,⟨Z3536,(R Z7127 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3773,Z7422,(R Z87 u82 82)⟩,⟨(R Z1098 u24 24),Z4690,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2150,(R Z5402 u106 106),Z2150,Z2150⟩,⟨(R u49 Z2930 49),(R (R Z6720 u4 4) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4034,Z7793,(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1303,Z4845,Z1303,Z1303⟩,⟨Z2339,Z5581,Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R Z6823 u4 4),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4184 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1499 u95 95),(R Z4990 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),(R Z5847 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z6936,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z788 79),Z4440,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,Z5134,Z1897,Z1897⟩,⟨(R u113 Z2732 113),(R Z6195 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3593,(R Z7173 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3842,(R Z7584 u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1159 88),Z4726,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2219,Z5439,Z2219,Z2219⟩,⟨Z2978,(R Z6743 u4 4),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R Z4068 u76 76),Z7847,(R u65 Z441 65)⟩,⟨Z1341,(R Z4901 u124 124),Z1341,Z1341⟩,⟨Z2361,(R (R Z5665 u100 100) u106 106),Z2361,Z2361⟩,⟨Z3203,(R Z6842 u4 4),Z3203,Z3203⟩⟩,⟨⟨Z694,(R Z4286 u106 106),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5036 u76 76) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z5871 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,Z7027,Z3417,Z3417⟩⟩,⟨⟨Z917,Z4484,Z917,Z917⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5179,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2787 102),Z6315,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3645,(R Z7222 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R Z7279 u82 82),(R u1 Z18 1)⟩,⟨Z1023,(R Z4580 u100 100),Z1023,Z1023⟩,⟨Z2083,(R Z5333 u106 106),Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6568,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3879,(R Z7725 u94 94),(R Z271 u38 38)⟩,⟨Z1247,Z4754,Z1247,Z1247⟩,⟨Z2251,Z5496,Z2251,Z2251⟩,⟨(R u63 Z3024 63),(R Z6767 u4 4),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4116 u76 76) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1397,(R (R Z4945 u76 76) u106 106),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5772 u100 100) u106 106) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3245 63),(R Z6875 u4 4),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4342 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),Z5074,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2633 113),Z6031,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,Z7067,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3747,(R Z7343 u94 94),(R u1 Z40 1)⟩,⟨Z1075,(R Z4658 u106 106),Z1075,Z1075⟩,⟨Z2138,(R Z5378 u100 100),Z2138,Z2138⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6683,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3992,Z7760,(R u15 Z320 15)⟩,⟨Z1291,(R Z4811 u124 124),Z1291,Z1291⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R Z5559 u106 106),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,⟨Z3096,(R Z6791 u4 4),Z3096,Z3096⟩⟩,⟨⟨(R Z589 u4 4),(R Z4164 u106 106),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1465,(R (R Z4969 u76 76) u100 100),Z1465,Z1465⟩,⟨Z2503,(R Z5820 u106 106),Z2503,Z2503⟩,⟨(R u63 Z3267 63),(R Z6907 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4396 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,Z5101,Z1821,Z1821⟩,⟨(R (R Z2694 u100 100) u124 124),Z6131,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3542,Z7134,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R Z7439 u94 94),(R u65 Z115 65)⟩,⟨Z1112,Z4698,Z1112,Z1112⟩,⟨Z2154,(R Z5410 u124 124),Z2154,Z2154⟩,⟨(R u113 Z2943 113),(R Z6727 u4 4),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4042 u124 124),Z7811,(R u104 Z392 104)⟩,⟨Z1307,(R Z4864 u100 100),Z1307,Z1307⟩,⟨Z2343,Z5585,Z2343,Z2343⟩,⟨Z3177,(R Z6827 u4 4),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4257,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,(R (R Z5013 u76 76) u100 100),Z1508,Z1508⟩,⟨(R u113 Z2534 113),(R Z5851 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z6943,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4452,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z5152 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6215 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3602,(R Z7190 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z7624,Z194⟩,⟨Z1168,(R Z4735 u76 76),Z1168,Z1168⟩,⟨Z2230,(R Z5465 u100 100),Z2230,Z2230⟩,⟨Z2986,(R (R Z6748 u4 4) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),(R Z4074 u76 76),Z7851,(R u65 Z450 65)⟩,⟨Z1364,(R Z4906 u76 76),Z1364,Z1364⟩,⟨(R Z2370 u38 38),(R Z5671 u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3220,(R Z6846 u4 4),Z3220,Z3220⟩⟩,⟨⟨Z702,Z4294,Z702,Z702⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2551 49),(R (R Z5963 u4 4) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3433,Z7034,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z926 20),Z4492,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2001 u40 40),Z5186,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2796 102),Z6419,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3652,(R Z7233 u82 82),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7285 u82 82),(R u65 Z22 65)⟩,⟨Z1037,(R Z4624 u106 106),Z1037,Z1037⟩,⟨Z2105,Z5337,Z2105,Z2105⟩,⟨Z2859,Z6591,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z282 102),Z3885,(R Z7729 u94 94),(R u102 Z282 102)⟩,⟨Z1262,Z4767,Z1262,Z1262⟩,⟨Z2255,Z5507,Z2255,Z2255⟩,⟨(R u63 Z3037 63),(R Z6775 u4 4),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4128,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R (R Z4950 u76 76) u124 124),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5777 u100 100) u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6879 u4 4),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4356,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1786,(R Z5081 u106 106),Z1786,Z1786⟩,⟨Z2645,(R Z6059 u94 94),Z2645,Z2645⟩,⟨Z3510,Z7106,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7356,(R u1 Z44 1)⟩,⟨Z1083,(R Z4664 u106 106),Z1083,Z1083⟩,⟨Z2142,(R Z5390 u106 106),Z2142,Z2142⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6697,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z344 79),Z4000,Z7766,(R u79 Z344 79)⟩,⟨Z1295,(R Z4819 u106 106),Z1295,Z1295⟩,⟨Z2300,(R Z5567 u106 106),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6809 u4 4),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4172,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R Z4976 u76 76),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z5833 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z6914 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4406,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1844 u4 4) u40 40),Z5111,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6151,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3563,Z7159,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R Z7443 u94 94),(R u65 Z126 65)⟩,⟨Z1142,Z4710,Z1142,Z1142⟩,⟨Z2159,Z5414,Z2159,Z2159⟩,⟨(R u113 Z2953 113),(R (R Z6731 u4 4) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4050 u76 76),Z7833,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,Z4878,Z1317,Z1317⟩,⟨Z2348,(R (R Z5615 u100 100) u124 124),Z2348,Z2348⟩,⟨Z3195,(R (R Z6831 u4 4) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z679,Z4262,Z679,Z679⟩,⟨Z1518,(R (R Z5018 u76 76) u100 100),Z1518,Z1518⟩,⟨(R u113 Z2538 113),Z5863,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,Z6977,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4460,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5156 u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2755,Z6243,Z2755,Z2755⟩,⟨Z3632,(R Z7196 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,(R Z7639 u94 94),(R u65 Z221 65)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z4739 u76 76),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2238,(R (R Z5471 u100 100) u124 124),Z2238,Z2238⟩,⟨Z2991,(R (R (R Z6753 u4 4) u82 82) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z472,(R Z4092 u76 76),Z472,Z472⟩,⟨Z1371,(R Z4913 u76 76),Z1371,Z1371⟩,⟨(R u102 Z2376 102),(R Z5705 u124 124),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3227 u94 94),(R Z6851 u4 4),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z710,Z4302,Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5045 u76 76) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z5985 u4 4) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,(R Z7041 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R Z965 u84 84),Z4502,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5190 u124 124),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2801,(R Z6499 u94 94),Z2801,Z2801⟩,⟨Z3663,(R (R Z7240 u82 82) u94 94),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R Z7289 u82 82),(R u65 Z26 65)⟩,⟨Z1048,Z4638,Z1048,Z1048⟩,⟨Z2122,(R Z5345 u106 106),Z2122,Z2122⟩,⟨(R Z2881 u24 24),Z6615,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u102 Z293 102),(R Z3934 u100 100),Z7736,(R u102 Z293 102)⟩,⟨Z1282,(R Z4792 u106 106),Z1282,Z1282⟩,⟨Z2259,(R Z5530 u124 124),Z2259,Z2259⟩,⟨(R u127 Z3062 127),(R Z6780 u4 4),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4136,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u20 Z1414 20),(R (R Z4956 u76 76) u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2475 u40 40),(R Z5783 u100 100),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3255 127),(R Z6883 u4 4),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4364 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1791,Z5085,Z1791,Z1791⟩,⟨(R u20 Z2654 20),Z6079,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3524,Z7117,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7389,(R u65 Z65 65)⟩,⟨Z1093,Z4678,Z1093,Z1093⟩,⟨Z2146,(R Z5398 u106 106),Z2146,Z2146⟩,⟨Z2912,(R (R Z6714 u4 4) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4020,Z7783,(R (R Z374 u4 4) u24 24)⟩,⟨Z1299,(R Z4824 u124 124),Z1299,Z1299⟩,⟨Z2316,(R Z5571 u106 106),Z2316,Z2316⟩,⟨(R u127 Z3153 127),(R (R Z6818 u4 4) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4176,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z4984 u76 76) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2526 113),(R (R Z5841 u106 106) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6921 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4422,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1892 u38 38),(R Z5120 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2713 49),Z6168,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3578,Z7166,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7485,(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),Z4718,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,(R Z5424 u106 106),Z2212,Z2212⟩,⟨Z2965,(R (R Z6737 u4 4) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R Z4062 u76 76),Z7839,(R u1 Z426 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4888 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2354,Z5643,Z2354,Z2354⟩,⟨Z3199,(R (R Z6836 u4 4) u94 94),Z3199,Z3199⟩⟩,⟨⟨Z690,(R Z4275 u100 100),Z690,Z690⟩,⟨(R Z1522 u32 32),(R Z5031 u76 76),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2543 49),Z5867,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R Z6989 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u20 Z877 20),Z4468,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5174 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2777 u38 38),Z6279,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3639,(R Z7200 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3866,Z7677,(R u65 Z232 65)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z4745 u76 76),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2243,Z5485,Z2243,Z2243⟩,⟨(R Z3013 u124 124),(R (R Z6758 u4 4) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z481,(R Z4100 u76 76),Z481,Z481⟩,⟨Z1382,(R Z4917 u76 76),Z1382,Z1382⟩,⟨(R u102 Z2383 102),(R Z5764 u100 100),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3233 63),(R Z6855 u4 4),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z719,(R Z4308 u124 124),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5050 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R Z5999 u4 4),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R Z7048 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z972 20),Z4510,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5314,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2814 63),(R Z6519 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R (R Z7245 u82 82) u94 94),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3688,(R Z7254 u82 82),(R u1 Z8 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4568 u100 100),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5325 u124 124),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2837 127),Z6555,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z261,Z3876,(R Z7722 u94 94),Z261⟩,⟨Z1236,(R Z4750 u76 76),Z1236,Z1236⟩,⟨Z2248,(R (R Z5492 u106 106) u124 124),Z2248,Z2248⟩,⟨Z3018,(R (R Z6763 u4 4) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z506 u76 76),(R Z4110 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1393 u95 95),(R Z4939 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u102 Z2394 102),(R (R Z5769 u100 100) u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3239 63),(R Z6871 u4 4),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4320,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1733 u38 38),(R Z5055 u76 76),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2623 113),(R Z6019 u4 4),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z7057 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,Z7305,(R u65 Z31 65)⟩,⟨Z1071,(R Z4652 u106 106),Z1071,Z1071⟩,⟨(R Z2134 u106 106),(R Z5374 u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2886,Z6667,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z308 15),Z3986,Z7756,(R u15 Z308 15)⟩,⟨Z1288,Z4799,Z1288,Z1288⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z5548 u100 100),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3093,(R Z6785 u4 4),Z3093,Z3093⟩⟩,⟨⟨(R Z586 u4 4),(R Z4150 u100 100),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1454,(R (R Z4964 u76 76) u124 124),Z1454,Z1454⟩,⟨(R u104 Z2491 104),(R (R Z5788 u100 100) u124 124),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3264,(R Z6904 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),(R Z4382 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),Z5094,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2665 20),(R Z6103 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3538,Z7131,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R Z7423 u94 94),Z88⟩,⟨(R Z1102 u24 24),Z4692,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2151,Z5404,Z2151,Z2151⟩,⟨(R u49 Z2932 49),(R Z6721 u4 4),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z382 88),Z4036,Z7796,(R u88 Z382 88)⟩,⟨Z1304,(R Z4860 u100 100),Z1304,Z1304⟩,⟨Z2340,(R Z5582 u124 124),Z2340,Z2340⟩,⟨(R u127 Z3165 127),(R Z6824 u4 4),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4186,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1505,(R Z4994 u76 76),Z1505,Z1505⟩,⟨(R u113 Z2531 113),(R (R Z5848 u106 106) u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z6940,Z3324,Z3324⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4444 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u102 Z1899 102),(R Z5136 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),(R Z6199 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,(R (R Z7177 u82 82) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3847,(R Z7585 u94 94),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1161 88),Z4728,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2223,Z5440,Z2223,Z2223⟩,⟨Z2979,(R Z6744 u4 4),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),(R Z4070 u76 76),Z7848,(R u65 Z446 65)⟩,⟨Z1355,Z4902,Z1355,Z1355⟩,⟨Z2364,(R Z5668 u100 100),Z2364,Z2364⟩,⟨Z3208,(R Z6843 u4 4),Z3208,Z3208⟩⟩,⟨⟨Z695,(R Z4288 u106 106),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5037 u76 76) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z5872 u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,Z7028,Z3418,Z3418⟩⟩,⟨⟨(R u20 Z922 20),(R Z4486 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1975 102),Z5183,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2789 102),Z6335,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3647,(R Z7224 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7282 u82 82),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z4584 u100 100) u124 124),Z1025,Z1025⟩,⟨Z2084,Z5334,Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6571,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3880,(R Z7726 u94 94),(R Z272 u38 38)⟩,⟨Z1248,(R Z4758 u100 100),Z1248,Z1248⟩,⟨Z2252,Z5503,Z2252,Z2252⟩,⟨(R u63 Z3025 63),(R (R Z6768 u4 4) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4118 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1398,(R Z4946 u76 76),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5773 u100 100) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6876 u4 4),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4344 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5075,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2634 113),(R Z6035 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z7096 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,(R Z7348 u94 94),(R u1 Z41 1)⟩,⟨Z1076,(R Z4660 u106 106),Z1076,Z1076⟩,⟨Z2139,(R Z5379 u100 100),Z2139,Z2139⟩,⟨(R u104 Z2897 104),Z6685,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3994,Z7762,(R u79 Z340 79)⟩,⟨Z1292,Z4812,Z1292,Z1292⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5562,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3097,(R Z6792 u4 4),Z3097,Z3097⟩⟩,⟨⟨(R Z590 u4 4),Z4166,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1469,(R (R Z4972 u76 76) u106 106),Z1469,Z1469⟩,⟨(R u49 Z2509 49),(R Z5822 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z6911 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4398,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1826,(R Z5105 u100 100),Z1826,Z1826⟩,⟨(R (R Z2695 u84 84) u124 124),Z6135,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3543,Z7136,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R Z7440 u94 94),(R u65 Z116 65)⟩,⟨(R u88 Z1118 88),Z4700,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2155,Z5411,Z2155,Z2155⟩,⟨(R u113 Z2946 113),(R Z6728 u4 4),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4044 u124 124),Z7814,(R u88 Z393 88)⟩,⟨Z1308,(R Z4865 u100 100),Z1308,Z1308⟩,⟨Z2344,(R Z5586 u124 124),Z2344,Z2344⟩,⟨Z3185,(R Z6828 u4 4),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z660 79),Z4258,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,(R (R (R Z5014 u76 76) u100 100) u106 106),Z1509,Z1509⟩,⟨(R u113 Z2535 113),Z5853,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3345,Z6944,Z3345,Z3345⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4454,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5153 u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2744 113),(R Z6219 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3604,(R (R Z7191 u82 82) u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3858,Z7626,(R u1 Z200 1)⟩,⟨Z1171,(R Z4736 u76 76),Z1171,Z1171⟩,⟨Z2231,(R (R Z5466 u100 100) u106 106),Z2231,Z2231⟩,⟨Z2987,(R (R Z6749 u4 4) u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z452 65),(R Z4076 u76 76),Z7852,(R u65 Z452 65)⟩,⟨Z1366,(R Z4907 u76 76),Z1366,Z1366⟩,⟨(R Z2372 u38 38),Z5683,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3224,(R Z6847 u4 4),Z3224,Z3224⟩⟩,⟨⟨Z704,Z4296,Z704,Z704⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5041 u76 76) u106 106),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2568 113),(R Z5967 u4 4),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,Z7036,Z3434,Z3434⟩⟩,⟨⟨Z961,Z4494,Z961,Z961⟩,⟨(R Z2002 u40 40),Z5187,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2797,Z6431,Z2797,Z2797⟩,⟨Z3654,(R Z7234 u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7286 u82 82),(R u65 Z23 65)⟩,⟨Z1038,Z4628,Z1038,Z1038⟩,⟨Z2107,(R Z5338 u124 124),Z2107,Z2107⟩,⟨Z2860,Z6595,Z2860,Z2860⟩⟩,⟨⟨Z287,Z3886,(R Z7730 u94 94),Z287⟩,⟨Z1265,Z4785,Z1265,Z1265⟩,⟨Z2256,(R Z5508 u124 124),Z2256,Z2256⟩,⟨(R u127 Z3056 127),(R Z6776 u4 4),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4130,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u20 Z1408 20),(R Z4951 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5779 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6880 u4 4),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4358,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1787,Z5082,Z1787,Z1787⟩,⟨Z2647,Z6063,Z2647,Z2647⟩,⟨Z3512,(R Z7107 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,Z7358,(R u1 Z45 1)⟩,⟨Z1084,(R (R Z4668 u106 106) u124 124),Z1084,Z1084⟩,⟨Z2143,Z5393,Z2143,Z2143⟩,⟨(R u88 Z2903 88),Z6703,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z346 79),Z4002,Z7767,(R u79 Z346 79)⟩,⟨Z1296,Z4820,Z1296,Z1296⟩,⟨Z2303,(R Z5568 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R Z6813 u4 4),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4173,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R (R Z4977 u76 76) u124 124),Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z5834,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z6915 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4410,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5112,Z1871,Z1871⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6155,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3572,Z7162,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,Z7480,(R u65 Z127 65)⟩,⟨Z1145,Z4712,Z1145,Z1145⟩,⟨Z2189,(R Z5415 u124 124),Z2189,Z2189⟩,⟨(R u113 Z2955 113),(R Z6732 u4 4),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,(R Z4052 u76 76),Z7834,Z406⟩,⟨Z1318,(R Z4884 u106 106),Z1318,Z1318⟩,⟨Z2349,(R Z5616 u100 100),Z2349,Z2349⟩,⟨Z3196,(R (R Z6833 u4 4) u94 94),Z3196,Z3196⟩⟩,⟨⟨Z685,Z4264,Z685,Z685⟩,⟨Z1519,(R (R (R Z5019 u76 76) u100 100) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2539 113),(R Z5864 u124 124),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,(R Z6982 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4462 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1959 102),Z5167,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2768,Z6255,Z2768,Z2768⟩,⟨Z3633,(R Z7197 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3862,(R Z7642 u94 94),(R u65 Z225 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z4741 u76 76) u100 100),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2240,(R Z5472 u100 100),Z2240,Z2240⟩,⟨Z2998,(R (R Z6754 u4 4) u82 82),Z2998,Z2998⟩⟩,⟨⟨Z475,(R (R Z4094 u76 76) u106 106),Z475,Z475⟩,⟨Z1375,(R (R Z4914 u76 76) u106 106),Z1375,Z1375⟩,⟨Z2377,(R Z5707 u124 124),Z2377,Z2377⟩,⟨(R Z3228 u94 94),(R Z6852 u4 4),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z712,Z4304,Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5046 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z5987 u4 4) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R (R Z7042 u82 82) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R Z966 u84 84),Z4504,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2013 104),Z5191,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2806,(R Z6503 u94 94),Z2806,Z2806⟩,⟨Z3665,(R (R Z7242 u82 82) u94 94),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R Z7290 u82 82),(R u65 Z27 65)⟩,⟨Z1049,Z4640,Z1049,Z1049⟩,⟨Z2125,Z5348,Z2125,Z2125⟩,⟨(R (R Z2882 u24 24) u40 40),Z6619,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z294,(R Z3974 u76 76),Z7738,Z294⟩,⟨Z1283,Z4795,Z1283,Z1283⟩,⟨Z2260,Z5531,Z2260,Z2260⟩,⟨(R u127 Z3063 127),(R Z6781 u4 4),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4138,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1421 96),(R Z4958 u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2476 u40 40),(R (R Z5784 u100 100) u124 124),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3257 127),Z6891,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4366,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z5086 u124 124),Z1808,Z1808⟩,⟨(R u20 Z2656 20),Z6083,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3525,(R Z7123 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,Z7394,(R u65 Z66 65)⟩,⟨Z1094,Z4680,Z1094,Z1094⟩,⟨Z2147,(R Z5399 u106 106),Z2147,Z2147⟩,⟨(R u49 Z2920 49),(R Z6715 u4 4),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4024 u106 106),Z7784,(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1300,Z4825,Z1300,Z1300⟩,⟨Z2318,Z5577,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z6819 u4 4),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4178,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z4987 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2527 113),(R Z5843 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6922,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4424,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),Z5126,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6171 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,Z7167,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R Z7567 u94 94),Z139⟩,⟨(R Z1154 u24 24),Z4720,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,Z5427,Z2214,Z2214⟩,⟨Z2966,(R Z6738 u4 4),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),(R Z4065 u76 76),Z7841,(R u65 Z434 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4894,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2355,(R Z5650 u124 124),Z2355,Z2355⟩,⟨Z3200,(R (R Z6837 u4 4) u94 94),Z3200,Z3200⟩⟩,⟨⟨Z691,(R Z4276 u100 100),Z691,Z691⟩,⟨(R Z1524 u32 32),(R Z5032 u76 76),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u49 Z2544 49),(R Z5868 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z6990 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u20 Z878 20),(R Z4474 u100 100),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5175 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2778 u38 38),Z6283,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3641,(R Z7201 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3868,Z7684,(R u65 Z237 65)⟩,⟨(R u88 Z1224 88),(R Z4746 u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2244,(R Z5486 u124 124),Z2244,Z2244⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6759 u4 4) u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z483,(R Z4102 u76 76),Z483,Z483⟩,⟨(R Z1388 u95 95),(R Z4918 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2384,(R Z5765 u100 100),Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R Z6858 u4 4),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4310,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5051 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6007 u4 4),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z7049 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u20 Z974 20),Z4512,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5317 u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2815 63),Z6535,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,(R (R Z7246 u82 82) u94 94),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R Z7255 u82 82),(R u1 Z9 1)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),(R Z4572 u100 100),(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5326,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2846 127),Z6559,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3877,(R Z7723 u94 94),(R Z269 u38 38)⟩,⟨Z1241,Z4752,Z1241,Z1241⟩,⟨Z2249,(R Z5493 u106 106),Z2249,Z2249⟩,⟨(R u63 Z3019 63),(R Z6764 u4 4),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4112 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1394,(R (R Z4942 u76 76) u100 100),Z1394,Z1394⟩,⟨(R Z2397 u106 106),(R (R Z5770 u100 100) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3241 63),(R Z6873 u4 4),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4322,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1735 u38 38),(R (R Z5056 u76 76) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2624 113),(R Z6023 u4 4),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,Z7058,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3745,(R Z7321 u94 94),(R u65 Z32 65)⟩,⟨Z1072,(R Z4654 u106 106),Z1072,Z1072⟩,⟨Z2135,(R (R Z5375 u100 100) u106 106),Z2135,Z2135⟩,⟨(R u88 Z2889 88),Z6672,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3988,Z7758,(R u15 Z309 15)⟩,⟨Z1289,(R Z4803 u100 100),Z1289,Z1289⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R Z5549 u100 100) u124 124),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3094,(R Z6788 u4 4),Z3094,Z3094⟩⟩,⟨⟨(R Z587 u4 4),Z4160,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1455,(R Z4965 u76 76),Z1455,Z1455⟩,⟨(R u104 Z2497 104),(R Z5818 u106 106),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3265 63),(R Z6905 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4384 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),(R Z5095 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2666 20),Z6107,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3539,Z7132,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R Z7434 u94 94),(R u1 Z104 1)⟩,⟨(R u88 Z1105 88),Z4694,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2152,(R Z5406 u124 124),Z2152,Z2152⟩,⟨Z2935,(R Z6722 u4 4),Z2935,Z2935⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4038,Z7804,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1305,(R (R Z4861 u100 100) u106 106),Z1305,Z1305⟩,⟨Z2341,Z5583,Z2341,Z2341⟩,⟨(R u127 Z3166 127),(R Z6825 u4 4),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4188,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R (R Z4995 u76 76) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2532 113),(R Z5849 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z6941,Z3325,Z3325⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4448,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u102 Z1906 102),(R Z5149 u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2738 113),(R Z6203 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,(R Z7183 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3848,(R Z7586 u94 94),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1162 88),(R Z4732 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2224,(R Z5441 u124 124),Z2224,Z2224⟩,⟨Z2981,(R Z6745 u4 4),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),(R Z4072 u76 76),Z7849,(R u65 Z447 65)⟩,⟨Z1356,(R Z4903 u124 124),Z1356,Z1356⟩,⟨Z2367,(R Z5669 u100 100),Z2367,Z2367⟩,⟨Z3209,(R Z6844 u4 4),Z3209,Z3209⟩⟩,⟨⟨Z696,Z4290,Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5038 u76 76) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5955 u4 4),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,Z7029,Z3420,Z3420⟩⟩,⟨⟨(R u20 Z924 20),(R Z4488 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1977,Z5184,Z1977,Z1977⟩,⟨(R u102 Z2793 102),Z6411,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3649,(R Z7226 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7283 u82 82),(R u65 Z20 65)⟩,⟨Z1031,(R Z4586 u100 100),Z1031,Z1031⟩,⟨Z2096,Z5335,Z2096,Z2096⟩,⟨(R u127 Z2852 127),Z6579,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3881,(R Z7727 u94 94),(R Z273 u38 38)⟩,⟨Z1259,(R Z4761 u106 106),Z1259,Z1259⟩,⟨Z2253,(R Z5504 u124 124),Z2253,Z2253⟩,⟨(R u63 Z3031 63),(R Z6769 u4 4),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4120 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1402 20),(R Z4948 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5775 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6877 u4 4),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4346,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5078 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6043,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,Z7102,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7350 u94 94),(R u1 Z42 1)⟩,⟨Z1081,(R Z4661 u106 106),Z1081,Z1081⟩,⟨Z2140,(R (R Z5380 u100 100) u124 124),Z2140,Z2140⟩,⟨(R u88 Z2898 88),Z6691,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3996,Z7763,(R u79 Z341 79)⟩,⟨Z1293,Z4813,Z1293,Z1293⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R Z5564 u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,⟨Z3124,(R Z6806 u4 4),Z3124,Z3124⟩⟩,⟨⟨(R Z591 u4 4),Z4168,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1470,(R Z4974 u76 76),Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z5824,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),(R Z6912 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4400,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1832,(R Z5108 u106 106),Z1832,Z1832⟩,⟨(R (R Z2696 u84 84) u100 100),Z6139,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3553,Z7141,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R Z7441 u94 94),(R u65 Z117 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4704 u124 124),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2156,Z5412,Z2156,Z2156⟩,⟨(R u113 Z2947 113),(R Z6729 u4 4),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4046,Z7816,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1310,(R (R Z4866 u100 100) u124 124),Z1310,Z1310⟩,⟨Z2345,(R Z5613 u100 100),Z2345,Z2345⟩,⟨Z3186,(R (R Z6829 u4 4) u94 94),Z3186,Z3186⟩⟩,⟨⟨Z669,Z4259,Z669,Z669⟩,⟨Z1510,(R (R Z5015 u76 76) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2536 113),(R Z5858 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,Z6945,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4456,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5154 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2745 113),(R Z6223 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z7192 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3859,Z7629,(R u1 Z201 1)⟩,⟨Z1174,(R Z4737 u76 76),Z1174,Z1174⟩,⟨Z2236,(R Z5469 u100 100),Z2236,Z2236⟩,⟨Z2988,(R (R Z6751 u4 4) u82 82),Z2988,Z2988⟩⟩,⟨⟨Z459,(R (R Z4082 u76 76) u100 100),Z459,Z459⟩,⟨Z1369,(R Z4908 u76 76),Z1369,Z1369⟩,⟨(R Z2373 u38 38),(R Z5690 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3225 u94 94),(R Z6848 u4 4),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z706,Z4298,Z706,Z706⟩,⟨Z1659,(R Z5043 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R Z5979 u4 4),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3436,(R Z7037 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z962,Z4498,Z962,Z962⟩,⟨(R u104 Z2004 104),(R Z5188 u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2798 102),Z6459,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3656,(R Z7237 u82 82),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7287 u82 82),(R u65 Z24 65)⟩,⟨Z1045,Z4632,Z1045,Z1045⟩,⟨Z2108,Z5339,Z2108,Z2108⟩,⟨Z2870,Z6607,Z2870,Z2870⟩⟩,⟨⟨(R u102 Z288 102),Z3911,(R Z7731 u94 94),(R u102 Z288 102)⟩,⟨Z1268,Z4786,Z1268,Z1268⟩,⟨Z2257,(R Z5522 u100 100),Z2257,Z2257⟩,⟨(R u127 Z3057 127),(R Z6777 u4 4),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4132,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1409 20),(R Z4952 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5780 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6881 u4 4),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4360,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1788,Z5083,Z1788,Z1788⟩,⟨Z2652,Z6067,Z2652,Z2652⟩,⟨Z3515,Z7108,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,Z7361,(R u65 Z62 65)⟩,⟨Z1085,(R Z4672 u106 106),Z1085,Z1085⟩,⟨Z2144,(R Z5395 u124 124),Z2144,Z2144⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6705,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z349,(R Z4010 u100 100),Z7768,Z349⟩,⟨Z1297,Z4822,Z1297,Z1297⟩,⟨Z2304,(R Z5569 u106 106),Z2304,Z2304⟩,⟨(R u127 Z3151 127),(R Z6815 u4 4),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4174,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,(R Z4978 u76 76),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z5835 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6916 u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4418,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,(R Z5113 u124 124),Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z6159,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,Z7163,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,Z7481,(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),(R Z4714 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2191,Z5416,Z2191,Z2191⟩,⟨(R u113 Z2956 113),(R Z6735 u4 4),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4058 u76 76),Z7836,(R u1 Z414 1)⟩,⟨Z1324,(R Z4885 u106 106),Z1324,Z1324⟩,⟨Z2351,Z5628,Z2351,Z2351⟩,⟨Z3197,(R (R Z6834 u4 4) u94 94),Z3197,Z3197⟩⟩,⟨⟨Z688,Z4266,Z688,Z688⟩,⟨Z1520,(R (R Z5020 u76 76) u100 100),Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z5865,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R Z6987 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u20 Z875 20),(R Z4464 u124 124),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u102 Z1960 102),Z5168,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2775,Z6263,Z2775,Z2775⟩,⟨Z3635,(R Z7198 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3863,Z7646,(R u65 Z226 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4743 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2241,(R Z5481 u106 106),Z2241,Z2241⟩,⟨Z3009,(R (R Z6755 u4 4) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z478,(R (R Z4096 u76 76) u106 106),Z478,Z478⟩,⟨Z1376,(R Z4915 u76 76),Z1376,Z1376⟩,⟨Z2378,(R (R Z5761 u100 100) u106 106),Z2378,Z2378⟩,⟨(R Z3229 u94 94),(R Z6853 u4 4),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z715,(R Z4306 u124 124),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R Z5991 u4 4),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R Z7043 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R Z967 u84 84),(R Z4506 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z5192 u124 124),Z2029,Z2029⟩,⟨(R u63 Z2808 63),(R Z6511 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3666,(R (R Z7243 u82 82) u94 94),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7292 u82 82),(R u65 Z28 65)⟩,⟨Z1051,(R Z4644 u124 124),Z1051,Z1051⟩,⟨(R Z2130 u106 106),Z5349,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6623,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z300,(R Z3976 u76 76),Z7744,Z300⟩,⟨Z1285,Z4796,Z1285,Z1285⟩,⟨Z2261,(R (R Z5544 u100 100) u106 106),Z2261,Z2261⟩,⟨(R Z3068 u124 124),(R (R Z6782 u4 4) u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4140,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z4959 u76 76) u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2477,(R Z5785 u100 100),Z2477,Z2477⟩,⟨(R u127 Z3258 127),Z6896,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4368,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1811,Z5087,Z1811,Z1811⟩,⟨Z2658,Z6087,Z2658,Z2658⟩,⟨Z3528,(R Z7124 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,Z7413,(R u65 Z68 65)⟩,⟨Z1095,Z4684,Z1095,Z1095⟩,⟨Z2148,(R Z5400 u106 106),Z2148,Z2148⟩,⟨(R u49 Z2921 49),(R Z6716 u4 4),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4028,Z7790,(R (R Z377 u24 24) u40 40)⟩,⟨Z1301,(R Z4836 u124 124),Z1301,Z1301⟩,⟨Z2319,(R Z5579 u124 124),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6820 u4 4),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4180,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z4988 u76 76),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2528 113),(R Z5844 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z6934,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),(R Z4430 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R Z5128 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),(R Z6175 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,Z7169,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3832,Z7577,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R Z4722 u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2217,(R Z5429 u124 124),Z2217,Z2217⟩,⟨Z2968,(R Z6739 u4 4),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z437 65),(R Z4066 u76 76),Z7843,(R u65 Z437 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4898,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2358,Z5651,Z2358,Z2358⟩,⟨Z3201,(R (R Z6838 u4 4) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z692,Z4282,Z692,Z692⟩,⟨Z1525,(R Z5033 u76 76),Z1525,Z1525⟩,⟨(R u49 Z2545 49),(R Z5869 u124 124),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R Z6991 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u20 Z879 20),(R Z4476 u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5176 u106 106) u124 124),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2779 u38 38),Z6287,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3642,(R Z7215 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3873,(R Z7693 u94 94),(R u65 Z238 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4747 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2245,(R Z5488 u106 106),Z2245,Z2245⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z6760 u4 4) u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z484,(R Z4104 u76 76),Z484,Z484⟩,⟨(R Z1389 u95 95),(R Z4920 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u102 Z2388 102),(R (R Z5766 u100 100) u124 124),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3235 63),(R Z6860 u4 4),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4312,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5052 u76 76) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6011 u4 4),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R Z7050 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u20 Z979 20),(R Z4558 u100 100),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2064 104),Z5319,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2824 63),Z6539,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3683,(R (R Z7247 u82 82) u94 94),Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29993 ok29993)
