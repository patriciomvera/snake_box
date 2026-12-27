import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s30963 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2023647) (lf 990902974870536228) (lf 90117)) (node (lf 121506840682637) (lf 900827138327379996) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441222253865320480) (lf 981870486714056732) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 843877) (lf 1004411580903374904) (lf 843877) (lf 843877))) (node (node (lf 4899151881) (lf 3375401) (lf 115460666966066) (lf 4899151881)) (node (lf 3154436103) (lf 1116999922186387510) (lf 3154436103) (lf 3154436103)) (node (lf 58829174300683) (lf 8264979114614571089974) (lf 58829174300683) (lf 58829174300683)) (node (lf 132506789404873) (lf 801715503818375176) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892706439) (lf 3424599) (lf 16375513196) (lf 13892706439)) (node (lf 1425552) (lf 1117005970372755534) (lf 1425552) (lf 1425552)) (node (lf 14698569875) (lf 9298140910026889052236) (lf 14698569875) (lf 14698569875)) (node (lf 8255332435) (lf 828739301008506892) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429642899) (lf 89620667195420) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 8043483061248158040088) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 105012756578316) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956283577) (lf 801722104780570644) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597575) (lf 8657838145) (lf 6567806593440074252326) (lf 1597575)) (node (lf 516111) (lf 837765199141748782) (lf 516111) (lf 516111)) (node (lf 11953940561512599404548) (lf 9298077833243826683932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 1004413780866187334) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3424567) (lf 12348915768) (lf 2885804043)) (node (lf 3825524745) (lf 109964249595968) (lf 3825524745) (lf 3825524745)) (node (lf 8634058124478159274122) (lf 1080973869248479296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960523) (lf 747672312182259720) (lf 7449960523) (lf 7449960523))) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (node (lf 133602945179827) (lf 1135026963804553306) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007189) (lf 9150593986731289870426) (lf 2007189) (lf 2007189)) (node (lf 13724936103172250681444) (lf 93467883945996) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893321) (lf 89619861864464) (lf 10268893321) (lf 10268893321)) (node (lf 66524279119897) (lf 8855256894083166552088) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555816989) (lf 122605479493652) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255266907) (lf 9003001981259928535060) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 108862791794726) (lf 4630683653)) (node (lf 8191210140627507527822) (lf 1135014320159031342) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486189767) (lf 1116988373153087534) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443580645) (lf 15570108511) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140957189) (lf 3195205) (lf 134153572876356) (lf 1140957189)) (node (lf 7181131819) (lf 136352529055808) (lf 7181131819) (lf 7181131819)) (node (lf 121509793849485) (lf 1117012562409111616) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016824881924623630630988) (lf 828737105475076104) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 702640711002193936) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1004393985495842824) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 111060070252556) (lf 2023543) (lf 2023543))) (node (node (lf 6107127827) (lf 878297595049787416) (lf 6107127827) (lf 6107127827)) (node (lf 11585104751532957909018) (lf 9150485864056349065240) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353243) (lf 14966161444) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558109) (lf 909820588183601188) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 107763548586026) (lf 11208302727)) (node (lf 15100813465) (lf 1116991671687995444) (lf 15100813465) (lf 15100813465)) (node (lf 128106595147973) (lf 8265060178308352278580) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 7305541231908302716936) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095555379338) (lf 3391821) (lf 990900776921169990) (lf 918820095555379338)) (node (lf 164933992267788) (lf 963882483530252364) (lf 164933992267788) (lf 164933992267788)) (node (lf 113813078204559) (lf 9150566955237920948296) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 127552476479496) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516339626117) (lf 3539321) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 1008885487811166224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950537) (lf 1004384090159480844) (lf 16711950537) (lf 16711950537)) (node (lf 66528440393833) (lf 909808493555646484) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944730714125) (lf 1008895936929988632) (lf 15944730714125) (lf 15944730714125)) (node (lf 12483723420) (lf 9298140881439586730008) (lf 12483723420) (lf 12483723420)) (node (lf 1826911) (lf 1004413778987139114) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 101162317971492) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 155659) (lf 1827007) (lf 15570108452) (lf 155659)) (node (lf 14832345237) (lf 927848736091652124) (lf 14832345237) (lf 14832345237)) (node (lf 614467) (lf 7527172387765978988572) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1004418177973239864) (lf 942187) (lf 942187))) (node (node (lf 84122371432581) (lf 3522857) (lf 134152364916786) (lf 84122371432581)) (node (lf 56628540137479) (lf 107214866481210) (lf 56628540137479) (lf 56628540137479)) (node (lf 99740291233317385788735498) (lf 1080963973643763766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899593) (lf 909801896485879816) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10035172900632860393480) (lf 3391835) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1966224) (lf 1008923977362178134) (lf 1966224) (lf 1966224)) (node (lf 2007251) (lf 9150666036628746534988) (lf 2007251) (lf 2007251)) (node (lf 16443662547) (lf 9395535884) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 102265520676922) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 783709902341521432) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 122605478903828) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018089) (lf 882786898073387028) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1335443) (lf 17249018097) (lf 8560054953404329705510) (lf 1335443)) (node (lf 1319055) (lf 918829992434565166) (lf 1319055) (lf 1319055)) (node (lf 13758931077) (lf 9298122869240100470812) (lf 13758931077) (lf 13758931077)) (node (lf 8929278100447367282850) (lf 1004423676470984774) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3391803) (lf 990893080339775544) (lf 10403029131)) (node (lf 7046897701) (lf 113262784528448) (lf 7046897701) (lf 7046897701)) (node (lf 42336231399437) (lf 963882476215304256) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 7453250292487068925960) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570256915) (lf 3228003) (lf 5570256915) (lf 5570256915)) (node (lf 8929061901273753084066) (lf 1117015863829921888) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 7453313345080875483148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805780629) (lf 918841536031588368) (lf 10805780629) (lf 10805780629)) (node (lf 8120639513) (lf 8264979098121896673304) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057741) (lf 122607492284452) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599019) (lf 828753594659684388) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 134151559610406) (lf 13221568645)) (node (lf 4362346525) (lf 900827139937992756) (lf 4362346525) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 7527091336166825705524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1826924) (lf 1892455) (lf 1892455))) (node (node (lf 5167620109) (lf 3342661) (lf 111063962566726) (lf 5167620109)) (node (lf 129204361715851) (lf 927851487487967304) (lf 129204361715851) (lf 129204361715851)) (node (lf 112713499443340) (lf 1117024657037197376) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449960527) (lf 882780301003620360) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182728842672787832836) (lf 3539313) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11363716797751741415444) (lf 8264843985735028801552) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2040023) (lf 1004403881100640264) (lf 2040023) (lf 2040023)) (node (lf 8121147447) (lf 120955675049996) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957988797898440714) (lf 837759151089598488) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16845856947) (lf 8043699234030272217112) (lf 16845856947) (lf 16845856947)) (node (lf 139103053766813) (lf 1004410480183771174) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619420) (lf 93465736462372) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 111062083518506) (lf 11208417415)) (node (lf 303139) (lf 100066497396790) (lf 303139) (lf 303139)) (node (lf 15638012101) (lf 8265069185507607035956) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 666607514057605128) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 3408207) (lf 13556875338) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 1080976071694614604) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998018190) (lf 9298167929425630068808) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242088) (lf 8560235080896750436360) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8265060158517142978576) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867253129368) (lf 1004396184787566604) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 1044916484390027284) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10477894764999764770828) (lf 1134996726496591896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138550948823196) (lf 9298239960631389061144) (lf 138550948823196) (lf 138550948823196)) (node (lf 778319) (lf 1004418177033715754) (lf 778319) (lf 778319)) (node (lf 974911) (lf 945863679390810148) (lf 974911) (lf 974911))))) (node (node (node (node (lf 1106053) (lf 8658067569) (lf 1044950569250865188) (lf 1106053)) (node (lf 270359) (lf 1008895937198424092) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 9150485866255372320796) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1004411581708681284) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3408175) (lf 107764488110136) (lf 7379382255801213173892)) (node (lf 819750800901554310) (lf 963872585778118714) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 8265060179407863906358) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080992019110461640) (lf 1044909887320260616) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1224996691971768328) (lf 3244381) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 63225878470707) (lf 1135024764781297750) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443400389) (lf 9298140911126400680014) (lf 16443400389) (lf 16443400389)) (node (lf 16846315731) (lf 6272640659568023879692) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759285257) (lf 113262784528419) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 6715425574329711493144) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675210) (lf 1004400583371014164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 9002902902068126203924) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 872488965) (lf 3187075) (lf 801732000385220646) (lf 872488965)) (node (lf 1269903) (lf 981880387217866798) (lf 1269903) (lf 1269903)) (node (lf 56630687899719) (lf 9298140883638609985564) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 14966931530) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3375425) (lf 7748524331441874059332) (lf 11476885643)) (node (lf 1333122666856742920) (lf 119859854393408) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 59929625468997) (lf 1117004865827602496) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930667) (lf 765686710691774472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1117024662070427760) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 122604673818632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 7453367388276404027404) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715631349897) (lf 1008895936393117712) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614280857) (lf 927825091357048856) (lf 136901614280857) (lf 136901614280857)) (node (lf 12839492374438441861196) (lf 122609103093796) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846315707) (lf 945847186716147748) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1105927) (lf 3490065) (lf 97867943788586) (lf 1105927)) (node (lf 6509830169) (lf 963877534721294388) (lf 6509830169) (lf 6509830169)) (node (lf 57729259987013) (lf 918833285130879028) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1099000918718709842) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3375433) (lf 9002920943954426413126) (lf 112710479093899)) (node (lf 1053944578863022218) (lf 1008916278633300040) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197556295) (lf 7896125307828606435400) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 8117459179931387346952) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182836931263069331460) (lf 3309941) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16443154611) (lf 7527082309176361648144) (lf 16443154611) (lf 16443154611)) (node (lf 16711868617) (lf 1004413776705437704) (lf 16711868617) (lf 16711868617)) (node (lf 16712130791) (lf 990868891083964428) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 900827138058944536) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 9298077831044803428376) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218701) (lf 11140849702) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599005) (lf 990889780730806308) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1122313) (lf 3359007) (lf 11409391658) (lf 1122313)) (node (lf 1368227) (lf 927848737836482614) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 9150566944242804670516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642341) (lf 7453151213295266594824) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301985295) (lf 3162451) (lf 120960372670546) (lf 5301985295)) (node (lf 16040452267) (lf 1135019269370642508) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 8265069198701746569292) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200706664) (lf 9003001974662858768392) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3691175955) (lf 3359103) (lf 3691175955) (lf 3691175955)) (node (lf 135801968418983) (lf 9150566924451595370512) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278171) (lf 1004403881369075724) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554793) (lf 747678909252026388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86322065875085) (lf 810737553593761820) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 8043591149838238384156) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 1004410480989077554) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1098986069003108388) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1597573) (lf 8658034785) (lf 1098999263142838308) (lf 1597573)) (node (lf 221199) (lf 1116999920441557020) (lf 221199) (lf 221199)) (node (lf 11953940561512800755778) (lf 8043699236229295472668) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990887) (lf 14966882372) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609028) (lf 3326259) (lf 909828287046959160) (lf 900803498022609028)) (node (lf 8486322024707295297670) (lf 1116994973108994106) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456770) (lf 8265060181606887161914) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 3375457) (lf 9731940489) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 1008926176385433690) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007261) (lf 8265123247394833252438) (lf 2007261) (lf 2007261)) (node (lf 2007157) (lf 6789167508031340363788) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 878285499884830736) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 9150395792063801491480) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956382669815962) (lf 1004413777510744084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 127553281785876) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 7305793449980110340134) (lf 1409392645)) (node (lf 1564823) (lf 1080959579020197934) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 9298239962830412316700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 14093639762) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3506497) (lf 909834884116725828) (lf 1155085)) (node (lf 3959808043) (lf 123158389325888) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601153092) (lf 1117005965339246656) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8389533805) (lf 801715507710803976) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 3211631) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 684626312492679184) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650887) (lf 1004379691844468744) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461493) (lf 882782500026875916) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6789122479188201341064) (lf 1135014318145765392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1116994424628740248) (lf 1080947480969347096) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123709890977997) (lf 1826852) (lf 123709890977997) (lf 123709890977997)) (node (lf 9298289549712696230074) (lf 801734195516096548) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4764852231) (lf 3293461) (lf 101166478721066) (lf 4764852231)) (node (lf 10805813401) (lf 1008913530995081268) (lf 10805813401) (lf 10805813401)) (node (lf 1477220814650114056) (lf 9150485879449511854132) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638257863) (lf 6124949611188743929864) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 3162443) (lf 13288439878) (lf 112710479093893)) (node (lf 7315218445) (lf 1135017068199903304) (lf 7315218445) (lf 7315218445)) (node (lf 12322848423038629232654) (lf 9150503904843137646664) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943823) (lf 8560199052099731406856) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321931657349) (lf 3424633) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098979476296319124) (lf 8264961079325340647440) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843353) (lf 105012488142856) (lf 1843353) (lf 1843353)) (node (lf 16577781943) (lf 765693303332306964) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 963859940656201752) (lf 14698111115) (lf 14698111115)) (node (lf 12550840477) (lf 9150548914451132366872) (lf 12550840477) (lf 12550840477)) (node (lf 14832738461) (lf 122606687453222) (lf 14832738461) (lf 14832738461)) (node (lf 16980549853) (lf 882806686598234148) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4899020805) (lf 3490079) (lf 828760195219259442) (lf 4899020805)) (node (lf 303109) (lf 981891933365026870) (lf 303109) (lf 303109)) (node (lf 58829979623499) (lf 9150666023434607001652) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161865) (lf 666607518889443336) (lf 7584161865) (lf 7584161865))) (node (node (lf 13892722831) (lf 3293523) (lf 14764834908) (lf 13892722831)) (node (lf 131403384971407) (lf 981897981551394894) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512451469747699730) (lf 9298122895628379537484) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1990771) (lf 81373255860236) (lf 1990771) (lf 1990771))) (node (node (lf 10268893319) (lf 3506559) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 9298275985030361579536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 1004413776973873164) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456441) (lf 9002776801278559600660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832345243) (lf 878304192388087836) (lf 14832345243) (lf 14832345243)) (node (lf 1564847) (lf 900805692213428252) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695200) (lf 1004418177570586674) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 1044943972181000228) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 155653) (lf 2023615) (lf 111057922768932) (lf 155653)) (node (lf 14832378013) (lf 918820090991108124) (lf 14832378013) (lf 14832378013)) (node (lf 1597507) (lf 1008892084880932892) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 1004413779926663224) (lf 942183) (lf 942183))) (node (node (lf 79791760533807327459983364) (lf 3424553) (lf 120958225186866) (lf 79791760533807327459983364)) (node (lf 6912598055) (lf 1135007172595253302) (lf 6912598055) (lf 6912598055)) (node (lf 99739700883462732043010058) (lf 900819985864589366) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 828737101985251336) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892968591) (lf 3473751) (lf 990907373990936658) (lf 13892968591)) (node (lf 1966254) (lf 1135020368882270286) (lf 1966254) (lf 1966254)) (node (lf 8929206034056095482002) (lf 8855446073854818779212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 882782497342259212) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 107214463729699) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558581) (lf 8264843990133075312664) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 122604942622732) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114409) (lf 101165002326036) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1204363) (lf 17249050873) (lf 6789167522324991524902) (lf 1204363)) (node (lf 86441664369572614215221262) (lf 95668450885678) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758963909) (lf 9298086840443081441308) (lf 13758963909) (lf 13758963909)) (node (lf 1925283) (lf 13288333382) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3506487) (lf 134152767569976) (lf 5033517067)) (node (lf 7046897703) (lf 112161125400640) (lf 7046897703) (lf 7046897703)) (node (lf 1679437) (lf 1117002666804314176) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 6567806576947399835656) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 102816485367955) (lf 1135026965952036954) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443482309) (lf 9298167939321234718810) (lf 16443482309) (lf 16443482309)) (node (lf 13724918087124272316468) (lf 97865930522636) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12416393367) (lf 79169334018064) (lf 12416393367) (lf 12416393367)) (node (lf 4362543129) (lf 9150404799263056248856) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605901) (lf 1099000914557960212) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255266875) (lf 9003056024455457079316) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 111061815083046) (lf 4630814725)) (node (lf 1318945) (lf 819754099167117364) (lf 1318945) (lf 1318945)) (node (lf 113812943986823) (lf 7527172397661583638574) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241477) (lf 15571083368) (lf 15638241477) (lf 15638241477))) (node (node (lf 1946296333) (lf 3227973) (lf 8560280149878373056580) (lf 1946296333)) (node (lf 90068884532267569981440010) (lf 138549404860480) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1135026961187029056) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496403) (lf 3457393) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 7526974222785304559632) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 860280996443275272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 8117477196528920117260) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959644171) (lf 878300893584719896) (lf 3959644171) (lf 3959644171)) (node (lf 11585104751532957843482) (lf 9298059816646293913624) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853149) (lf 134155384815652) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 11408850980) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 882798992701292586) (lf 13355786375)) (node (lf 15100813457) (lf 1116999922052169780) (lf 15100813457) (lf 15100813457)) (node (lf 110514274869385) (lf 8855355988668131672116) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 76974940848136) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095354028164) (lf 3457357) (lf 1044943972449714246) (lf 918820095354028164)) (node (lf 164933992218636) (lf 981896882039767116) (lf 164933992218636) (lf 164933992218636)) (node (lf 1071978770998051014) (lf 9298140907827865796680) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 9127690248) (lf 1974385) (lf 1974385))) (node (node (lf 12147990677) (lf 3187075) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957927) (lf 1116971880478670864) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101141145) (lf 122604942032908) (lf 15101141145) (lf 15101141145)) (node (lf 66528306077753) (lf 9932406804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237069845) (lf 1008913529116033048) (lf 51129237069845) (lf 51129237069845)) (node (lf 16912957620) (lf 9150593950447406153752) (lf 16912957620) (lf 16912957620)) (node (lf 794719) (lf 12819185706) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 891820483057057828) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 286739) (lf 9445859000902036996286) (lf 884772) (lf 286739)) (node (lf 14832345229) (lf 963877533110681628) (lf 14832345229) (lf 14832345229)) (node (lf 680003) (lf 8043681221830785957916) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 105015709368376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3309867) (lf 9003001997752602951730) (lf 110510650499205)) (node (lf 88859811120685952352403462) (lf 900822190994817082) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 1116992771199598646) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 9127100424) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1224988445433233416) (lf 3473755) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466419) (lf 1080981571400237142) (lf 1466419) (lf 1466419)) (node (lf 1728661) (lf 9298239989218691383372) (lf 1728661) (lf 1728661)) (node (lf 16443662515) (lf 1044912086343516172) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 10939293760) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 7527055291976643887128) (lf 4362543159) (lf 4362543159)) (node (lf 138003407855819) (lf 747678908379611156) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 7453376399873705295892) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597587) (lf 17248952545) (lf 765703203366191142) (lf 1597587)) (node (lf 1564833) (lf 918841538044854318) (lf 1564833) (lf 1564833)) (node (lf 8412634141899923931268) (lf 8265123215508996046876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 122608834936902) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3440955) (lf 1044936275868319800) (lf 11476770955)) (node (lf 7046733833) (lf 117658683621440) (lf 7046733833) (lf 7046733833)) (node (lf 59929625469003) (lf 981896874993221696) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 93467615510536) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570453523) (lf 3260771) (lf 5570453523) (lf 5570453523)) (node (lf 8929043885775664726162) (lf 1117015865977405536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 9298240000213807661152) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549875) (lf 101164465455116) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715094446217) (lf 927848735286345744) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 9150422813661565763608) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555702301) (lf 122607894986788) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599003) (lf 882796790993436708) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 8560280133385698639910) (lf 10000375941)) (node (lf 6509830173) (lf 918841538447507508) (lf 6509830173) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 9150404814656219037748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 16375513183) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000833945388945089052676) (lf 3162439) (lf 7748542346939895201862) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 963880284506996808) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960038027404) (lf 1135039055815114816) (lf 120960038027404) (lf 120960038027404)) (node (lf 7449960495) (lf 7453376393276635529224) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182836931263069331474) (lf 3178869) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12416622771) (lf 9150287701274697891856) (lf 12416622771) (lf 12416622771)) (node (lf 1761433) (lf 882810539452432392) (lf 1761433) (lf 1761433)) (node (lf 7986896983) (lf 127552744914956) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537361555) (lf 878304192119652376) (lf 10537361555) (lf 10537361555)) (node (lf 12550758555) (lf 8265060162915189489688) (lf 12550758555) (lf 12550758555)) (node (lf 15101305037) (lf 1004411579695415334) (lf 15101305037) (lf 15101305037)) (node (lf 14020102025499227553884) (lf 1098971775351734308) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 115460130095146) (lf 13355901063)) (node (lf 319523) (lf 107214598045750) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 9150512901047276126260) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642343) (lf 6272559592575707807752) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301739535) (lf 3457359) (lf 134153975529546) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 1080976073842098252) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 9298239987019668127816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 945830695786921992) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1677910035) (lf 3416479) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669479) (lf 8265105194513416765456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 860285394758287372) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 81371108507668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127537679366701088780) (lf 1135014318682636312) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16912908444) (lf 9298275989428408090648) (lf 16912908444) (lf 16912908444)) (node (lf 1843423) (lf 122606955888682) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 990899676335603748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1138821) (lf 8658067553) (lf 1098993765584617508) (lf 1138821)) (node (lf 270351) (lf 1008913529384468508) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 9298059818845317169180) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 909834881834975295) (lf 1876163) (lf 1876163))) (node (node (lf 900799099506311300) (lf 3162419) (lf 882806689282687032) (lf 900799099506311300)) (node (lf 1035927981531652258) (lf 981891933633462330) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221707) (lf 1008908577555349562) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117020816129425608) (lf 74774038741000) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731956877) (lf 3277149) (lf 9731956877) (lf 9731956877)) (node (lf 92484965266054652776169490) (lf 1135024762163740739) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14161584277) (lf 9150593980134220103758) (lf 14161584277) (lf 14161584277)) (node (lf 16846315699) (lf 91268860657676) (lf 16846315699) (lf 16846315699))) (node (node (lf 84626873552489231146975240) (lf 117660831105059) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639543) (lf 810731500105793560) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 1004403881905946644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 111060607123476) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 101166210285606) (lf 1409359877)) (node (lf 1564827) (lf 981891932828155950) (lf 1564827) (lf 1564827)) (node (lf 47833655336967) (lf 8855446047466539712540) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258149) (lf 1004418179181199434) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624369291) (lf 3408193) (lf 891820485607211076) (lf 13624369291)) (node (lf 1333122668064718856) (lf 123151745286179) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 51132458639373) (lf 1135019264605519936) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792478797) (lf 9002776794681489833992) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 1135039058432458864) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248573974) (lf 14965792804) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028021) (lf 107761535320076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805780617) (lf 1008913528579162128) (lf 10805780617) (lf 10805780617)) (node (lf 101717040857240) (lf 963853888912883736) (lf 101717040857240) (lf 101717040857240)) (node (lf 12839366271999406604316) (lf 516132) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16846250203) (lf 990883183660941348) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1006706695) (lf 3522833) (lf 9002812842170206535722) (lf 1006706695)) (node (lf 4362346513) (lf 981883685752750132) (lf 4362346513) (lf 4362346513)) (node (lf 40136939708425) (lf 1116991671687970868) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 134155384815724) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 3424585) (lf 115462009143366) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 1008916280780783688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43435743043599) (lf 8043699260418551283784) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 891787500258377736) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573461) (lf 8264952072126085890064) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430052505) (lf 9127583752) (lf 14430052505) (lf 14430052505)) (node (lf 16712130775) (lf 1044912086612508684) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 918823944382414872) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 9150512885654113337368) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890863261) (lf 14966636582) (lf 123709890863261) (lf 123709890863261)) (node (lf 141304224719069) (lf 1044932977064558628) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1677795335) (lf 3408159) (lf 134151828045866) (lf 1677795335)) (node (lf 1400995) (lf 963870386754863158) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 9298140896832749518900) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 81372987424776) (lf 8121032805) (lf 8121032805))) (node (node (lf 9731956875) (lf 3195219) (lf 127557442535506) (lf 9731956875)) (node (lf 11745419407) (lf 963883580894396494) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 8043744298613848326220) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194345) (lf 1044909887589253128) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838659603) (lf 3383707) (lf 5838659603) (lf 5838659603)) (node (lf 135801968418967) (lf 9298140877041540218896) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694859) (lf 882810539720867852) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130805) (lf 6567806583544469602324) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361557) (lf 878300893853155356) (lf 10537361557) (lf 10537361557)) (node (lf 516143) (lf 8264952078723155656732) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1004411580500721714) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 909835981346619428) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138823) (lf 8658034753) (lf 127550597431332) (lf 1138823)) (node (lf 516123) (lf 1134996726765027356) (lf 516123) (lf 516123)) (node (lf 11953832472922519257092) (lf 8265060165114212745244) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892547) (lf 1004418178778546244) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3424565) (lf 115461069619256) (lf 1138699)) (node (lf 3825524773) (lf 1116999922454822970) (lf 3825524773) (lf 3825524773)) (node (lf 8043708269824413548682) (lf 918844280247222336) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449976939) (lf 91268592222216) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805715085) (lf 3408225) (lf 10805715085) (lf 10805715085)) (node (lf 92487031319406406267060242) (lf 1080983768276009050) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1810581) (lf 9298140915524447191126) (lf 1810581) (lf 1810581)) (node (lf 68727597867123) (lf 7231889365801174908940) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101715094462613) (lf 878287698908119056) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023605) (lf 819738699360550936) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 9932890132) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 9932996628) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 7453367402570055188518) (lf 2483134469)) (node (lf 1826967) (lf 1116988376039227438) (lf 1826967) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 9298275991627431346204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 14966997074) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140957195) (lf 3522881) (lf 120959433146436) (lf 1140957195)) (node (lf 3154468875) (lf 131952334995520) (lf 3154468875) (lf 3154468875)) (node (lf 12249052438445024641036) (lf 1008923970718318656) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584194637) (lf 9002812823478508863496) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 64324987412517) (lf 7526956208386795044880) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430036119) (lf 666607518017028104) (lf 14430036119) (lf 14430036119)) (node (lf 16980549813) (lf 108861046964236) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 734172511369134104) (lf 1269787) (lf 1269787)) (node (lf 136351858475160) (lf 1116976278525181976) (lf 136351858475160) (lf 136351858475160)) (node (lf 139103322218715) (lf 122609640030244) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 828755793682972708) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 8117396148228301717546) (lf 4765048839)) (node (lf 10805813393) (lf 1080971125033140276) (lf 10805813393) (lf 10805813393)) (node (lf 1477237857281687560) (lf 7600977391653600460852) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15638257831) (lf 6272523563778688778248) (lf 15638257831) (lf 15638257831))) (node (node (lf 702640716170477700) (lf 3244363) (lf 134153707094086) (lf 702640716170477700)) (node (lf 7315169293) (lf 1135017070347386952) (lf 7315169293) (lf 7315169293)) (node (lf 12322920488879339945998) (lf 9298077857433082495048) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 909801898767892488) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537345173) (lf 3449251) (lf 10537345173) (lf 10537345173)) (node (lf 1499191) (lf 837748699823554576) (lf 1499191) (lf 1499191)) (node (lf 2040009) (lf 122604674187272) (lf 2040009) (lf 2040009)) (node (lf 16577650871) (lf 801722100888141844) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 963877532842246168) (lf 14698373275) (lf 14698373275)) (node (lf 16980074677) (lf 9298122867041077215256) (lf 16980074677) (lf 16980074677)) (node (lf 16980353181) (lf 1099000915765919782) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975708) (lf 891813885987192868) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1677860873) (lf 3522847) (lf 7453367409167124955186) (lf 1677860873)) (node (lf 827429) (lf 1008906383028650038) (lf 827429) (lf 827429)) (node (lf 50032947060747) (lf 9298239976024551850036) (lf 50032947060747) (lf 50032947060747)) (node (lf 8121032777) (lf 9002677715489687502856) (lf 8121032777) (lf 8121032777))) (node (node (lf 11745222795) (lf 3342675) (lf 134155183489116) (lf 11745222795)) (node (lf 131403384938639) (lf 1008919577168183374) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512453668770955282) (lf 8265123241897275113548) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679251) (lf 666609717912698892) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282175639) (lf 3539327) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 702645109048705048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104575551798932480008470554) (lf 9396019212) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130745) (lf 7305712375291212873748) (lf 16712130745) (lf 16712130745))) (node (node (lf 88521223348365) (lf 89620667170844) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047669792) (lf 918820090991345692) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 12987084341976450695200) (lf 122607492759602) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 108858899480612) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 286725) (lf 1958111) (lf 14093533220) (lf 286725)) (node (lf 10537312397) (lf 918820090991370268) (lf 10537312397) (lf 10537312397)) (node (lf 565315) (lf 1116978477548437532) (lf 565315) (lf 565315)) (node (lf 843843) (lf 12348809272) (lf 843843) (lf 843843))) (node (node (lf 84122371432583) (lf 3457321) (lf 127555295051826) (lf 84122371432583)) (node (lf 3691307015) (lf 1135014320695902262) (lf 3691307015) (lf 3691307015)) (node (lf 99740291179273090748661770) (lf 927841584031465526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 882780298319003656) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600842263877932630150) (lf 3490135) (lf 1044956067077619804) (lf 7600842263877932630150)) (node (lf 16107552912) (lf 981902377450422358) (lf 16107552912) (lf 16107552912)) (node (lf 1810643) (lf 9150593979034708475980) (lf 1810643) (lf 1810643)) (node (lf 16577896691) (lf 891789696731217932) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 107214597963811) (lf 14429642887) (lf 14429642887)) (node (lf 3825655861) (lf 9150287705672744402968) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439131) (lf 1098983321835044876) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 828743702544842772) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335435) (lf 17249050865) (lf 7231889380094826070054) (lf 1335435)) (node (lf 1319067) (lf 107214061174830) (lf 1319067) (lf 1319067)) (node (lf 15369576645) (lf 8043744272225569259548) (lf 15369576645) (lf 15369576645)) (node (lf 1990851) (lf 14966898758) (lf 1990851) (lf 1990851))) (node (node (lf 80396297311661228071944203) (lf 3522871) (lf 945857084065988664) (lf 80396297311661228071944203)) (node (lf 7046750217) (lf 112163272884288) (lf 7046750217) (lf 7046750217)) (node (lf 51132458688581) (lf 1135017065582231616) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 6789167505832317108232) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3539297) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 1080987066810892384) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443285653) (lf 9298239996915272777818) (lf 16443285653) (lf 16443285653)) (node (lf 13724936101522781798452) (lf 7231952416195958210572) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88520954912905) (lf 107212047908880) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120705081) (lf 837753097870065688) (lf 8120705081) (lf 8120705081)) (node (lf 51133398229021) (lf 122606686879780) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 765703198936973348) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 9463472261) (lf 3457291) (lf 127554489745446) (lf 9463472261)) (node (lf 2214830105) (lf 98966985769012) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489772093634) (lf 9150593962542034059310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 1564780) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3260741) (lf 990899677409542212) (lf 42333143965709)) (node (lf 102816082649227) (lf 138551552344128) (lf 102816082649227) (lf 102816082649227)) (node (lf 120960038027460) (lf 1117015860944044096) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211023) (lf 107761266884616) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944596496389) (lf 3482023) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 7895909104260166680592) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843415) (lf 1004396184519131144) (lf 1843415) (lf 1843415)) (node (lf 8121147495) (lf 909804097791148044) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107127819) (lf 819744752580083736) (lf 6107127819) (lf 6107127819)) (node (lf 12550824107) (lf 7600977376260437671960) (lf 12550824107) (lf 12550824107)) (node (lf 139103053766861) (lf 1004400584578973734) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672658419804) (lf 990885382684229668) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208351879) (lf 3326235) (lf 108863060230186) (lf 11208351879)) (node (lf 1008894837687255184) (lf 1135014320561684532) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15638012103) (lf 9150503893848021368884) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 8559919828922833928200) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095555379332) (lf 3490125) (lf 120959835799626) (lf 918820095555379332)) (node (lf 1433647) (lf 1008918477656555596) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 8855446071655795523656) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946281) (lf 134149546344456) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925125) (lf 3219847) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957911) (lf 1134986279256588304) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950489) (lf 1004393985764278284) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515496) (lf 945837291111481364) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51129505521685) (lf 1080971123154092056) (lf 51129505521685) (lf 51129505521685)) (node (lf 138550948823196) (lf 9298167903037351002136) (lf 138550948823196) (lf 138550948823196)) (node (lf 778331) (lf 11409285162) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 909834881834975268) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 548883) (lf 2105473) (lf 16375513124) (lf 548883)) (node (lf 8117288054694580748428) (lf 981874339434151964) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 8265042150715703230492) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 122607895412792) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 3391789) (lf 9003056040948131495986) (lf 110511187435657)) (node (lf 100617059360903) (lf 900827140340645946) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206509478091) (lf 7527172402059630149686) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150666052579048063176) (lf 945830694041714696) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1224996691971784716) (lf 3490139) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 32439284441139) (lf 1117010366271782998) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832787653) (lf 8265105228598277226574) (lf 14832787653) (lf 14832787653)) (node (lf 16577880275) (lf 76973061996556) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 109964249595939) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 8264925054926368129048) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 1004393986301149204) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018041) (lf 108861583835156) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 7158066364012550996100) (lf 1157563659344281824) (lf 9002776811174164250662) (lf 7158066364012550996100)) (node (lf 1826977) (lf 927837191689322542) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 8855419025868775440412) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1099000917913403462) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3506491) (lf 7453376426261984362564) (lf 13624254603)) (node (lf 7046897673) (lf 117660831105088) (lf 7046897673) (lf 7046897673)) (node (lf 51132458688525) (lf 1008918473160097856) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 8117333079141820743688) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 8929061900174174208146) (lf 1135030262339436640) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104422856248672326) (lf 9298276029010826690656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664576181) (lf 828739304498331660) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268876937) (lf 963877532305375248) (lf 10268876937) (lf 10268876937)) (node (lf 136901614297269) (lf 900803493190172696) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057693) (lf 122608700391460) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 891803990382395428) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3440913) (lf 1044926380263669798) (lf 13221601413)) (node (lf 2214797329) (lf 927840490224205876) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 9150422829054728552500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 16376389748) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720907) (lf 3211591) (lf 8117477228414757322822) (lf 86321394720907)) (node (lf 1053944579064422562) (lf 981894680869027912) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 990904631520952460) (lf 1135043453861691456) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 108860778528776) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 3228021) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025331) (lf 9297861653864642740240) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101255881) (lf 1004410478170505224) (lf 15101255881) (lf 15101255881)) (node (lf 7986667575) (lf 9396125708) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 89620398735384) (lf 10537361547) (lf 10537361547)) (node (lf 16845856939) (lf 8855355973274968883224) (lf 16845856939) (lf 16845856939)) (node (lf 16980386013) (lf 1004413778718703654) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245789) (lf 891810587452260388) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 120957688315946) (lf 13356032135)) (node (lf 352291) (lf 900827140072210486) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 9150548929844295155764) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032807) (lf 6567707497755597504520) (lf 8121032807) (lf 8121032807))) (node (node (lf 5301723147) (lf 3490127) (lf 990902975944425546) (lf 5301723147)) (node (lf 11745452199) (lf 1117004870861127756) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 9298276015816687157320) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723052) (lf 8560280116893024223240) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3691192343) (lf 3506557) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669463) (lf 9298122862643030704144) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278219) (lf 1004400582834143244) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 6272640663966070390804) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10478164982626875818004) (lf 783715955829489692) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 532543) (lf 7527055294175667142684) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 1099000916034355242) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 1044942872669356068) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 1044956066809085988) (lf 1204357)) (node (lf 516129) (lf 1080953531236483100) (lf 516129) (lf 516129)) (node (lf 1613893) (lf 7600977378459460927516) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1004413780731969604) (lf 1876131) (lf 1876131))) (node (node (lf 900803497552822404) (lf 3277107) (lf 108863999754296) (lf 900803497552822404)) (node (lf 1035923583015338118) (lf 1008908582051905594) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 1116994970222854202) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465800) (lf 1098953083654012936) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9731956873) (lf 3342685) (lf 9731956873) (lf 9731956873)) (node (lf 92487031319406406334308386) (lf 1135024766928781398) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443400341) (lf 9298167932724164952142) (lf 16443400341) (lf 16443400341)) (node (lf 16309182643) (lf 8560036924712169029644) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428900450345598996) (lf 119859854393379) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 7379508360984463310872) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 1004410478975811604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615731) (lf 909808495837659156) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 8117396146029278461990) (lf 2483101701)) (node (lf 1826971) (lf 1008901984982138926) (lf 1826971) (lf 1826971)) (node (lf 56630687948871) (lf 9150593952646429409308) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 122609103372362) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3440961) (lf 111063828348996) (lf 13624500363)) (node (lf 1333122668064702472) (lf 123156241842240) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 59928551661581) (lf 981897974504865856) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501035) (lf 97865662087176) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013723795) (lf 3178861) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 1135039060579942512) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038389123694614) (lf 122606687084582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 8117450174931155845132) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416458905) (lf 1080971122617221136) (lf 12416458905) (lf 12416458905)) (node (lf 136351858475188) (lf 981868287690801176) (lf 136351858475188) (lf 136351858475188)) (node (lf 12839492374438441861148) (lf 1564708) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 91266713174052) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 7231952432688632627242) (lf 2617319431)) (node (lf 6509830161) (lf 981891933230809140) (lf 6509830161) (lf 6509830161)) (node (lf 57729259986953) (lf 7527172400960118521908) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 5460866824533992112136) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 3457353) (lf 120959567364166) (lf 112709673787525)) (node (lf 2885984269) (lf 1080973874818842696) (lf 2885984269) (lf 2885984269)) (node (lf 61028197523471) (lf 8265060189303468556360) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194319) (lf 111059801817096) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876947) (lf 3375481) (lf 10268876947) (lf 10268876947)) (node (lf 12416622741) (lf 9150395787665754980368) (lf 12416622741) (lf 12416622741)) (node (lf 1843401) (lf 14966390792) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 1098955282677858316) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 918841536568459288) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 9298086838244058185752) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 1004418176765280294) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050869) (lf 97863783039012) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 40133852209159) (lf 3440927) (lf 8560280135584721895466) (lf 40133852209159)) (node (lf 1466531) (lf 963877534855512118) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 9150593965840568942644) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 8117233999950018412552) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956871) (lf 3227987) (lf 14093746258) (lf 9731956871)) (node (lf 16040452263) (lf 963883583041880142) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668972421186) (lf 8265105227498765598796) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17248952553) (lf 1098953083654602760) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838921751) (lf 3408255) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 9150593946049359642640) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 1004411577950584844) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554745) (lf 93468420816916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361549) (lf 819744752848519196) (lf 10537361549) (lf 10537361549)) (node (lf 1564859) (lf 9150395794262824747036) (lf 1564859) (lf 1564859)) (node (lf 1585337444088922204) (lf 1004413779524010034) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105535) (lf 13288128548) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204359) (lf 8657969249) (lf 1099005860212703268) (lf 1204359)) (node (lf 188431) (lf 1135014318951071772) (lf 188431) (lf 188431)) (node (lf 97926681079912863791333380) (lf 8855355975473992138780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 122608700719172) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3359031) (lf 120958627840056) (lf 1006739467)) (node (lf 2617548809) (lf 1135014320964337722) (lf 2617548809) (lf 2617548809)) (node (lf 8634004080183119200394) (lf 981894675969933376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 8117315064743311228936) (lf 7315742795) (lf 7315742795))) (node (node (lf 10805715081) (lf 3440993) (lf 10805715081) (lf 10805715081)) (node (lf 102816619602099) (lf 1080983770423492698) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007237) (lf 9298167937122211463254) (lf 2007237) (lf 2007237)) (node (lf 68727597867109) (lf 7305676342096147333132) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893333) (lf 878300893047848976) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 7379517368183718068248) (lf 3825639449) (lf 3825639449)) (node (lf 53332555817037) (lf 14966489108) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255332443) (lf 134150351650836) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 107763280150566) (lf 4630618117)) (node (lf 1564815) (lf 1116999921649516590) (lf 1564815) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 819750793988456494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 14764728412) (lf 7852564517) (lf 7852564517))) (node (node (lf 1946263563) (lf 3547567) (lf 127556503011396) (lf 1946263563)) (node (lf 7181033515) (lf 131954482479168) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601153036) (lf 1135024762163740736) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389501029) (lf 101164197019656) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161436819) (lf 3375473) (lf 14161436819) (lf 14161436819)) (node (lf 64324987412501) (lf 8264825971336519286800) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650839) (lf 1004384089891045384) (lf 16577650839) (lf 16577650839)) (node (lf 16443547829) (lf 8560181039900245147660) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959660571) (lf 878287699444989976) (lf 3959660571) (lf 3959660571)) (node (lf 136351858458776) (lf 1134990677303099416) (lf 136351858458776) (lf 136351858458776)) (node (lf 123709890977949) (lf 122610311200804) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084845) (lf 882798990016725028) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 8560118005998136262698) (lf 9597689991)) (node (lf 15100813469) (lf 1116991671687872547) (lf 15100813469) (lf 15100813469)) (node (lf 1477237857281671176) (lf 7896125296833490157620) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040911047) (lf 6789032397843495747592) (lf 16040911047) (lf 16040911047))) (node (node (lf 7526974222789667537028) (lf 3260747) (lf 8560235114981610897478) (lf 7526974222789667537028)) (node (lf 164929563033612) (lf 927853684363739212) (lf 164929563033612) (lf 164929563033612)) (node (lf 12322920488879339913230) (lf 8265123239698251857992) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 115457848393736) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876933) (lf 3473785) (lf 10268876933) (lf 10268876933)) (node (lf 31339772796967) (lf 918813493921579024) (lf 31339772796967) (lf 31339772796967)) (node (lf 1646745) (lf 1099000913752653832) (lf 1646745) (lf 1646745)) (node (lf 9150697582724241866934) (lf 882786895388770324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 981874339165716504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980074653) (lf 8265123213309972791320) (lf 16980074653) (lf 16980074653)) (node (lf 139103053652125) (lf 1004400584847409194) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056891) (lf 12348489764) (lf 1056891) (lf 1056891)))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 107764085456946) (lf 40133852274697)) (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 9298276004821570879540) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820872) (lf 747672307484622856) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13892706443) (lf 3359063) (lf 15570141288) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 1008919579315667022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 8855419052257054507084) (lf 14698602707) (lf 14698602707)) (node (lf 7852679219) (lf 747674506507878412) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429659287) (lf 107212584542232) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651826838) (lf 7526974227183351070744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 14966423564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 97866467393556) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805813397) (lf 107212853215260) (lf 10805813397) (lf 10805813397)) (node (lf 1441222253865320504) (lf 927827290380304412) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1585337444088922144) (lf 1099000916571226162) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 1098987168514752548) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 155655) (lf 1958079) (lf 14764703780) (lf 155655)) (node (lf 121506572181645) (lf 918841536836894748) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 1134992876326354972) (lf 581699) (lf 581699)) (node (lf 843811) (lf 14966784056) (lf 843811) (lf 843811))) (node (node (lf 110510650499207) (lf 3506473) (lf 11946262578) (lf 110510650499207)) (node (lf 6912663591) (lf 102265520652346) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233316286277107722) (lf 1008906378532094006) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789388489) (lf 891787497707962376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (node (lf 16107552912) (lf 981902379597906006) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 9298167931624653324364) (lf 1728709) (lf 1728709)) (node (lf 16846332147) (lf 909804095509135372) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 100066497421366) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 9297861658262689251352) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139083) (lf 1099000914021089292) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114361) (lf 7748515297854340235284) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597579) (lf 17249050849) (lf 93469628776486) (lf 1597579)) (node (lf 1319063) (lf 900827139535339566) (lf 1319063) (lf 1319063)) (node (lf 15369609413) (lf 8265105201110486532124) (lf 15369609413) (lf 15369609413)) (node (lf 1990819) (lf 1004418178912763974) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3359035) (lf 8560280143281303289912) (lf 9597722763)) (node (lf 3825508361) (lf 113260637044800) (lf 3825508361) (lf 3825508361)) (node (lf 59928551710789) (lf 927853678659469376) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 7231889363602151653384) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3162467) (lf 5570207763) (lf 5570207763)) (node (lf 6863008549520194945170) (lf 1080987068958376032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269451923604) (lf 9298276025712291807322) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936103172250566708) (lf 7305739392490930634764) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 101715631349909) (lf 900827137522073616) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524816023577) (lf 7527109335172172431384) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 122606955348004) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 801731996492808228) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 11140956198) (lf 10000343173)) (node (lf 2214830097) (lf 107214463828020) (lf 2214830097) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 819754092523339828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134155989721284) (lf 884831) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 5167521805) (lf 3293509) (lf 1044942872938086468) (lf 5167521805)) (node (lf 129205167055019) (lf 918844288233209928) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 1135030259721961536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210991) (lf 8117450172732132589576) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004497941) (lf 3506545) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741530132) (lf 8043483056850111528976) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761481) (lf 1004400582565707784) (lf 1761481) (lf 1761481)) (node (lf 8121147479) (lf 115458116829196) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 878301993096364056) (lf 6107389979) (lf 6107389979)) (node (lf 12550824091) (lf 7896125281440327368728) (lf 12550824091) (lf 12550824091)) (node (lf 121510733389981) (lf 1004403883113906214) (lf 121510733389981) (lf 121510733389981)) (node (lf 14020102025499227619436) (lf 1044928579017981988) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 891806191956049962) (lf 13355835527)) (node (lf 1335331) (lf 837769597188259894) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 9298077846437966217268) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266164902) (lf 630578721870413832) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3359055) (lf 127556905664586) (lf 1171471)) (node (lf 61026049777679) (lf 1008918479804039244) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770998050958) (lf 9150593976835685220424) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 8117513223126915891208) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 7527172381168909221904) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711753881) (lf 860280996711710732) (lf 16711753881) (lf 16711753881)) (node (lf 113643749955258445950943288) (lf 990873288056274964) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237020685) (lf 1116999920173121560) (lf 51129237020685) (lf 51129237020685)) (node (lf 16912957596) (lf 9150666008041444212760) (lf 16912957596) (lf 16912957596)) (node (lf 778327) (lf 14966669354) (lf 778327) (lf 778327)) (node (lf 974959) (lf 13153894436) (lf 974959) (lf 974959))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 990907372917112868) (lf 77978150488493595035746308)) (node (lf 270363) (lf 981891931620196380) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 8855337961075482624028) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1099000916973879352) (lf 1925349) (lf 1925349))) (node (node (lf 684626317392527492) (lf 3359023) (lf 7453367412465659838520) (lf 684626317392527492)) (node (lf 127005875364007) (lf 927843788759089210) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455051) (lf 9150485880549023481910) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 990866690986508296) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1224996691971784712) (lf 3178845) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 32439284424723) (lf 1117010368419266646) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443482323) (lf 9298122896727891165262) (lf 16443482323) (lf 16443482323)) (node (lf 16577880243) (lf 1098955282677268492) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143619751945) (lf 112163272884259) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023607) (lf 9150368770466037219352) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 1004396185324437524) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712016057) (lf 7748524305053594992660) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1089541) (lf 3162371) (lf 97867675353126) (lf 1089541)) (node (lf 1269911) (lf 927848737299611694) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 9150566931048665137180) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 13556768842) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3350935) (lf 108864805060676) (lf 11476787339)) (node (lf 1333096278577676296) (lf 119857706909760) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 59928551710733) (lf 1080976068271767616) (lf 59928551710733) (lf 59928551710733)) (node (lf 1126030764498567338) (lf 8560054936911655288840) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10403094675) (lf 3342691) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 1135030264486920288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12617996332616565440534) (lf 9298276037806919712880) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028069) (lf 7305793435686459179020) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416393365) (lf 981891930814890000) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 918817891968090136) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718491165) (lf 122608834625572) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315739) (lf 11140382756) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 882786900221427845) (lf 3457297) (lf 1098969576329019430) (lf 882786900221427845)) (node (lf 4362346521) (lf 927848737702264884) (lf 4362346521) (lf 4362346521)) (node (lf 1646665) (lf 900818886352961588) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 122609640243282) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 3260743) (lf 8560199086184591867974) (lf 112709673787531)) (node (lf 1053937981793255562) (lf 981894683016511560) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120960037978252) (lf 7600977402648716738632) (lf 120960037978252) (lf 120960037978252)) (node (lf 110620845065368920025317422) (lf 7748524298456525225992) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182836931262867980292) (lf 3277173) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170901) (lf 810727102059282448) (lf 12148170901) (lf 12148170901)) (node (lf 15101255833) (lf 1004411577682149384) (lf 15101255833) (lf 15101255833)) (node (lf 16712130803) (lf 134149814779916) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 107212584779800) (lf 12550643867) (lf 12550643867)) (node (lf 16845856923) (lf 9150503878454858579992) (lf 16845856923) (lf 16845856923)) (node (lf 15101304989) (lf 12819152934) (lf 15101304989) (lf 15101304989)) (node (lf 16980599029) (lf 11945787428) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 127554758180906) (lf 7305658333200028598407)) (node (lf 417827) (lf 918841538581725238) (lf 417827) (lf 417827)) (node (lf 15638012041) (lf 8265123228703135580212) (lf 15638012041) (lf 15638012041)) (node (lf 7047274569) (lf 7305577260705321746440) (lf 7047274569) (lf 7047274569))) (node (node (lf 5301723143) (lf 3539279) (lf 1044946171472969802) (lf 5301723143)) (node (lf 11745452175) (lf 1135019264605519907) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 8043708269816829296716) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657395039200723048) (lf 990866692060708872) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5838675991) (lf 3539325) (lf 5838675991) (lf 5838675991)) (node (lf 100617327796375) (lf 8265123208911926280208) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978131) (lf 860288693293219852) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710125199416) (lf 91269397528596) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10478164982626875817996) (lf 878297595318222876) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516155) (lf 7527082315773431414812) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 1004403883919212594) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 107759387836452) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1335429) (lf 8658034801) (lf 120953527566372) (lf 1335429)) (node (lf 221207) (lf 1080971123422527516) (lf 221207) (lf 221207)) (node (lf 55530505183301) (lf 7896125283639350624284) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925351) (lf 13154115652) (lf 1925351) (lf 1925351))) (node (node (lf 900803498022609030) (lf 3309875) (lf 8560181064089500958776) (lf 900803498022609030)) (node (lf 1035927981061849222) (lf 1008913531397734458) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439435) (lf 8265042167208377647162) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621449416) (lf 6272640657369000624136) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 88520417976457) (lf 3318163) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 1008926174237950042) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810629) (lf 9298276019115222040654) (lf 1810629) (lf 1810629)) (node (lf 9224480056519836713138) (lf 747674511205515276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428900450345598984) (lf 119857706909763) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543157) (lf 7527082313574408159256) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029609626) (lf 1004411578487455764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615723) (lf 120956211920916) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 828753598149492774) (lf 4630585349)) (node (lf 1237135) (lf 1008913530592428078) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 9298167905236374257692) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 1099000918181838922) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 8117477227315245695044) (lf 7453250302387237781643)) (node (lf 1400875) (lf 123151745310784) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 1008919572671742016) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 8560090965708674318344) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161207443) (lf 3244397) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 1135043458626453624) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134471) (lf 122608834625599) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 8560172032700990390284) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393353) (lf 1116999919636250640) (lf 12416393353) (lf 12416393353)) (node (lf 1116994424628740248) (lf 1008889885857677336) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101305051) (lf 778276) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 1098969576328445988) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 7453313361573549899818) (lf 4764803079)) (node (lf 6510092321) (lf 1008905283517022260) (lf 6510092321) (lf 6510092321)) (node (lf 57729259970569) (lf 8855337974269622157364) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 630578717038575624) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479126669) (lf 3490121) (lf 127556637229126) (lf 112710479126669)) (node (lf 7315218469) (lf 1117002671837872200) (lf 7315218469) (lf 7315218469)) (node (lf 12322920488879339946054) (lf 8855355999663247949896) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194287) (lf 8117477194329896861704) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 3408249) (lf 12147925139) (lf 12147925139)) (node (lf 16443187381) (lf 819734301314039824) (lf 16443187381) (lf 16443187381)) (node (lf 2040033) (lf 1004418174752014344) (lf 2040033) (lf 2040033)) (node (lf 16577880247) (lf 747678904554389524) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 927848735823216664) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 8265105198911463276568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 1004423674323501094) (lf 16980353229) (lf 16980353229)) (node (lf 17249050845) (lf 1098976173398310948) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4899020807) (lf 3473695) (lf 101167015591986) (lf 4899020807)) (node (lf 434213) (lf 981884785264377910) (lf 434213) (lf 434213)) (node (lf 58829174317131) (lf 9298167918430513791028) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121098345) (lf 8559955857719852957704) (lf 8121098345) (lf 8121098345))) (node (node (lf 11745239183) (lf 3277139) (lf 127558113624156) (lf 11745239183)) (node (lf 16040452239) (lf 981897979403911246) (lf 16040452239) (lf 16040452239)) (node (lf 12470404365078690807826) (lf 8855401037858544992332) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140753663541480) (lf 666609713080860684) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 9298167898639304491024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072694811) (lf 909832137485139980) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130793) (lf 8117333085738890510356) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572230797) (lf 878301993364799516) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 7527091322972686172188) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348640) (lf 11946156082) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056439) (lf 990900775847247908) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1335431) (lf 8657969217) (lf 134148204101668) (lf 1335431)) (node (lf 516119) (lf 878300895061114926) (lf 516119) (lf 516119)) (node (lf 11953940559313576148996) (lf 9150503880653881835548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 1099000917779185732) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3408183) (lf 127555697705016) (lf 5033271307)) (node (lf 7046750245) (lf 109962102112320) (lf 7046750245) (lf 7046750245)) (node (lf 8634058123378647646346) (lf 1008916274136809536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763))) (node (node (lf 720655664502898824) (lf 3473761) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 100617462112403) (lf 1117012567442522202) (lf 100617462112403) (lf 100617462112403)) (node (lf 1613973) (lf 8855446081551400173658) (lf 1613973) (lf 1613973)) (node (lf 68727597867061) (lf 7453250294686092181516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101715094462601) (lf 878301992559493136) (lf 101715094462601) (lf 101715094462601)) (node (lf 8120639541) (lf 7527091320773662916632) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057755) (lf 1004418175557320724) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332411) (lf 990873289130475540) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 882796793678037030) (lf 2483200005)) (node (lf 1826959) (lf 1135002774548742190) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768159698950) (lf 1008901980485582894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 14967079004) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167489035) (lf 3178821) (lf 13154222148) (lf 5167489035)) (node (lf 3959775243) (lf 136350381572160) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 1008926169741606976) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 8560117987306438590472) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9150269686876188377104) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 122604673597448) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 891789699281633292) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107144219) (lf 783715955561054232) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 7527172385566955733016) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 12818677796) (lf 14832853197) (lf 14832853197)) (node (lf 70926889558125) (lf 891806189405683748) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 828755797172748330) (lf 10134560903)) (node (lf 10805780625) (lf 1116991674574110772) (lf 10805780625) (lf 10805780625)) (node (lf 13490512069) (lf 8043699249423435006004) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 7231754255613330292744) (lf 16040911015) (lf 16040911015))) (node (node (lf 918813498284261508) (lf 3293515) (lf 8560280150977884684358) (lf 918813498284261508)) (node (lf 164933992267812) (lf 927853686511222860) (lf 164933992267812) (lf 164933992267812)) (node (lf 131405532717255) (lf 8855419050058031251528) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 120955406614536) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957909) (lf 3506553) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 981863889644290064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2039961) (lf 860268902083624972) (lf 2039961) (lf 2039961)) (node (lf 2039929) (lf 891794094777729044) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 981891931351760920) (lf 1286173) (lf 1286173)) (node (lf 16980025501) (lf 9150566928849641881624) (lf 16980025501) (lf 16980025501)) (node (lf 9298167940976811278492) (lf 1004403883382341674) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1056887) (lf 990893079265738788) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4899086345) (lf 3326247) (lf 9002902918560800620594) (lf 4899086345)) (node (lf 3691372583) (lf 1116992774085738550) (lf 3691372583) (lf 3691372583)) (node (lf 50033081278475) (lf 837769590544482358) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803303) (lf 765686706262540296) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745222791) (lf 3408215) (lf 134155988795496) (lf 11745222791)) (node (lf 16174669969) (lf 1080977173353726030) (lf 16174669969) (lf 16174669969)) (node (lf 16309248211) (lf 9150566957436944203852) (lf 16309248211) (lf 16309248211)) (node (lf 7986896979) (lf 801717702841630732) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159251) (lf 107212852977692) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 7895909108658213191704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1004418175020449804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 8560090972305744085012) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805813389) (lf 900809546141335580) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705568800) (lf 963856087936139292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564941984) (lf 1004410481391730744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 13556596772) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p30963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd41eb429784e20a5a149c27105250a66138829885a309cc168438984e60e22193c275064d0cae13a832a8a07104c281429184e20a42225c40f0895150e2f7854286ef0fdc1bb437b87ee0dea197c275065d0ca613a8328865b09d419642d384e60b4a226c40f089911262078448888b103c2224447881e111a24ec4110939127e208849e8b3317b42cc45958bda16522c9c5ed0b25165e2f68596a21f104488745ff8bd617fa8fec40f23f93d461398f50a2bf09d48af48d987ee2362896c2712259486e37d87c8a433065490bc91d10bf256c42f42958cca0a52439c87304454856020841ea42746bc20f5211824e4732907c6410d1e483630c873e9107256c441490592462412450c95b1141482e9028722a4131c8c903c41f240b231c4a85203824a4732900c2ef015e0b3a8ffc85912a10bee40582fb048147f60368665089947ee13a87ad0f4e0cba07fc0ff01f600b220fc405083d47e630d8021230547de2f188210bf12e768fb83a3173947de5d68391190547d612491f3837a07b28f8c1d901e60902437c8bd10dd47be12b9168a023097c0dc4fe9a02211a47f445fd8bc617f28f6c65b0d2547ae36986d10c5147a61fb817b06ed479e0e5802ca3cb24744acc95b12b1478e1d48393074a2e6a8f0c3a9074a273a8efc65b0d1d47760308047011d476e17682cca3b30bd43798302a3af0c5c8eac893117d474e3f787f70fb547362028041029a46bc20f4ba3a39a2e8a8e8c82522c6198c31451cf95820e8c4f351698bc620842fc9169222147361d1839119152e8e5d1838b1775472e00c8021011d472600e808ea38f018414b46638cc6197c405431784de0c5a8e2c2590371458e4129162973b2e741c58baca387011c0d68094a3830df40bd8183012946fe138865b05253d4635680b505a13d0e36f86db0c513cd663c8c71235231f2798cf311e863cd42538f509e873cc47a184a51e7146f622b8631083d3d0e2558f319e8a3d0c2588f3087070e0c8de91bf188e0e9c62551bf871a0e5462951bd87062e645c8838f1725342e67e8d0b0b3e340a8ddc4ad095243128dcc03d084318dc21048c7922e231a42cc91710b146de37a86f3101546d631e88f112c6252c8d9c3a90e4546c620284b303ce451c8ae91af9192216e457885aa35b185c30c87b8a357183c30887b8a227199488951a990221e6435b85a30f961bb44b4896b127d100640983ed04ae10028d3c81507fd17ee2f1881d0bf5469637e8125029a0c5c8d1c89310a9468607288231015467e20785f10bde11328cec7790f16202a449c9631125466e35c86bb1a0d466607c811ea32f465485f863b2201465631a86372181464e09e850286bf0fc41af4841806e107404188411181441e1f69106a32300dc20e518f881e019c081844c852b09c403682f505294636056849aa31707440e6849aa31317bc0c0802d03960902447c8b1047b25cc447422b845608f408f51878bc617ec0f59185923621a64b58868a23f447c47340e58f521e9c31440e181c2004c072518384e20a528c0c0ad0939444e1389112a2ef460485f9177216946068c084a9094e3d328c0d0e9096a3d028bfc29d201545f67628ee3094e3b528bdc6410f0a1a3a8bcc1bf0afd45de25784a71e6545d636386ee89cf17c408184e6a2e702b424f51718f5e13fc2ca516f9d8a3b8c25a8e62a2db45b485f84b31e9945b625884b71e6545ae7a490f9096a42ea8b4c8b91243248c49051678f4a071c1e0516587ea1ed48b1c6d1101545862f683f50f6e202a8afc715027a0caa8aec33d024a053a8adc65300b610f2420c965108145663d6880aa2af082c0715155904a1f6a8a9c8fd12e621728a8c831117d10662028418a29f1f0c392514d808a046406f514b880a10828a4c8c3126f254c49b411783fe045c06d4837906e253c39248d98eb6061c1bd41a591b2258c45f4199834a066412051478c7601042105145824e053a8a1c24b044617e443889731231450620586fb024e13ea42bc93b10ad1df63b8877d101544fe026842aa27b05bc3a3819722771db489cc8631246257a89bc46f012d44d61f8816d0e920d843b6889d12e62552899c7ab0b2944c605580da813309cc73f40978132004404b512f8eee1e244055129882244a2896c65b06d201a414b512b825a09040cd8166a2531ab405a849ca24b00140019124825f059c011812d0236036a096c12f025a0902893c89312c6252a273c6e109cd449637e8316a24705ec1d581b890ff17c4273483f907e21fa890c7eb0dde25c488fc9731279232e4b188d8906320c446548e3928a238a7e0c69f0d3a3f027f8c17d048123de41b88f69267193c21d4833906624ca44ac8371129233641988cc91bf19043218ff0907720ec46f487d92c621f288ec111109f247c0c2c945109d06060c081850059446e0c1817f005905e60bc8177005944663d581d10b29445e074810ea22b1afc06384bca22701b414b511187da10021c4c0af05de0b4a1c3c397073e0e14645438387060e1c1d0838917350e1e1c18c8b070e2eea1c1c39b07060e645d1510f839a074424f5099a21e426425a908ea21f12bc2549092a21b0e641cd89e6a2171fd43f9910980ca01a4120441b880a106a72ad1091caa00c401a8ef69cab4424734803b1ca944260198039007e395a883c25707fd) (ReplayFast.packedGroup 6 0x31c43d592550bda298c52f91f10fb60f8439583f503b647ac2cb86f71016124432b8628a3e30abc929859b17ea48cc63a85a118e21eac92a91f118f215749268c58a4ab1cdc3ed525397ea48cc63a824b22d2314a928c4650ded493e0c2810ea49b1a5c33c9008a4971904349524992761bba923c1bd03dd490e2458c6aa3e348cc63a924317ea47c42d08c71055e1eac3ed83e103b614242ca51f1973248cc8f88c74a48b02b40715243973248cc63a859b23e3314c41091f0a48307bc91fd1850bf148ce2ac9232a47b1b1421784dc90d7091c2e885bb18ca31c406281bf03de21ac0c2856318b201fc088523b91762522919cb99246648ec5aa807b0aaa025c62983bd07463a0a91dc59b2473098c2ff523397320abc2aa8c59010248cc04b85cd1d1d48ce15791db84c6441e2e685fe855f31f415783eb23b6166c9198c75102616a42cf8c6518e207448838b9904b2056c10680b901ae2d5403f8255022248de0c2891f0bf9441e4098251220e17f291ad21b0bf948ce8ed859b07d648c612e85fea45f218c45c51db98a6476c8f78c74a45b082c2ff522b88ea10bc8645229885e116a913d1bd0125476e2ac8b9918fa476c63a881304a217e4883c9251176314c1d19106a3b72e641f58c53077a0e8c8ed52258d8a1bba911c5f9243724844a351e191ce212a8e7c85b10ed46d632d91c6a323043c8da86ee8f2b0614435474b91ee2312358c7990af90abe62c91cf18b2314c63e8815055e47841d1824f04b60ff45aa88b500f6217c2a3819702de31b2157c2af1732157462c42af98fa2fd43588c75049616b440982af0f2a31642a385f918da247448d816f0e96240449c921b0a6129862fc8a5d8f9620ce49c891a8f2f213c08746b18aaa3162157cc59239e0fac63e8c53102a464462c8a6114ba093c1d183ff116a22cc44189390aaa31d48f0825b16aa01ec15782b50ca2488c2d48c6508463f643188419117e23144608879125e20cc3cb87230cfa1ac43e35223902a47c612783a323c70ffc45c892123ed47862aa8c7518fa205412783a307fe22e449088b510be47dc2cd85a90b3e3194638854703a231b40b78197032a01ec0a08b5501ae08328edc5cf1fbd47464638874a39f15745cc51c1907a24628dec05d00be09028ddc83910e9447688e85faa373088c49551b590a625228d8c6d509d1469e00d808ea34b18ec904519198b215741de51878daa1bda8bcc799124545b6075810ea2d7204c2d685f8a2c705bc8a1515d827a1c54196514f84e24742097c04b025d0bee1fc82faa287178c8a1513587ee47025d1c341236925ee13791a492f3092c8c34841880a21024bbc635229d25d61ca913492e745b48b549718bda47c24b5c4af237525a625a91b892cb00dc8de49638f52458a4add1e1239d254e13891da929f478c5d1494587da469a210c4050841250e2029190926701048d849238bca45e248bc4071265045e0228116921b01048ae431384de0c4a175c3f305d50b0e13682c28913102424448bd84a6445a21bc407086d10f6203843c86c30fc41b0428b84d60a2a174c3f305d112162048484863709bc18d431984de0c6218ac26f06290ffe1f683fe87fb0fb41fe43fb87da0fea20ec405083913e620584f88873101c21c443b880e10ea21fc407087d13d620584f489ef102c27b457b8bca15ea2bfc5e50afd136e2f484da8af317942bc4865917a219245dc8bd1175229645e88a4911322f44444853917a214a111c923044521b6491886c91cb248c47248ed924623b246bc923121921464918850915f248c46b48639246218a0e4c8af0391003e457800e909322bc4244843915e210a44cc8af113120e648b883891f3245c47c40a5928a029249dc945128523ae4a288ea91ab251446a4885928a221244dc95b113524064ad890091a7256c469493992d625a2484c96b121123864b588e0915325ac454488d92d62232493c973124d20f64b9883c920f25cc48348fd92e623f2473c97311cd229e4b988a6913b25cc44e492f9276253a489c93b122524464a9891091b7254c46d46cf92ca1b3a43cc96310f120be4b1882e91e3258c47847eb92f61faa496c9750fd524ae4bc87ea925325dc3f5492792e21faa367c9390d9d182e495860a90f724a43054879924e182a43bc92f0c1521d6496860a844721e4111487190ee088a432c87b0445211643a8222907b21c411141c990ca0722052c8450149003e41e800e907320e40074835906a003a417c82f001d4886267849e87830fbc1e043c387de0f0a2c0c5e50b0115f62f2857c8a5b179c29645318bce14c229ac5e70a6914be2f3852e8a67179c29944d98bd2136226bc5e909ad13762f484dc8907102424144878812121a27dc40b09f517e62f185f88beb178c2fa45f78bc617da900c273240147de12b91f6a26717b489951c784e2471a90fc6431fdd17ee12a85faa43b2084883518b8822462a8c6c4112319464e38a9192a2e710448b95147880a451a8b3c3ef22cd46062089180a2b7101c8ad513f881a44fa8b8c5ed22e144662e4911885fb0fe417e44eb8be213aa165c27305950b3e13982ce859b09cc166442b881a10aa2c8c5ed0b21128620884a08937104424d449988221262272c5f109c9138e2f884e289d317c4274437987ee0de21bec3f706f90dfe1fb837e87af)) (q (ReplayFast.packedGroup 6 0x4c6e36386eca6330fbc3cd8926a49b094c926531791761faa387c7130e1d1f2e3cd87caa62b3e0c85183451fb94c4e062824703dd4c464159238a61f1d1c3b2528d81e24a32986c8f70c154c2e3e2896d124217d2984c74702de2064128819510ba218c47e895f0a661db421693078cd211c2419c1db0f6e16520e6c813106503ce07980f50059072e0e681cb260b0224042802ca6070984952c8272549297e52f83fea60306f43cd83c0a5ff1d641bf52fd9026167c2fc52fb8b3a11d4872529d84aa4a7297cc4230a4d4bde12a85fca5eb0ae494152f38b5a07ba978c16f0e8e14c2977c63f083d4bb688d802d063e0dea975c24b037e168492052bb84964aea974c39502da1d241b0519ba33634ac35f8d02a5cf1d1c970895f124224142fe82110a61489633b9224a5cb061c2a14b878b3e2e1a971c251032d4b863a38768a16f3cc44b590b7096a43b209bc13b026e0902618c5a90b5616746184be98d762fa296fc819242f094490b52dd849e20541cc83fea5b70fd40e78240a5b316f42ff40d98bb2036421484cea52b01f494a52ad859e1b6495652d78dc2040c27452d5857248f2531c25705721e940e38a6307864b4e45488b285d7223c17552d184ae298a95dc1bd0f4a168434bc3c3257607ba34ac6950c1a1a5a427c84f02194b3e12a9237021d4b3602280daa383178c0b791c10bf94b2e03e8196a5931aac16852c78f321f2a475c8eb123d20ce2fc88330f914b16281852694c3204c53052c3882610442c952bf89164afa960c1d504814afe3f687f1257b165c118887e90df21bc0f752bb90da22b295cc79912461bc43e552b78096036a95ac2310b2d4ace2cf91f6a4ff097493f52b1a37a023a957c85f116a0ffa956c6ad10fd4aae330844aa553098c883c827220d4a9e7708e8b053e3a6a952c5d10bfd4a8e484891a929309744158948a54309742e9927ea53f44440f7886d11714a76075810ca537175c267529991fa24642fe518981a6462294bc1cb039a00b294ac16d032d4a4e120836f05f9447e88f84daa523242447451918cf201fc8c85279902a49e2947c475251b1b3426d470f8e1e202a945c6cd05d54a26074810ca50f1ffc17e5285902617e2941c1bd25031e6c1e1527f905617fa7f8c5ef1fe149f688887cb24f724e4459527984a6031c926415991aa247a0a9c15902a600b293bc2b9078547c641391f0a4eb095403e92178bfa485c0cb5273904e174491c5271847a212a937c237037149b63d284750afd49ae1ff922f032d49a688d837ca4cf03c426e52658f6e166292dc17b06f5495e02580dca49b444452f810c92df1adc40885af037e1e6423a87cb0de215fa437c86f12dd3c8616d8f20a47b071c3d283c2855f0abc92b47958f2a0432636c5d924b5316621184c898a705ec1be4bf58cb62e66030918296ab204c2d486bf14c121ae10783c2855f0abc4158c6d18a6476c5aa855518b201fc5cc91f117ea09842ff859b10d5476e41591da98db0abc4158c6d07d548c636b86f697332e641de809707463af263ec65b230531e60db809698eb05bc0cb4c71902a4442636c25d1293173c2ff42af98a6252463a8257055e20346384c6b83a2165a626c6c509b5312e03f810e9293313415787f10fde203463c882718fa314c91885d3249a316433c894916aa094c03f9111116a22e4469885108ba044420a80b9099d252612e924d18b219e406b86eb128e252447688bb24be0ff4109824f07020e2c5cc8c4b0a9e05ec1be8c6d247a31ac07c84e92332018c92ec66508951bae35c86eaa49b174c12e85630a9a2e6463683a3049e05bc4a288b510be065c0ca807100f605045aa80d7041a490e118811ea4630abc41383eaa2d31e642bf4c4d855e2034626924d18e931961558ee2989b31e41578c65104e314c63e86b70aaa316433c86eb129222ec92f824f0ab22e62378c8d712d90abe63c86f1189a0abc2ee8c532462207c63a825718e3444445c892118a6095c63c881f0bf90abe63c8c53103e2fd493182af18ea092491942af98f231345fa8c5324c622dc49d88b910a2092437882af0ba248e45aa8c7118b219e403f86eb05b60442638c6f1189a174491c8b5518f2314c5fa824924c622e442880c324b931363788c7918fa20441f58c4d18ea314c12b9111116e24ec8b4859b0b3e31c40e89242a4c309640ad820ca48731f440883e30d721edc37685970d8a490a92cc219246b0b541e14f35a46a1bb2626c25d0ba617fa472c2630fc3172c2ff46f1a4c22394378925917e91bc663c8c590cf231946299263116e24ec35d86eb8de21f8437548e598f2498462c867918ca31f440886b70de2251c49088e518ea16a42fc825718a52396632926118b231e433c8c7d0d6e204437889471242239449f8939189a2fd412e92650f961f9479a85bd21f149962cd85fe989b31e463e86b7102216bc3e587930fca1e6c79a8c4d03b6032425e84730b2e16dc63a824b0bf1498e124925ea4c331e42aa8c75103a493662982572499497e40f9110a4bb158c088807b1731496e21184ce94bf214445c42af855e297c92cd1f124af495c63a42df84ae208488888b3111a0b7416f84b722d1495e629925584ae494e410924da22248ce45c89210bf947c62ea923094c720848884a5f855e494c2cd8bf5246631d42d58c650b42) (ReplayFast.packedGroup 6 0x35026e3c5ef0be238048fe8dc6a7d30a7c1558d40982317bc2f88c10a7cf02ac16753e5840a38829f1c119011d4f862908d9ca3bb06ac08c91dca7bf0d8c19453dd8bda17c405684a0a7b717b42f884bf231935e66b493a91af1447612a911ca69309b431693489c0715b470153cd87324abe95781949a4b38d42b68e4e9873349461c538782561c0c44c4173a79a4e1c0b993a927b30b646d353d78a3e36b29eac7c30e414f462908e28a79b4e1c6e053cb8df61c8a9c3c173275237aa692cd250b4234aa6f5c2db05aa37aa8f1c13102cd05ce0b9851b1b3938861aa83ea9c2b0d746e44dcd88ae114471284831aa93046328864f1b4a47f46d74aef84ae20848f147c1836e15a2279c82f09e621e20b9c1731b3912b660f85a11a09069660885a119cd05ce28f8e3f279602e472187fb0fe6142c70a84050c6200f42598173034a38cc71b86fb229622fc25688790fb6133471a87c315dd12b62f785f10ca2193c6e691fd1c41069672186310f8212cc01e84ad034a452a3e0c50b1c7505ce28581731c661a74727417382e638c2241c5ef0be24e1a0b9d3cb0d3a394c30493cb1c7e3854259803d1c8618c48a588bf11e215b427d84f502e60484465809f09064f3435188c5122624bc46488490d3202e46dc93d127aa1c8c1a093d70556351c6a287c1078a004c16853d79c861fcc40085ed035e15743c88d4908ae33829eac76327aa06bc1558d48a7ab1d8c3af85eb0bde15a426385eb0bda33ec9848bc8a7a3027c05c85eb0bda01c402381ad0f821d8c2638cfb25be2f223e0c7210e461f04198816703be032c2d992cf81d64b3a70ac50b1c86385470f8e1b0c5e1bec9e993d111bb15b420484ad11ba20ec47b8875001613ea9e9c5ef0be219443278dc923fa38429e8c69d1c394f0620493cd02564f029e7c061012938a62f785f11bb647f471641338bde17b40994dd78bde17c4328864f1bae47f471453cb8a424f2c6d053cd8ada4db29e5c2db1b110d4e385813106a60cb28e4c01523914f263b293c792b224a29e2c4c1231910ee02d865308754f0e37d91ff22894f0647b8834a77f11c42b453bda3ca1db29ddc90110894ee60b78251102648642fc53b7875244f2000c4a70d3a23d447b88db118a121c0008420a76b018c8cf53b380aa20ba41bc83711892fbe6308bef0b42317a9d8c12702914ebe2f785ed0be2126c24c8023275b187c28153ab9a9623229d4c5ed0be24e9e05a86ad09414e96385832ca747006c06d53a181da03bc417539f878a0f8a9cec5ef0bda464a9cdc5ef0bda17c422284470c2e006c25053998ff61fcc3ed5397878a0f829cac5a117914e4e098837f07714e460a691ffa3fe1c929c7c3570fb52e065c0938f17ba16b45f0538f8b42169c5f2528b81e24a2a67cc5ef0bda33cc2cf8cf8a71b1fec3f9938b8e761f6a9c4d1930a4d4e1e233937ea70b46bc0a442eb81e21b341755383a4920ffa90dd21b0ddd492692488b6a4f749ec3e441338266140a9c0c3391ad91c562f785ed0242049c0928d7f1ada1c5428151938826464a9bfc063088d49f629984550ed9449631d894b12a2224c4639125083d497640a879924f92e1e036925c97032e045c38b82a2b320948ac51a3824a1bf419e814d23460c62921c22524854df61df82d09b9f0bb48c144ad813e12b46e7537b91520f029bcc2d51d6139b6736833b067a39a2736ce6d068a3a029bbc6590891475e37186909b0b23e444b4d818ffe1bda6bbc7ab0b2135ce1ed82d09adf0b3c30b91829ad71ab424f41b5836a068c1204d67878a0cb26afc64f08aa015c21d487786c60a5a41fc83f10ed352e42d814c9a871d6c97242c19b6a0b046a18d59053635ba160cdb5058235cc9bb8d6b1abe359c6a58d849acf0ce4092863f008610146ac83f507f21bf46c082d71ace35dc16584a70d3a026c8a5937323ad4dde6a18db4a6eb4da43b44d4b86ae0fd41fb83e30e620ed2160cd4b1b690afe16082bf26e709ac142828723754dc608c846701214dbe124929ea6db04ac38184faa6d74d344954d4387f2350c18053699176258244cc319113221da9b3c24f07fd4d964b088bb07fd4d8e40d83fea6c315b427d487188de06b404b40a5814a21c26b9cd731b694d7e0ef80e29ae735cc9aa535d802a008c06f535b8036037a6b9cd59053635ca9acc0150046038a6b9cd431ade0fd41fb83f91b020b5c6b3834b0596008c1934d43a672356414e81191a85352e6ac8d7326aa0a7408c8d4aa63f22844264dcf8ada121a6acc8070fea373c98f4d439a860b5c6ac4d779ace4d3c6bb5357840a038a467c837119d4d561fc8300a6a744e40ca5351918e250a359c6b310f14d3e1fa83f90d5a02d416953498d3e21e26e7d3491b9d4d362f480f104454d2e3fe82330a0e145c2ca534987ee0fe48df53478f761c9221bc64f086d4d16031844aa687028c3518486a68311a434a531f87f24c7a09ec3f507ee04f438a832ea67f11b499ec04908554cee3218469227d4ce61fa83f9265d46ce37e812526720c5c44b889310b2252c8d9814ca6730e441c99337829a47fc39153358e160ca2999c3f507c10ede3c383b6a6630fd41f1532f81560b2a996c4550c9e4cae02b843ca65314743c8532780864bba992c65908954c8e4978722a6431bf4391531f8dee0c0a98ec55f0765))) (q (q (ReplayFast.packedGroup 6 0x17343ed545d840a059c01180daa8b704dc28154598b4611d487653bda77a17f2a2bc7490ed93faea2b8feb09563f92a2bc4a709624002a2ac127105d47968f285fca8a713048c05451a78e1db2a27c95912813c1e7838fe5095e3c0a783c4b5094e3c1aa26cfe7096a3c22a25c0ab01bd512600d8090a88f04d4195544580c61122a21c6fd024a0c62a20c12527d950fe00d82cea83702c4167538788164e1a9e0c26f278146ce1a191b2a38309448e052218d4a48829eac63527a94bce12592f2a52b093494a522d84ba48b24bdc33d12f5435e86b941a93b7092c4ed54038b42500aa1ec11925994f4e31893d2a2b30fd48ac534d87e64d32947c0f1251d49b60e3926c92eb20644ba54398c7e50e2972c75b25c94b6612e92d898e30924638516b849645aa4b4c40512d125962028964a87703e48d851198bda4462a1cc043083950de13a8273286b0f8c1f581cf07ad50ce00b801923d5491602684bf248950c6320878308de47b2a17c6550cae202a6e7c65b1b9d4cfe321933ea85b190c89f435f8e920d7aa15c5bd24fd50a60e88594a84f02041c892e2a84b1ffc3fc871723d5508e25084c48d1b186c309868ca84308bc113820ca83f1a94250541d8cba1122857c067048103d612d80f504813b0e76190af21ae115485e50afa8363b12761d0af28363b0a857d0d7215d42361d68292a0ff11447fa4fa39cc63e4677182db1d153df67be8339068a42227becf9d06763df27bdcf7b06760ce47c84f7b9ef60d1483f4f7f9f4642341a28f7e9f470cec19c8fa2a1af115c22990d6a8373b842288ecca8331c3c19654178be203e41205415849e0652972c50925c9276e2d085f893b327644ed8628a827244447a541184ae093c5f152bf8db218a22dcc5b909164afc2ff82250452165c3fc887ea53f092c410929ea81f1ae440886eca81b02cc2c4849ea81702ac16854098fe21fe43ed540784be25c498292c18bda4b028ccc25b01ae4662a02c1790371500e0df93fea803092c0f652fd84aa4bf29ffc24b03dd4ff61249246a7f7206497053f9917648729f9c03f068a4f0a23bc407106221e423b8d5ea7df38dc9d48deca7db1bf418b53eb8bd617b466e8c0b0b5a338a94cc81904a24a6497853e1868a0cf46d453d388a248529e8c42301294efe2f785ed0b56168467953bb8bd617bc2f68c17184a167461353b58b3e2f429b0c12726c14df647884f89c53049c0928df89baf049419c91cc8e1317bc2f687090a0535a6385873e811f023c28e8e1882930b5c6b4408f9c520aa46eb808f18d2114431886691ac605cc01c8127083e232442d937d02920e740a7537d8a3236f2904c1270e060cd48e68391062d38a66eb808f18d211443188dd31c521e1c2908d9d0082049c20f88c910b60d5c28c9209077a062c0db91cd029236f415583391a8d36f66b181e71b7948261ab8c109c5336ac0478e28a38f0f141bd4e299ae20b6c7064dd78a12375c7148e08a33f23f44aa4e298f0e14246dd82ab1aae37360db843c811f14240478dcd1baf0aa46dd4dcd811e374c2848dcd055636ea6e6ce090c02355a047d3e1011e31a42288631082a374c21686690082107c464885b1b820aac1548dd71c1934ce0228dcc88fb21e434c93dc814b2064975408f8cd2023c2908d9d008231a42288631083e232442d8787017210546e9842d1bae02940c5843d86ae0ef2052cc69031a01042288631083e22fc4188057087a14ac6af88c91086216c47881271ba6101c2f091cd0292020c1558331048e03ac6998c111b5209bc381936d105e21e49a4847d037e02926ebc6010a42367409387871a7e375c0c593f506620ce46088d469baf18043c385eb0bde4efa300c0450c01373603093e2811f023c6a4c2a91b71023e6e98dab0556352402280610232024c2ae808e91bb1a7446e4dc78046005406d4d358846037a634c5ef0be2374c8fe8e2498230d8c1da48a38bb20832337c205256d1936449826f10f20c6434c937c8c0f011408c80928c03018408c818f836e023a0c6c6490ca2193c0c6860127d64ed43038d9d182219340c7833b27a1193632486510c9e18049f593ed276a4fea303c6510c9e18049f5818d0c92372c6088339067e063c9fc8dc6831f17bc2f893f2831b193c328864927de06349e9818f1b96181430093ea8c0b06dc2358049279d18061558c10831f17bc2f8845f0889063690480410c9e19449f783811a6a193430086030c0a181c32485ef0bc217c43378e291b9a107c45f88c911e2216c45191fd233e120c02893eb031a37149ce834d1bae049c27d84f9239a053c41781bf02de14cc0c78c6901da4eea451d209008218049f7864f0ca219bc7148dcd083e22fc44983810c9a180c3248dcb27fa471c9f5818d1be61c2c1a6832b003a0a5a0c6c041083e22fc4788893024a473418b818d06c2228c28489051bae14cc27c53fd86b60d8c6f98125062d19be90480410cdd34de020841f117e224c092831725d2473269ac5ef0be234dc8fe8d348cdf1804301866ea413193c32886010c0636746088521008638a4337c66f0cda48229fdcdcb27f3018443b53f78e620faa9fac03f02994fce6f991fd1b89375e2f785f11baa47f47134c698bd617c463485190b42375a9f8c04501294fbe328864f27db371c1548c10a7d717bc2f88d4f23fa) (ReplayFast.packedGroup 6 0x2e345ee92d5175155de06780d52235089e1138237023d55d6ab292d124be34a2296c7470a595596ab3824f04922e0a8f2d575065d42e61278249170942deabb89e69e6320648f293fa85a7201c40286a705a65594057824092d717043ed44b39e6242dc4b584b7096642e2378c81524da1bc43e5558f88ea3d028e0c1bf238151b603e86750e8e05bca36537b8bce1d1c8dc489fa6f6227aac6c6b70f9555e640d9578aa6f0e6ca9b558b8b3e3002ac4c2570bf9561eaba802ca77b20643a393bcab0b430486d84531dc9560e49387bd0ec910fe02d843eab030954a4f54679032519aabfc2250bfd55f61249568aaf754fc1c789c6aaf3203c663557795820e34540548d900e20143ff837f04825234abac807100a04d484c5565816255920acc15908b544e61289138aae752b457789e0aae31684655556f8cba1132ab6cf6b067a3f52ab5c0f909c93e0619d8f80aad3206ca4854939036524aab3c257049609445bd55658d4e0b4aab1c65d0889558687784a5218d557e60385a119854436aaf910d055e0e9c4e1555f948e2b041d089ceaabb2edc1228c02a55f05bc95750df8b5e169c67d50c38cea3bb486f84532185556e05480a70481556602680daaaaf019c22444dd8e8e10bc26e8532aaab1a9c16755538162090264ec0110036038a5fccbf9193e326ca868c9caaa31b441ed82ccaa9f14642829424aa9b08c41eb554b84e609d45579499150d55262e793108bab1754988527d874e49f2aa3c01b08914bce2d4859f18bd450e2d081bf228548fe2d6923f25e5551635382ccaa8711d487455418d721aec63344ff8b8613fa396c72d0e2d54fe4e7839514d554f62cd852691d710bc47585fcaa77195434848eb91d6499aa9cc01f089154de12483fea9730e6c5774147828e52e293ec16f0e8e093c40d894524d622d4480895924f952e612283ff116a22e442f886d297154d61cc82aeaa67201c3fc88050ffe47ac8a7827304ea549aa98c37b06f2060c8c1552f886a46eaa96c5d70fb50c963fc87ff064a549ea93837eaa570e9c96e871f26e954a60a081eaa70f09bc9c35527845e0f5aa92c04b02cd517e39d945eaa4709c413a8378aa431a9c9f354b9a97206522ccc1bb0b31547e32a868ea57f1b7495f54f7849a53daa8ec019004e038aa8dc5d3247113fe27f9428aa33076c1f3546582ea5192957c24f028e4abaa8bc011003654560fb80e2a98b0c841bd47df871e515a3b7cff908a63fb23a6c74d29891dae3b787df0ed5433e76590cf08ae42b2a88c8132a21544e0e8820caa2316a42fa550d849654328c2d1850bed543e06492eaaa1b17dc48d80c910d2500aa85c0af059d4aee15c80c925754a469369291251d509e0b69426aa1305bc9355507874e25123e3c95912721c7c3e35501aa0215a2a82d09f212a114484855038a0e150a22ec67b08b9540627e8d42a9ff24e496345c98b9231aaa7bc07d29ed4d4e9a98768a9fb20642fe54fb88aa3d2aa4ac31d11b14076837845720c13f4e0c3837e9eff16ac7bdc0c51e9139b67b48f7b08aa39b27b4cf7f1ed23f4c80e4f7d9efa40347b1833d1f9d46168c293fe9cdb39b4a4a47c78f8e1f8c3b44fd3867a0d147e954f9a0fe4022a7bc16f29de53d68a98196a9e716b457754cd902e19d437394cd245153c60a08526a0ff41fc7f354ef82de53a2a76c3bb045e0dfaa75c16d06bd53a621794e78e8e14caa72c93912ad528640e85fc9ed33dfc7b44f7b9ef652828f3c0a90c2a184c06991e6a9c716ec2cb44dd843a1372a70c45708aa3f8aa6fce8b1fce115c80454dd8086452aa63d4c71dc5536e1e88240a9b31d241ca876c8e7b109439e8646a9af205493554d59042485a84cc13904813ca684c8f2d1e4a129c79454058c2a184ca02443f8ca610faa69c4a70841534609384f8a27320640cb91390ed1533e0c3837ca99b22bc4a354cb9dc643f422a90d8a99302ac75550e39de6431c22990e2a98f42fc22990d8a98b05d4a3654c3a1223af42299094a983418483284531d5552fe09c948ca97b09244a24ebb8bb24982437c1bf10de4b1a73dc78f0d2939b67368e7b06723aeaa5dc46f012952e610b81eca96f1d7c34a54b5a92e01b4370941ca967176426654b18ad214142a154af84160faaa56c81b24d552ae2cd84cea953207497554a787522ee2a52c069052d359e1a88d66a4d7093c93554a3867a3d62a50cffd1ebe0cf47e65479815251e2801c4c501bd12a67f78f0d0952400a98bc799262d527e40c93bca93b1ae435d8cdaa93717143ed549983b60f5aa4bc06d230551ce0349472a2771d2489d9294a92b39b474a5493849e5246a4883fea8df3a2ca378fe6a9234da43b6545f8ff21fc4a2f43e983b607441f4548f80d614ec225548d878e0cb2a45cc13014a338aa44c80f0e3e1da2a43c2cf290b004c00d8094a9071d240b691b8a903206412885fca74700449d1547fa01a0cdc7e74fdb9fb23f6c741547d878a502aa3dc01128e151e60fa80daa8ef129c4a1545d80965172a3ac799124d51ce1b48296a8c3095ca305471815207d4071544980265122a37c4531fe951b621792290a6623f44684fdb88a63f6a0acc1590bf951ae9d0894aa8d30f2c168546784964ef290cd2190bf951962178532a8c7082c07050b388aa115c8595461904248ce919921ca8bf)) (q (ReplayFast.packedGroup 6 0x56d42b4512583ce053c00480caa1a701040218f628517016c1454fe38c76010490387269e032b9c5778aa49d7f44943924c979e023cb214acebf0775020e7f191db01063f8c3798c97052a545c369822721a645fe0af9010a1a71ccc3ff94b10ad252d4a679222992f3f8c8ed8c96a11b43cc86984551db9325e7f186d7192e020c37983ab191245fc8e64c979fc61bcc14a8fe30dae020c113938f22fe473436b86d30ffe52d484694b0852b15747f18083052a089c3fc87ff100e20148db8c970dae32243999223929e56da64bc7f90ffe201c40291b70dae53141be873d192d2f8e1d28be2852b0a542ad83baa39b3fa474f42958ff2020c7f187ff100e20148db82270529412e79090709d7f1ffc8e64295a71e1ffc28b829523993a7674e8ebf05560a748254c898cbe0a4a5dccc8907222ee290fc81d24461bb27f1cfe3243d415e34e869f20ad3c067dd82d91e01545e3fc87f1271548ee3c792a69fc73f8c041905f1e43469416b8f20a34b56ac7844fe99cb641348d290289fc73f8c3c78fe8869b0d341bf521fab6656f282fc2f1060540de81b8fe120be3a4a81bd03720be0a6c75050379d820a7481b505f854e0a847da4f2d9fc23cb416a905ea09b0b6c82651cd86960dfa8d2c2d91eb945fe1ed95449fd356cc74f4e5b9fd2396a826c29d2b5140fe823917f1dc53fa616c82db1cfd3f8e04195b30ffe3f8a74fce9f209a406c14e8ef29d3f3a7c749829f1d413a7e1558e9e9fcb14dc09f4fe3844e0d2c181837f01ee0eec12f811e9f633ec492f4e659cc211447324fb38a9211127d8d23b2b313a7674e8e8f053e3bb278acf0b053a3c527b0c05b2375396672c829f1cc93d7678582a51df93afe80a82a51f652fe60bc90108c07049c31d91cc81072fe404181130236180c39d87f90fe23d7274fcfb5054a406a741c05500ae3eb2301c73b0ff21ffc4038805236e11c436a87f107be1f6c1ed8602810754b40414739ab821ce47488e7d05463a0a39cc73905520a6c74f47398e723afa14ac29508e1020e3fc87f101061cec7aec5170fb53a6631b86312035237e31986390c7e431a43ec65f2305020e5fc855b0106547c1ef8c9d17f211c418186e12a2d210e32f82f523051ce614f8e98884b00dc8d2408397f210940414603aa2e201c402801b003a01ac64e82410b8a0772041c7f10ff21ce43ed851b17f2559c23286890c1e1fc43fc87390fb60c0c370945305ca046cad9811307b6502c308862b089e1eec19881070aba1414ab2835b010639cc4218e931d0a3a3443e8e8681071194344862b089e0cc4041860311be3dac7b094771eb9237e315844f0066107c01984650cd218ac90f88df1f563f947f48fbd1fc63f0413580550812028c37d81272b49020e14e8f6f006a0a7481f841f117e2314449892f010521f673e8e7f1d123a547e084050df6049c329805b008209ac05191ba908700fc421841f118a24bc43e87250df63b7243eceb305ae3bd2301c8bf118a21f44978fb100aa180c145556587765592301c6030ca61c947fe4fb19f62453c7db4083806a0cc414e80830322571c1a583bb06b65712ae3d03705ae408aae2d5c505ae4084a20902cab8b413cae1903090873b2416b8ea681070a7481f841f239a23240038843010540fe81f82d72049570e37e8724aa2f151cab751859d5e0a7c74b514f8df61c9264fc24b23092fe6a968bf90ff21ffc4038805236e0bfc36983df193a460c9534c97900e1fe440287ff23f2453a5fcd45f0236044c3fc87f10d860c0c36f86e10e760f7c3ed859b0a2e545c2e08505192e157c34a8ec3193e47bc5fc4c978fe21fe43ed859b2a3a54fc18183db05ea02e464b95bb2b7b4924ade4c978d861a547618c96ab83570415682a12089570684f82a5206556e61a595b8ab7f326c1d18bbea49356fc9248e8aab7f0a841538faeab7b40cc7ee829d1d7956ee1a5878f2b731cb43238f42ab6f427c81982a51d7956d61dd834b1fa54a9ead692a6a4930a6c74d4c9f993e339c6728c0d0cee4922ad9c2f50605545e4038805291e5074a8b8240ab6319ec33c8d08a05340a415282ab1f4940a67e3829d205156b6ad695af854a0aac7d755ada0120a74822501da03a3aaa72dce5b05ae395aad5c2d91f8556a616b8f10a6f3399c9bc8e92ab4f06fc94f558784ea561aad2c6532375568e02091a4ab4318dc8e650559d4a0b5c7414fd9a0aa0b5c7ec504180ae0154820552d8ff21fc479ac73b2a592e368f783fb116a22c442f88a7032e2e3264bcc971e69559e39c8646aacb47941ac555daaca5572a81cbaf02de32a29c7c7f90fe24e3a924c81f2492498aa60d4c1298e0b5ca3752bbaa0615a2601cbaf17122ed45d292bb16f51a5e65f8c93180632b461f81bf0f4a032415c8696aabb559caae55758e8e55a2a9fc017004a038a79ad575193e326c5d68ca11032094435d8f34a437528433a921aa7fb19d43774c97aa7e22e443691ef181a4ff464b559584ae093c4f05575ab2a32c435d8cc8aa7f5594aba881b222142dea9f90b6a80306fc2d09400ab3f16848f7559da3de566e50a85a116351cb63fc87ff0e5955ee40f83feaa7f55ec1d3953eab33207c376559788a63cf2acacbbb19923314ac9c2512b23207479a47338fe21ffc3998790a5ab122c2724ba9903e1ba491d925e971b) (ReplayFast.packedGroup 6 0x92c92041d98cb211120eac1d903a9165e02295b2892b1ebc31484950b2d574605c84c683ab0754016557f8daa54ea89dc39522754ad627184e50ff24ad2932c1db24c93c6e41385bb2afe3c6a3d7c7af0f6618a2ae7c6d510fd573607c84e8ab970bb444c55c991f22542244c5e90bca028c3518488ab8b20a437b55c180c6118c04a55bb8092118c94955b9815a037a27ac6fb0bca179c27a54138bca179c37d95b7282613d2adbc5e50bc616c2ad9c0ad00591d2e2f285e70df61d2c21045b18f8616c23a5c74b09e956a605380ad10fd10de2f485e7086d56963a595798bca179c09384f6aae71c0c18b55678d3a121aab2c3f70eaa202a9dbc24d00f64eda6b5c0b51ad519960368664a9c31a1433f86288bff20ac36a85ff045213a2884c017004a037a14cd10905311dbeab294e10edd19963328448aacb3a4474284511d0d4b261e692c8aaa3185c30786929f2b1c3c1944f899f3e3e242528f949847338c2178d108e2310bc611470d8e221c34405553988de31e25b3c65b052d1c1e5df807b16cd1c1638387051015539e12380c303dd53563d683d69897094c62547519172248497b474f8ea21d3c314517387fe087445a885f22e549461d1925094bf094c52f54a38e8e1db29a7c3b10d294b2e1d78c5294bf297c087525180f653528ccc16f29cd45ce12692ca9dff207497b496390461f6a3b8c3a7243915de36683f30bca22d445c88b112024d3449385770a6114fe41286d52876494429f877112c6177437b84cf0cb2190c9a285490d253bde77b833d1dfd4466a518fb892c71b5441286f701f21dc4a1d853f00c6494420786d510fe17c44128659268a44648cc91730c821a4c3a9877d12c646843d58025093d466602380950332072c311910ea2e7096c8b9820d0fb61ea488751738fa207e440585410481446699f87fd269e36d488c87db0412378c16a82c0a233190439886928ee3046429fd25101f21b5443f943b0be2096c08f91990a7e17c436a9551104a1bdca1695388a7f200c3308771221e45cc120853f22311dc63fb88250c1e1bdc349877104161f6a928d43b0daa20949285551904a258c40587ab22e554e605c8205058154b613b82e28a7f14fc035844aaa2f1114ab194eb8cc2202aa71d1190f5614543ed54cf8942132aa5ac27105f94a1e943837ea92f094c88852df8cea1b1c96f930ea7fb205c9fe544f8d8a205c33a86ef1282251c480944ea8bf05ec0dc544f91da1372a19c411081a13129f9c6750ed94da69b483fca71f1874a9c405d8126017403184e8a5bf513c3774067888a112c033887ea527018c049527b902a49ec96e52678e621e42919c7f90fda1bda072c6810d0e039290dc8172435481e40d8257246547d60a091f4a3cb1a1433f80e485d705ec1de415185d64b420a5c08f1c85000e0a8800302951b9e23a86c510221adc2d187990dce251c46b88ed0afe3ca610c84da9a57103c7944ccb903a204c6654d1f998e169c65f4c339a3e34ac2d38c32a09718f49f94e998c7e3a627dec8192af13c6e3d594e299bf0e54a754c8f8d9a499a27fc7af09fd17263d585c899071d6ca6748998cca525a279c40b09e511de32784768e6709bc44c42fb87f24a4a14ac6e10daa0c0a041d45f052a020c08a811d0ffe0bec08c80851086314c0d68807100a068412080890e76320c05886de85f7020c08c82fb0de6412a17dc7f10ff23c6c39d87db07b60f7c0418b8d290a047414a8807100a1ccc17d85c103ba46f4421905e99070d641ed91e50c4a561a27ec4fd07260e9464144fd991e0e2c65142fb8ff220143f887ff290a2e344a7856907b6533c0c383df0cbe52d45cc82fb0a8613f40ee4c0f8cee19ec6728cdf0b42303a794c65d0c513c6e04182951f7a021c04687ff08d611bc4218f29129e256ca9183790642559c78d91eb0605161690385851961481e1d283a9175d417e84f9033053e3f7282bd0a11e5612d48484f298e7654b47945035903217e2794d05f0da20a543f887f90fb6020c23586d72aa21b543718119206a113c3dd8f291e5a3f6482b9195214f1b048a48418a0bf020c08c904ba0be1b7a81ac5c109313ef623787329e371ffc4a7895b2a460de41908f4298073cac82c82d51fb91a5e822829b201112b62568cfe8bef40d4853829f1fbd16161d18bce852b1cec2fb8083052a0ec41a5938f0b0a1e3c34b4b8d802a007404a4697aa8a1fe43ff85170a0a559c38b954f2866008404a45f7810606dc2c286d7052a020c9118f1a852b156c04185850dae0234911807123b60a540b483db07be4e3c2cd86d707025574a9685c1171a1a5c60192e310be24742fb4f1b8ffe517c90345858e76161428b938e8b0b0c0c04181b70b091b7e790904b1e9a0b5480545858dbe39eca2f80830dbe5214ad9811d271e1ffc9038585012a005c00c85052b7116161ed83df271e201c4028021003e00748de95bb0b0a077236fc6df0dc20c0a781cf0305b60b647de4f039e360b5c7814f018566220c45a46df8aaa156c36f83028e5b0a7c7a546dfaa5a020c04683bb0dbe1b6c237846b2ace4e3c2cd838100e2170428284990e5a0464ad9829502d24b7c31491771e014b7ea8b9573139a4b7c55a5545802e007c04a472d86421cb2a8bcb2915de2afaa62c549077548be0cb922f07f5488e030887ca40f)))) (q (q (q (ReplayFast.packedGroup 6 0x21be1308a25081e104407480f110de26928b1c549155a155c55c85ad102644741308a2507e6103c208841324ca16fc5448591258606f43fc823109d62aa4078855f22c6273a8d4d0e108a2431288ecaa503be25be206841112db54748bb493f881e1044b00486faad62aa2130d11d127e0f9c88e893f158a098455e88112c0a2aa436285e913fa00ac0108027081a0064208841324ca2ac40df87990b4e25bca9a86b9258e25b44b3886d099202e49ff886f157208541228927139e291c2b28ac084c30bfc130490b8952242c50e511d927e009c206801908223dfc55280e322ed3dfe20684111ebb175c262493f84c20bfc130911d158a2af435c960515521044209893f24ca2ac47ae85d9154a1ae42089542927f2b1455e88110d8a2a248f08aa5281e46a449f8ab1127257942cd8f7ea3c3103420880d72965447613084110b922ac4b028aa905fe2af488e8aa50d76550a8e5c5c32bc94476206841101ae17742664f5d882212cc06b9459154912ce2068411099a12cc5524a8d8822104c5469265159d3c567ae82ab1e294396207841302da05bc845ca7d1fa3350c5844f7f8d721f2a78fd0190672422a78dcf1b165620745984f1b902e20645934eff894e4392485c90b165d35de4fb8d431415242e2d08b2291c740647e883371fbd214e20884131aed1e563629590895312a42d385ad163112a6509859f141d0986b028aa910a609845448aa5082610449328ab108ea269406387951e8109862548ab92c0a2aa442982610ba22b123cac0270032037a130c79509522ae44d28853154a0984013801924fe27f406e80c50b5e3d223cac4a9157226944298aa50b9a2b143ca82470b9e27f23cac59b2c0a2aa407588e313fa03143ca8d7291c7166cb028aa90ace2ac423a926d1216238c88a4d73818a491a523c40f08261d243a38a6b1a862ab2254c4a915623c6c52388130b822b12523c9a52c0a2aa478d859b04aa291c77f85f8948f269442980c7154912a6b028aa910a62a9423a89a5004e188420680190822037c06384a91e8a09dc16b86bf148e3c7c6b98ac49e3758145548853134a2a94013801908224bec55895e513fa03747bf48538822103442984c49dff247c0c2929c9ddb058c2934947abca2ac2477c5d913f9214e2ec8027081a006420880db099117ee9508027081a006420880db098d174655289a5004e006420891f11e3627f406e8ab1018a563a2b3c5bd2bc90986b028aa9157a1b144d280eb081a103c13085d1158a20442b385fb15723bb4087919110a22a844a393070ddd159e1308567134917461308abd134a1744558911d0acf580c03f85671541174613089a50ba2580c03f855d1541159e206840f08e2159caee45d1957a581455480eb1dfe2ae42e88c4d11de214c0878eed849a3ba62ac89ce8ba32af401580210c26009c30d8019082611d4a9a85d10aaa2a8434886791dda158e2b68ee884c32af44d29605155203ac010801900e2472c0498563158a44745588eff157247c413092a513fa2a941238475021e47846264eff84aa043c0c2891f1dfd447620884130b921eac4fe85910b3617142dd8aa51572031488e456380e22af4b028aa90bf6158c55c56058dc2581297eca890f3245ae9328ab08bf703ac12a810f030a247c2fd92fd22d6166c55895e513f958162078411020613aab01c9a500f6273ab00c6d509c557960e892c2a4e34a74938928aa74b4e948ae813922654b6e2d48aee9e0f096496d44a99e0e12a2a89c2592a25573e1d483a517790fa61f483cf235954be1cd94608cc319843ad9344aa4b06f42d580c9248153d60cc820c82b319ec0ac54db816612822c5c58b0a4d3fbe0b6839525c53a661b794da91bf237c74c8fef0c5a3fb2394c7290e5e18a28a9c16f032e454c29747a1840a54923ced5e51e9515ee020841c89af1bf418c44bd82de53d48cc44bb8daa55ba077c0f92b9d03b623a81bf124603242bd87e50f3a1e8425d81eb097a13c426d84d70c6e010407680ef2a5d57fe23392d6a9fb0954a7e55f782f65292909d21300053f4e3ad8fd2a0fb12d4afb907cabfb1aa42c3849eabf71a143a755f9816a1ab416746b38c6a1bec359914eabef12dc28b9082832703ac2f488b51172217c42882230326078408453f38e8e4fcaafac5a710dd57ce39887da8513224c13586fd024a21e4417828927d957c630c86110d2557be387832ea66f1bec0939336abdb0bcc8c15599878e0cba088c6bb2b31042e0858213022157ae1f8816d10c957a640a81bf0b4e4dba2bfc59d08ea15fa951c75706fa0dfc19083bc8aff17e4951857eab1b2044ac655e785260a4430b943eaaa70b2c0579552a43b0e9490e50c1a1823d3aab9c39d07520abaa9acaa5154600b24eac9d513a600b25cbcb972a6a2f3a5cbc39b074e2e5a095c12b2ae5430686084b52201579685e84b521f9578e25a900aa94f0e94a534be797ce0e8c66455e187462faaaefc6170c1e1a3aaeec61b0c261a3aaedc61d0c2a1a3aa5ac2732969576630b849ea1330fe441586d71015418e1fb817f21321d541bd4f39863e0dda230c6430cb211843494f039e06418c7f782d51e71575e3c1924a967b093c1298b3c9ec309ac7b055d58bde17c423081d8aba711a48f647c7902a0e6c4a288b50f8e22caad9c6fb09f523fe48488fea483) (ReplayFast.packedGroup 6 0x56cc27c89650f32466449580571abe384c23f882e88ef094440985f3081a103c20989ef141605bc971819500e205042938569038b166c2fc891d12b24c1c3b640758752094440985e3080610342078413038a149c2cd85f9123a24644ac8075120e3fbc0cb89f7130a05a410b821f02de05ac2ec85c314ea29bc53c85430f3245a43588741124e11e426b87690eda192c27c871d261907160a08163032a05b44fb40759026228403a8f5d29b101d6409807509ae240412883310806103420989f7130a058c293859b0bb2170c2fc8a6f14f2246c47081c5024e00cc0a7885510ae216447888c512a213e48cc93fb2946193c9e9871d0d6611dc25c44d78dfe1c6c3b441c584a2204c2fc8919120e103c2088413032a4ee40b4821714ea45a42a3854308ea29b43ff8a7100fa13ac07c899e80eb2284480825106621034207841325e201d40ca816d13ee29d40b185471f0e3e3c2298a6c80eb09444098403081a104c0a080330a4e166c2fc89192162048c0a78855112625fc54e81c7038a135c4c28a75105e151c03a8a6c89af1d2466f84d70ed125fe2018411082649942e189f912fe27dc0e193b325d142c6483859b0d622a742e189ef13ee1db47aec2a525d12a76206840f08262c1c53c854729b22b3c22a845721611dc64f58b3704a220648b5859b0bf2246449288bb1eba28742e18b230ee228740e383d915393d7620884131eba06fc0de8b2324ca2a727aec9eb04a22cdc40c916b0b3617e449288bb12321dc64f585d1166e09442f18f5d14821dc41304f5d87e620f407480f11eb945ae4f585d1166e0944254840d0826149c0a09481123a217c571c3a903291746207841302de05b42e844a98e3212a44f58b3704a220648b585192bca2c8c57185f90b3a50cc578516b89522cdc40c89eb04a21c6450e916b0b3617e4571c91d12b22b8a8b5d16b04c229048f0895f15c70ea457151e1903209442078411082624844ed8b232586164495a81bb045e1fdc581934d0a8605bc58a4ae39032103c2098ae2a2d72064128840f08260e9c9b28ae38ed24fec3a485d089532b8c28c84a89aef01ec0cb49ef881e104c3a387491aed12a638c916b102617cc2f1840f0822104c2d684a9137a286493292c30b2209444fc81bb045e08c43fb87930ff20fbc27585431412282c0b7874722f227bc1309507074e4dd28bcc6cd26d545ae25984110826095c8fb81cd123624943c98799127222ec2c8917913bd2b8e38c8519081a1044af2916b098a2b8a8b5c8130bea5794409891b124a24e445d916b04a212cc8bcd50714c22c7a8b5d5e513be1e643e45163874e12ca88ecb071a8629e2571c59f0b522b8a7aec9b910ca2c0a774c4c515cd2b1636184e2958303e42754abd8f361e645494ab987da0fcc1308a3695631b143638aad95fa581451b4aa98b9e2822552c5cf14312a862e78a00951321a445992d0950b11d48bc4a6b902a0ff2530c799102a1f22523c3ed07e6098450f4a2ba5a64c02513c2ff0125289611a880a93fb1d541bc49cf965e168c58c49a581d626945279605143d269607480f1133a21945274947902648fa494c261144d24262068411099123be31b947691d31b1c3628a2b2c0a2b7a437c6c70d8a2c042e9d605147917465428d43162912ce2e884b3158a00ac0108027081a006420888650ba63d74a9a4865881e1044ab545d389662b142e98ab1109f170442945d38ba62aa455c84b3158a0984512859d08ea4a3c94888e911ce2a244848919109e0f744fe484f92461f744ed45d389662b1495485d184c20c1c2598ac50042006401580270ba23dfca9a45d1909e174455c89a504aa098451284110826031c944927110960ae44738a89251e45aa2e8c5d10966173456245d1894612cc5628853156224fc4778aa90ba22ae22dcc255021912ce25985d3157216e44fe859b0b3e251a427c93f155112ce43285b913fa12cc2ec886e8967174c55c881304c2289425980b91252213c4d2492990ca16e44fe80d710df1afc55248658ba62ae440985b913fa49b443295e51562167c985926d0ba62ae443285b913fa5794558859f081a104c38c852702b6273c1288a6090cb219443748ef882224fc97d8aa890df2a942e98ab90b52204c2fa85d3157216a4409926d14b9213e0748255109e17e2432c5b911dd174e2dc89fd10ca174ca1948658b7227f42e785b913fa159c5588aa50b4649fc55e86b721f116e69368261144a0fcc88e91631582291c40791e123f22ae443285b9125a22a497a45b98bca17a455885b9155121968fc8ab910ca09144e7886f0a9e2ab2437c86504224b2c8b18ac1101e47841308a2507e649b4523841308222a249328ab10bca24a448091f9157253a42aa8aa090cb49b420984111512499455881bf22c62b044078a4704c228941f991e10bca1fac8fc8ab910de21945358aad02de3ba2535c40f0826350c2a78a6b02da273a965c41308222a249328ab10b4e06fc93691631582203c5238261144a0fcc8f085e5124e219c2078aa92ad6539c4d2526d8822104c3cd92fca3f347848b18ac1101e291c1308a2507e6104420985e3049616b42fc8919124224ac98c92fca3c30984512840f08221b0c36684e31551458e43785571572204c8b18ab10a922ab41308a2507e6450c0b78175139e29ac3aa91f92595)) (q (ReplayFast.packedGroup 6 0x437223bc40f08263b442b68ece886726bc58e89df28da2c7a218c6250c261884206861b081e104c4ec8b0f135a2c2c583807d0cea158c861421f8c4a184c310861b0822087c21789d9161e26b4585807d0cea3b6210fc40d081e104486741ed881e104449f855503da10c44cd89a71356159c2e792a10a8a26bc4d4821f135910c62aa882b127e103c2089549262223945048a01140e16dc2a28a0f2456282a0f6c555127e189401580210c26009c310861b0032103c20881ed137a27444eb85450ace173c95089d913be275410fc42f08ea168c86641ed820e24fc0108403081a00642078411082602442a281ed1552282457a8991159217ec2b3816300fa2b7c57c85a31dae3b9c7688e751d8e11ec23c84f109de10c42198041082e46ea0f6c41103da2804550856725422b3c56384750b4601ec76b41ed881e01f40f6842f1d9907b62a284111416159c2e792a1160e2b8423a85a31dad070603e80eb049a05bca74924f1205031603a8021081a00642078411082627ac59b8a1d0ace058c2e78b230a4e1c642aa854515b62c540628b35127e55249508b0313720244578842f00fa11d476540c58e8e205c33a876512be2574482893b29de2c0cb029175148101d600281df018a2cbc0f6807515e1031600280c50382278c5958ae708fe26cc23b8a3710ca2bf407886cd043d11de23f89b3101e103c20884132c0a098457e84770bd222c4459893905fe2c9c55884a9163249942df8591152e4b0c3fb9319045e150c3a38b088953169c35c92c688ff4394206840f0432087c3f38ab1164e24fc57e86cd146e09841d39493295a19a4038807d08e22b4a23bc3a72979087e407824521ca2ae420784110826087c58c85bf258616440dd822f0fee1e4c2a1937b1611087e407824521ca2ae420784130bca1e640df8223290624ac53e87471fa1086607580e9155907060ef80270032070407181ed8b9650ca0e0c0c50a8a155420684110382172c26641c180560084013801915da27545638ae124fa12ca062c1df00eb128c4b74005881a104420985f309521dc400281df00ea070425181ed24ca177c2938141018a086458f41ed83821dc400284a90b5a204c12585f9123621a410f8141018a47cc0f68a92843f128c0ef85f3081a104c29385df03db092c409841108262d5406487930b3248fa0e0c0750ee2001425481c103da12ca10dc0e9135d08662d68813049617e448e885f081e104c1d48195277205b488e41ed8b5a204c12585f9123621a42068411082653cc1d38aed163e49942df8a9b23ea149a0e0c1df0be61034209856b018a050429385df0247204c12581bf247e02e448440c58b5a204c12585f9123621a4a0040758ee200142d68813049617e448d8869095200ac0108027003201d44ea812313be06fc409824b018a48fa091c40d0822104c93285bf1396149c0de814103d9031605c8021003200ac013890913a901d62d68813049617e448d886903be17cc20684110826128c03a89991ae603144e5926513be177c0df95290a4d01d6207841100ea55ac4eb40758b5a204c12585f9123624e44348919120e239c2088413150a277c93289cb248e1f2cac684af13ca4a3417f89c0800b1dc440984a900560084013840d0032104c00289bd02c6149c2cd85d90b8627544ef879900ea275c23a85f51232239c483928f22d2270410c8c4d13ca048c17f89988247204c2fa891b11c2445203ac9e70bc6189430986210c36103c208960513820fcc03a854710ca27644cc874704aa17e4091891880eb58144e083f313ce17cc2f1840f0822104c2b48d430bea271c48c891f0e92061449386c309d6039c07c899904aa031c08640058ee2204c254840d081e104c12880051432058c293859b0bb2170c2fc8aed163e247442f8075161e350c2a38a81284e2b5a03ac251102617e448c88e70f3205bc03a87e70fd20704580857f08ea3ca20e0c2510bc658144328a3d136e03a441e81c707b22a6a03ac5f30a5215a440985f9123a24043cc89190bc6103c208853109de01d45809605147a0fcc091cac5124d01d6227833108ea103420890eb1f26568c85a4005800a002e42f891d290100161288771102612a42f98331080610342078411082601d46a183a908ee058c29385690b3617642e1844f0bf2247448c8959120e00143a187450e8e264c5708b0700161dac38e821f25c60654019812310aa215c4188879118a11e420f932b2159048e0a7914503821ac2005c40f0826350c3a38ae10fc6094440985f9123624e43b086bf0f89001612888130bf224744ac8901081e104c6a1840d08221db40918005001609ac13789951326263c0b793b923324b8c0a7885510ae20c44628d5f12ca11d483d903b06c6423a091c81304a217e448e89590ed21c7438d876d1232241c480840304361f94325821f25c60654019847f25e22b8458386b10af2048c23c91cf029d11fe019864b024e451442a883111e221e427c86c91abe466210fc403042e05bc0b58ae1160e1ac48b484f908f24c3210dc81304a217e448e89590eda1da448c8907120224842f1821b09ae11fc0cb821f02de12e226bc251102617e448c85e3032a4ee410f84b9a8ea2c1a10dd2f1160e1e64358821b125511fe019871b123a24044908403081a1044093914510aa215c41888f1118a) (ReplayFast.packedGroup 6 0xc6e2ed840d08261cec776426186624434130831b13c65184259431b863647c4002431b84c2001418d833100560084013840d003210442098167137a149c38c834713c6155423c896d13a911e64e88021081a006420792730bf602441f2c68d1d850d260158021004e006406480c313aa49cc4cc434790a6277c198881913b624744ac910d27f50c6e13080050056008401380190bb617342eb85c1137a278c4ea89df1032543a130c16f07421d1c00284b310364abc127881b0742103420983ff279a22d445c814112b224843b487190a4e166c2ed85cd23ee284a12ec0911d85073640b92de828f1034209881904a24d4c0ca871910be149c48e859b2069048e72d937880eb0914126899a800b001403a8a65166e048c4f583a10ba21894309873f081a104c259881b028e093c50e83ff279a22e40a089210a4e166c2e791f7165d05ae7ac8f7306763de2091c00500ea299459b86250c261cfc1cf854b162a1d1c20684130ab215745978adb103219ec0e6876d143a257c490815b2a7a17d2062c40f0d8e1b3452d943b149d01d600280750966443406282af1386093ca8388b91242048c52c85550a8a292493e8a50824747dc2cf94f314aa472c4f940c5800a01d42598815221a184c312873f018a279c96e88b51172217c49081471432048c8e58b2b25662c7a0a3c02b081a006420981df028e059ca9e4123881a104c55285270a8a0504587816f2829031640a80c502464da4a4441238c4a184c310861b081e104c3a3874913b2350c4e340c58e3e2054201840d08264b74127952b116a22c43e387e30e861d143a4885f1136229c35a919524f6166c2938141282a0d241a3821702d609a416b860b0786225418d4075896600142ac8411082601d493291cb07c901d63128613000a1cfc206841300ea166c485815b0a4d01d68f78b2b14b22c6410f839b0e3e2984a729488800b00142ac8005024601d42ae8ada80eb048c59b8005018a01d2123c6cd11d507363a39466818b19ec2a58b150e8e2064062876d09664fe44b0412380ea048c8e580050a96057c0e68b0f163e167c123855d15ad091e40984b323ee246448f88e71276091c5988aef089e09640108019081e0e041c58a8128be024ca1d8b01085e323c5138a3c848f19e443786ee839b0014309861b039a113c34980c5081a103c12381b71d85091e206840f2a09073606281cd04ae12ca0e6c0050a9607342ae8aca839b472c002881302be1034209855d159e167c2fc891d1236256449c93fb0e32149c2ec8ac70d7e4b1a091c075000a048c0e6855d1401073650c854b141612cc33d8257074a4ef2091c40d000a057c209854b00ea15740e685270b5a204c12585f9123a256412e85df0246091c58f425d8826104493283e6848f2c1c56787470cf603143b641cd8b5a204c12585f9123a256420884130e3214640e687930f361e642c88a8d160e2c7c0f6c67b261d01d603a80050a962c24597855d15a6179c5098b2b043e203c55c86130c361a4c33d81ed164e2ac412389b304ba01c44328afd2452533446888d512ba560a12ec40d081e3b0a123cab1048e08648c841ed95a610342078ec315a619ec0108019081e10440db809301de2bf42179097018b0e942594075965600140af840d0826472c03a85270aba1c64569867b165e203c10f840d08221d94774895712722cbc58c8799139e1f2203acb2f23962c6410f880f0b361764573807503da2c9a03ac4b30bb2166c8e58b1915ce2cbc20882610d7e03bc57e86f107b22a5a002c00500ea0314509825d23962c6212ec005018a2cbc595880f13c615ac8b1825d15ce273c21884b307fe22cc35f94fe84c326cc10c8ae724f22cba12ec005018a01d450985d92865087e20784130e8e1d2484541ed8f32179435b8ab11572249c495893d03da2bf4b02931b146d07b647688d708ea3ca48b440c580ea103c20880c503da087c2aa868d0a8a097450c8a01142e19d413085b70b96283c503956b0dce2822130ca17081a1044a198a070d6e5584882425d8aaa1a3412e8403081a103c20884130ace058c2e7852708fe50cc1ec8719157a098423d8ad7131a2b2c5678ac70b461adc7c4910521c2431488190ed0cd619c49e984ef08f2474223dc47b09721adc20684a9218e431433a85a3163d12a620784af095112e65768ae111d219d43a393c8895f10442d184a5163e19d487744a9a20a11448704261a866159c206840f15aa2c7457585a30d7e46a4882421f8aaa01d406281ed0042103400c840f0d1a024410f8ec31401087e01080190122151403a80c503da1a3412e81630b9e087c1308431849e12ca130c40d081e3b0c4e8425d9022203c598421f8ace087c207841104ba08c421886c309d62bfc4eb89ab15ea2b2458086c70cea01f4517913d074e0982219c9b7160203a42e944318ace10cc12e847f08f610c4206841103ea45dc2668aed0e8e2b8212ec25d004e103400c84112006083223fc3ed096511ee2f385e5160d10ce1ec8abc8863249c45891110965087e010801901221a342f4821f13a22b5c56a8acb134e2b3c0b7880f0e8e1b14075824d0f3210c449591b9120a23b4978857509b510c61f683f31251087e206840f0826087c218842f086611dc23f807d136a11ec4db447f881a103c20989e713ca11ee33a90c30ada))) (q (q (ReplayFast.packedGroup 6 0x24fc2aa8b3115ae497c03e88b910a222f2048c0ed001600142198142800b002c07689b701d600140a18b2a800b002c07689b7004e279c002884f163e008400c840f082217342a28555161e2b5c048807d085e11dc765414387da002c01389e7000a213c58f840f08262084a3090b7221a350c18d8b0f23822862076c00b028603b45954143a5520012076c00b004e279c12892530965009e259800b0ab24954595400b8016009c2598075874a481a02cc5d70a4d00ae33d83932b01002e0058005109e189401086130c42186c00c84110ab217342a28b070aaa2b2c4ec802b23b624fc4d680910bf62bd403e8ae108ea3b52015c00b000a15642a2855515961a348838021081a0064207826304b9009e0058005081e104c10f8b091a86152c53e89e3072a00ac0138f1b164e2ac402c8a1300ea218c4af86770ed901d62a589e3048a103c2098d4314fa05b4206819700e2151c1f28ad280b329f44278b190bca2ae410f831b14b20f7454b87a5061a1fac4528cde804f10c420880ef15fa0e540b6884f1632179455c805905fe28dc078883d037e071c0138a1280b322c49b184b28057152c4f1840f0826350c53e839502da213c58c89b3049a00ac42e92950a8e2b4a015c9b30432179455c883d00ea071c013c3dd152d002e002884f081e10440058559004e2c6402c8f7f127e2b9c57e8475219210bc0154059800a002c2ac8027164e2ac478d8ab9109e2c643a385e70822104c2ae8ad30d1a19d487390f30ae64482015c55d15a5009e013881925ee249445d92d10965009e40c8027000a213c4d7802b0bb6175c4cd950f135100ae0138005001600ac4ce952f096500ae20684130e76057c2934027801615742ac802b15a600ac002884f0016156458c805903161eec206840f0822104c25980ed14b21cec0af80830a4e009c2eb8afd15ce10bc23a90cb21a23e2c85684ef09e2010420b939081db0e6c3a38a130cf655f202cc02b00161574002831b02861c642ac8a5915a612cc3a3881b07361da44af896112ba241445d893b00b22c9c55893fc80b3206c20880ef15fa53a410883fe8057002c0028819005603b42599589123a256402c952f13e6050c38c81ec82871034209815b018b176c29340599032562449288bb109e0164a9b8a5480b32064ac485a12972031450f9605149e016423a847e818b095c40c840f018a091c527943b2436296a076c8190aba213c2068acf01da2804a8792eb158e02e494d40ed8aba00ac524840d0826056c2ed85270e3212cc06ec25707363cc202cc91911ce247448080dc80572064427840d08261cec18d815f010612cc29382572b12166c2eb855d123a246448088e7004e0164015950d1412280423a80dda9d210bc10e84d88057009c40c825f0e8e2b3c57c842f28ca00ac53c4059804e206412f874715be2b1c217946514de00ae891807102b1009e20784111581002e002884f005600840138019081e1044130847b0016270c4ef89bd0e7606fc0a188e7120e03744f188190b42092c02c891b10d223840b38083032a27540768ac113ad03b64be840301d90656002840d0822104c2eb8527028257444bc4167937a2664061884f13be02944de40dd801611ec4de8005109e277c0158021004e00642e6855508f227542d292a9133203747bd4145904e48e20a1c005109e277c0df873b00560084013840d0032104c48c886700b2278c2e685270282155423c89d50b4a050c121910682870d240f540599032276a005c47b000a213c206841302de059c39d800b141e091402c885d1232050c293814115c5050e427859b0b9a40d458c4059800a213c23d800b141e09140b3816f04c2179c47e805902862be4b028a3307e620f40de83db1525050e978816f109e53a456781430aaa2c620a1c7bb07522064122816f24323cc49de81432b6618bc478894b229d01668cc92f1000a213c005899508f6283c0b782610e8e179c29487bb081a039c1108195163220642b4844f29022474490885f03822be426a892b0e02458c0a293090282050c02c41c1ac0a219410d8a32832b213c20784110aaa2b3ca7784e515f1051e1d394ac80eb284c55c89b3037e086441e400b8016217c45a91630966206c9b3400b801600140b3816f08f6179c0a384b300ea1cec206841307da0e9ca0a81410a4e166c2e685d7142626cc57381bf043221cc4349312828f002c00281670e7605bc23d8747081a104420991630966206c12794150282149c2e685d714262b9c4328afd08ea051c17f8b272a3a032435d8f44828f28dc2bb83fe801700140b3873b02de1d1c294840d081e104c2f9881904a215a4005814522c606540a081c50a4d0516038895b25c5016602c825102de1d1c20181471e624ef40a2862f038251ac39241c18c5e233c48b416782de11ec1308005109e00ac00c8a4702ce27cc0e68a55133a070452c8819134a450a0e6c26108f60064015816713e61d1c0b782450382296494c88191306291c00287bb08062194527910d028e0d1c79893bd028a050c2e086fb0c5e2954392946b22850706002840d0826209c2e685270aaa1c6452481c1247226720e0c1c1149e581449f8a1f039a296a23dc261000a0c6c4e1910d08f511fe7bf8a4a88f7001418d85db068e47c452c434782de1034209881904a23cc490c871929e1) (ReplayFast.packedGroup 6 0x73230dc01904e209cc53489cd04fe0e440e6461384fe25d22fecfd3077517ee7858fc705b2406a2eec23314491756125894680571d2401545d3902e4fca2e8c7ab12d517260758c4a8b8f04e4acc45c584ae2cf22ccc5eb213115de0bf8f388ae72084665456781564b2207fc00505ca006407f456387e2520a2b0c0392249150e1d39492895f206497342df90361f7a0a8c151004a0b7c18d820b01ae4c445728b2d0d7e453425744d982321b7a16fc1510636082c06b802504e213648a6924928c20b7a29fd027053a3aaa206c03323450b7e56185a91545054600c8151057210442ea83dd150e495454a418f8c6e1b020a8c01905ca0c041ee85d50a7e0f7c0a8818f04ee0b7a0c7c019152a2ad457d83972516224411e88a91162063c1fd87dd10d50b7e29f825b104a006413982df154e4a2c448888d081a0b7216fc3dd00324b4416f88b1116608f4446928b05ba2a3c56e80b914c6177457b81d129c6228a0a8c01914ae29140a88a4c8a6303e443f44f18b42248a277c4f10b5a13ba278ca0d0b3e2842277c5a7162d13ae3c987990f36552a26dc5e70bca2c1226aca8b0ac22a62259d595156a09444e6441180320b94180418f84ea09c488883fd25a2093c1c0818f13c107a640985fc831f0e2c8f48a7a803310440f4827504e209cc00c86d705fa039c11b84b3031e2ad412984d5030a22dc1fd838107160ddc53d44d584e60434206c0b90dbd063e25981e90032063c13882730dae0bf4073882104e61b7c05c924c831f07a400c82ff04e612cc20686df017213540c744d984e6135e87c900705ae41b226acaa7253a061448f84d7003e005c049868b09a9135e13895bd0f1e1356a7e8abe831f09c400b82ff003e4a9c0c7847e89733c4c3968f08896707a400c82ff082226c492a89a0895353541f04413902a525a0b3c8250ded00660f48167003209c430e830901ee52d4254831b023254fc95384af041645eca048412881f12ac25b8f408033059c20881e915ca103c574840d15ba1b141388aa309520c6c12b83810232006433492a6895f09c481f44a984e256f4245c119063511fe23f827120be09c434b447f84e219a482f847585460aa47d741ef81d6297a0b3c30903d203dca5a87f902ce050c0f783e7286e035c12d85c703a208860b1820c83df059c0a181e901ee52d404185c503de133c06b83e083df059c2e281e901ee52d40418143100a0fe41f080d704b6074408f801f002e53d49e8416783d207bc0b380d7004a188c20684a10441059e0f480f7296a1b0c208848b02ce11d423f91ef164911fe12481e901ee52d43618411175219e433b91ef15a2156c5944475882247bc508416782ce02e4012862303d21034250859b0995059e0f480f7296a1b0c208847508fe100c58b8a112bd2498c59688b301062234a9681668917104455d89fb155e2ad42d0824b243d11feacd8b2488eb104423a8b25142a569c58d44758822207c8f78b1708fe28420f7c0250c4607a420684a103de132c28b84c883df07a407b94b5082202e406b847503de567459241ef88221ae40f79255142107be40f80250c4607a420684a10822092493188b910da07bc9298b1683df4bac0df8b2d03de166c262851d281111d655d89fb155e52a455a441183d2104423a80f7296a1fc4472447f837e4dba23dc273024511e6129957a88ef09d41388273045e08c4943447583d21044184827104e61b5c41582fd04521f82219c469099110c61388f151cb2395a20fc23705f9105e14d8f2c88271aec35f8b32882307a420780f7296a1fc418d922d2a7d103e884831a881b040c37094b483d30c0c18d81e9144654fc884820b262228d48f781e92a7e082c8849311146a28a401286230b52167451f8a310a7e12742e441e983d20c6e13986de8443176426541e98636103c0f4840d02860f9a0f4c017004a103c06d8a2324e628d45448017004a103c06d9273146a27b405c831b144609d4a018a310f56050c2e28a2107c206f40f481410e761f6c1ac83810441103e06b83008637288c1278257063626fa206ca3f1462288c05c840d0d7228e420795e913d9103e5188a23254228d42cf91ee881b288c40a80b92bea27b406b925d0b3e28d495083068807095c7d843e58b5647ba1cdc34111c50d2613a834782be0d6218dc5591469050e0ed8142844349cc51a882514721eac3f8882314760884516830d89164af2130c6db05f9097640d8a5e844319dc11042478a6e2e1a121c0410c7646ca110c2570d8a006210fd4a3233e466210ec2ed0605086e3b9877f101508666748c0d0b4e33720f6cb870cc2314a0f5c041024e4e1420f41c58092024a0cbc0050f621ed4a7041958ca63d820b3c9f114ae1684529414384ea09cc3db83d681db061c3ad94b08033207c9c14005896607ac002855b000a050c076818b003103b6002819502ce065a010c63b083d0066010801903da03b4002840d081e01c4761878f038a114c84841ed812a03b4002840d081e3b0c3c78ebc83d703b4a3041cdab8e3ea20e2c0ed081e42520e0d0551d8103b6002855f032a03b400281978aae278a0cad2550965059e2af800482b3194c0938f608287155c56940ed874612ca048c75506f9009e2f491788017093cabd40058966002c01389e701da26dc12680051602581451e80911656)) (q (ReplayFast.packedGroup 6 0x9c13a827123d2026413982671f860a0e00c82b914ce0aec1ec814313ea29dc2758a6884cf009c13a827123d2026400c81cd05720b5453382bb07b2050c33841cd882209c413981cd20460a9c26d811900e507362088273053a0a6c7528119082e0b6c78c407384e209cc039827104e6105c16b82db1e21026600c82e50602009c13a8271050647a400c82e5004a005c0e682770916099c04c82b9057a299c0a18a77060629a40a883eb01c627d4981959f14f50af600c827104fe0e147d441cd804e09d4138828323d2290c0e68a4480e73bf40398fb4850709cc13a801905ca0c04181815107c20faca6a82350f5a0fd401386150c3a0a0c379919d0aba1a4a150c63710810a0e002801905ca0c04181815107c20fac41280270c4e185437b95330abe0ed2140c54b0eb9009e0138410813309c413980991f49099e13890370d6609cc23d862505423bf4039c2d91f49009e039802700320b9413a827304ce0c0c0a883e107d6535423f924284cf02e4039843100320b9413a802504e6005c181815107c20fac07181430c425354939861b0376073453b89f514f6168494f4073804e00641728273066201cc181830102a219841ab866b04fe0a041338fc28503006413a86150c3a09cc14083bf05721e3c1f38fc91f723f2c34987bb0c6a1bf422784691d7e3c0a140c66904ea09c4139847f0f1e089c92183bb06fe1d043fb83d70a85099e00c82b90cd60a0413f82830cc20d5c1aa8381004e0b94181830102a201cc33482750c2a09c430e826705763f4c1d686930aaa12cc15e8143150e2a44aba8a98857b009400b80e30172189c014850325f2166c2eb8a1b15862cb4ad38b208577299c1ed8a8284cf00641728301023202e415d835706aa0cc43dd83e702861ac415e82668ce329a44fa95e914ed099e13a82671faa407c7b5812527da2254749803310690af600c82b9057a0d54198862704ea00a430a861d0d7a1bfc3788f5b0f1e4e1c34986711ec91bfe1ab83310c4e09d401486150c3a3f5c3c793870d26404c338c6710a051bc613a86ef9f9e1b9e09286fd0e651ac64c0898b2bd2265a335c07304e23eba330c073003209c413986611f523e9415c866b0c3607341d189c48cc30064172830106060544039827f0cc20f6c0a186210c3627144fa8a8314ee0e8caf480b90c49188600c82e504ea09c430e82730c41198600c827f004e0b94039866904ea09c430e866113fa54c43a086b101320ae42a1c9c9150e150c54c409984e63eec15080988d6311fc0134661803209cc30d8a67138a0ae41d18fba80e70064172830104f6009c198801905ca09d4012827104e6005c33081190d660d541ab830302a2038c03986db1d723bd47508eb11cf21ac437e828304fe0af415c81251fa6261c39946db8946006413a827104e60b5c74b8ea31cd63acc13f81250dfa4fb444b8893118e252c8a389771d4e130c75646b18032189c13a802904e209cc75c8ef51d423ac473c86fd05060af415c81250e664e1c4c48eeb0286140a039c4a306ae0d5413d82790662006413a861504ce09c430e829d0db60ae415d82d70d62413c8188f7100e6020437e812506321e3c44b8693118e20e423284691286101c81c46db894609d430a82710c3a09cc7b6902d204204943c786930776113c234835b204a4fb49a888968d9b108c81246b384e209cc81b82d709b60a7415395c689b709c41398ea505363a5a20bc273082e136a338c27104ea3f4c2a883ba89b709c413984da8cc3009c138827308fe11ec14e904d09b740ac16a8f1688ff007c00b94ba88630064172830100320b9435981510605009e330801905ca11fc181830102a21acc21886b50ce2006417283010606005c00f809508ce50ec235811902a21acc01480250c460efc1ed814309b6009c35889e90d7e128426489d48d6b09c41399029230a39fa359c00500320b94181862704ea185413883b3077a0f841f587552a660dfc11d915888630064172830106060544218867187ce1356041816688630064172847f060210c408c830302a2009400b80e30cc209d4138827307b6050c74f82d709aa1fbc3f6882929da0f5a26ac0b902a2007c13886f70976135426186b289ab11c43b789ff159a2a7caf48ad88863006415c82e508fe0c0418181510702198400f8271002e19c416b82d50d623c542188095089e35ec26a83db0286009a338c47f0cc209c4139867123991ace91c8e9d09de286c59085a116591ac64e489bb139a0f6c0a1824913d22774346c5a724b919c600c82b905ca0c0418181510702007c00b8071012a113c6db84d507b6050c01389bb13d227744e684eb8492169caf482d924b9009e00c82e506020c0c00b801f012a119ca1d807102a20e041f9827504e219c43af83bb004e05a40b7837f15e62c445558b050e821b3440a931714d5009e00c83f30d1a1a5c3a38ac3155e27ec55384eb101e06fc12280268ce3005c00f809500e20e0433886970ab62afa34bc24f245d1a3658894d7155519c60b6816f161a0eb453944d595222724543816f028e49ac26a8821152919ae00c82e504ea09c430e827313fa0ddca98822f0fee0f5c54c83a913911986138801f002e198439c85470129198613882751fa65312312c273192d18861bb9531045e1fdc1eb41cd803209c4139827f0716) (q (ReplayFast.packedGroup 6 0x1d8403a8cfb0be213748c68572849717ac2f6876100ea33ec2f887090ed2092c8c684dc8ed31c249d7824a8e1314242f585ed0ec201d467d870909bb1da426e93a91bd64f646e044dd9a4a0b6c26e47098e1217ac2f6876100ea33ec2f8918d09ba1f142b68df9040a0ce46cf47c59bea081419c8d988ed3360c6b18d7f05ae15b46bc47098ff60cc411a87090ed24ea41eb83e08e1301d43b085eb1836145438493590fbe1f146b147df83ce36723e2d3811ac11da62f585ed0ec201d467d857384ee13766d8856d1b75092e2f585ed0ec201d467d824b0ee6142c26e856d1c6e0cec6fa44dd9ca20cec6fc424b9b6215b46dd939d0a161dca10ac2151b1101d612585ed0ec201d426e8573074651822b9d57117f513769ca8b7c849701d43b085ed049613742b783a30909137612580750ec20f7c26e83a1972e32c45d783a118a113762cd87fb0fe657ca125c24b07be15ca125c7610ed21d842f684dd0b361fec3f995f300ea0ef413b8daa80eb1d8412580750ae60f7c3b4879384ee36e23b4d46118a11d3e08c804526b6024a2b9c7610bda1376a3084859956167c65944838036024a03ac38100ea062c3b0859b047608b411a85ed0be2056c93081b9231a01142ae84830232037ca25809b1b3a38c46f38e250d46137419883df000633e442a88cb268612142cf842f19b5137626e833f1b7113762f785f118ba316c2178c54849701d43b0855f183e092c1d28bfa849701d43b080dd17f6095c9dd87610abe307c3a388050fe6092cab440758ec217b42d08cab00ea157c67f424b8cd21bda10ac1af1b5503763b085ed042a077c3b480dd0ae61d3c2d08cfd0d8a092c2f6855f19fe528448e89191202239c26e855d19a515ce2f58d030abe34142b986771c8515ce2af83998aba1a5206ec21503be1f2406e81410ec2166c3fd87f30bd60e646818cad0f264e2c6304399842a1d842f685a1049633f4a5089251176498c655421581ba05043b085eb0bda08543ef8d0b02b61f842b9856f0732058c3e243998ec233e40b785ed0fca32cc1cc94608fcb09442cf93cd19551f860a085eb0be233c4656919b17961b141278ba9040a19a40b98d828fbf0374290859b27311e4e2f58bcb049e17bc67a816f103e4f322b7d3b5179112be2ae8c08842b1d842f58c1b24aa2fea06ec7610b361fec3f9822d046a037410687690f921f843ef8c1d0d8a20743ed85ed0ec230643a787c90bc21c6439d87310f26307c3a3839f095e3cc4970856f042a4f1a3efc0dd0fbe36723f0cd9d0b3608d411680dd041a1d842f58c1b0fbf079c6be47c98ec217ac2f687a11a0e33ec2d38c1a8f431f1c610859f183103762cd85eb01ba1e843e4919b1c911f262cd80dd0f421f223eed39d0ee11f262f687610f92167c92a8caa8f93495465947c78b4216b468047c58ec217ac2f687af8de2319a3d0c7fb0fe614243ed40dd81ba17b42f8918d1c61037671d87610bda15b467e80dd1a021ae472440dd8bd617b43b08cfb0bde33cc2cd87fb0fe61f6c38c873b0e62317c67f80dd19551e4e3b085eb0bda2fba3bfce51068a36ea3b9c7711b46362419d8d908ee34f846fe83391b851da63b085eb0bda17c46778cf10b4230523b2c01126b51d863b08e49095638c23b0c5ed0be2463472484b71af91d3e9df93ba8b17175c39891d28b0f161c2c545bb8b7648e23a2d56d068a3e023a1cefb068a3c32396c04525611ca60ff91308e3f04c43d0471d8686064499b47018c7612c43e1883708411bfe26094628de34bcc63085a318dd1b6e5f985a718dd0bae175837e8d9b1eaca4d46b585b2407a037c23b047e01ba359c06b215d1ac612d80d70bb219c6245820c8cd71b1435d8fb08ccb09f4331865b0295198602b91ba8cbb04040164629819a034c0a146279132139c3324625824e13ea310c61d0c2a1a4a30dc61d0cb61964037802c8bab1a140cb84db03b9165e419945324c915e63ff87f10f21159632e94ea8a5b14b447f8578800b00143944543800a57ea275c0050b2d1256002849489b700143d741d5800a0752259c0052311122e002929688ff00148f2447b800a1d3a218c00524d1039600280e4882f0014a704411800a2fe218dc0052b0d0b86002957685bb001495f42bd800a553a15dc005280d0a0e002942484cf001498241cb800a072a079c00501e5073600292ec82a700140a941bf800a3d0a0c0c00523d505e600291a082a3001488d4143800a05e204cc005030100b6002802c80e7001431440279dee3c3a012c29f21f9005e00c82e5004a005c013809906621044039838107620d541ab83ab0606054418d80b90232038c0a1827f050629fc534881b07fa22cc44682dd05c20a7436d4143804a005c071818b003209d430a82710c3a09cc0a182b91f4a40847b686b504f61a4c22792030d99050e13a827104e606fc13c81cd05ae050a0e6c27504e23dc481891a3209d06fe13a82711f4e3d5c7db840d1cf9050e8108f6d234640b2039c01904ce09fc0398267003209fc13882bb1f520e2c0e682b9057a06fc0a18a86857b00641728302837f0aec138801904ce09fc20880b91f520e2c1c981cd057202640138151155e2afc54389fb037e15941ed8ab50baa2b0a15dc4110576046435942bb8032099c13f8072839b0064133827f04e209cc0e68fa484cf) (ReplayFast.packedGroup 6 0x1bc3c387c080df01bc6d2884f001a148428e85090f0e36246d68dbb0082049c04784d31c85023e6d684051b4a34fc02a826b00ea128c2cd85ed0be207646d78453083622fc41795510136508a037c00d00de023c28e8dc9053a3532047c08f02ae390a037c08f1c86055c0478e43109e06940c5806e834b21bc435800d011e390c3c2884f070201d431f84151c861c642cd85210a1206946ea8d8d03d6079c6b2955109a1069603a84a30c7e1064464885b117e20c4021840504d217ac2f085ed22b610ec14e8d311a7a355c43681270a56077c0f181e5274221144ac876b034921be427808f1c8607646e58157053a353a0ecc5ef0be20762436cd3d2762355a435c08f1c861f74712808f1c86055c4358e1908a63552435c51d0019219e2b68e30811f003414f808e90cb52ac03a4863a75213120d2c1a519c1213e0068787001a213c03a842310c637342384863909e374c721846709a5213e006883d8aba1fa63c2843c8fc301040a791af08351dfe2f585ed04324fac2d0859f182508560d7806e82af11bc0db806e826717b42f7877323261dfc6cf406f8bd617bc3c78568801b1f840ab800d0fba38b2006c157001a1f8403781332baa147c6cb4009aace0024ad941338fba3842037c1570fc201bc3e187dd1c5501be03a84a3042a18f4a6e88c5125e10540ab800d0fc2166c23e81330a4e01bc3eec5ef0be211940ec413380ea166c9ce8df31b221f74099883d099d11f631e833b2b85055e10a800d0fc201d4251859b085a101c18c847d10c618f40378d951b1a149ca6e865309da4e743f486fd1b2101be3c780750b3608ec2f585ef100206bc2b4846f00de133c262804b015a4f74311802d02ae4e4a3f4c63d04d222fc4628879125e1c9419d87e90d3a1a7c42793a91bb9218e00682150632394c03a859b098a11cc16b93ee88fb003418c87f30ff6166c3ed807508fa368c429d3e5099d11f610a800d06321fac31f80750946010c8a588bf080e09a42cd87c31bb23684329850b1c9e1bec267847d09891fae70f87c31c390c6618c87278a3e368218cc07508461fcc3fd859b0fb617bc2f685f10a3e141c6d187c30632308c68d43199b3e15b418c8d988e2b10bc68a4215801a1f841c08dc31b4a37046c486350fca09ac38a87271b621fac204887510f2231c4a593d50ebe4f5c03a84a30bd617bc20c844f042a15a23eec0750b361f72393cdc10fe61fec2cd87db27521c9c6d3483d8c3e4f72393c2d927ca358a006c7e100ea128c0068dc31b4a370431a826b0e2a1f243938db12752369c41e8daf080e194c43a88c705b2451c6b184bf1b5920f6232939a8e4f370c3e4826b1b8211cc3f587268f931bec37e87c91b751fae03a859b0ca636bc3eed5d509891c9e20487151b8618d443a887911f2252c9b089770fba36ea38ac69d0d3e36c49d48da6801b0034326c6390c7a394a006ce4d02821f8403a859b0bd617bc1a2800d09da049c37d852725f21e3c2b4818b27ea215442c88f112a24d8431289771c6a0c669ed84dc801b0d1401f87f30ff6166c3ed800d1baa37649ce8dc5024a1bf44bb894b12a2224c42c8319029e0efc0ef83e6801b0d1401f81410fc201d42cd800d08464be49ce846f053a356c6a68d470dfa1c02006c34502821f8403a84a30b3617ac2f785ed001a149c3c78569053a57c40c581b70a0635340908572801b0d143f987fb0b361f6c3f0829d0fd61f0c00689770e4e1be437e875f05b6554416b864d1afe4e746b6464d8c9a37e4a3e8de88c9b17bc2f6939d0a06351c00e8119038900363e1829d068a0e0403a84a3129625444a68859126e0b6c326800d0c121b043718e7a801b575403a842704d2128c41e800d0e2a12fc427869d10f21b0432491d6909f17bc2f68862907b00fc13485ef0bda17c40a793f503be07940c5883d109e214c32988790d321a7425088639bea464c71948539aea50f46a7484f81365214417805b1a9d19361a2803f05ae254442c894b11261f0c14e8269024a1bf4a20814f27ea0a1c14281e5107a20bc04d864c907b17bc2039153162519362f685f110f2193434c869d094237823f5c5071c9d1f863f08dd28fd317bc2f68dfb2326393a3f2c6f90df604cc6dd47e19b720a7c72147df8b36370c6d68d6302e6050449985270f934e746d447c58046140a3b4cb4d168e167c5a447618ab615741dd4709a63a0ed22b9d14700824eaa29ac5030046508a269c27d27d20a9469f44d1a7ba13121c7cdbd1b11092e9d48d8f05ae36820bac63b2416537206ec1af0f1e0ef203ac7610b361fec3f985eb00ea092c630938b00ea17ac3b0824b18c203749ce84ed0bda33ec2f88cf10bde33d42f087c91a0e058c1ec8799195a326440a81c70a12134c5e5855f1a0a1d1c1c78573075632445358175116a22e4458890111ae4c6429a84d10b0115ce9ce8358871f08ec2f5880107020e3c2b944d387da17ac2f68cfb0f3217c467885ef19ea08ec2f0880102de093c269894507020e342b9c37b1921134e45a88b91202235c111852f09a6160206ec0dd00ea17ac3b0824b18c2166c9c640dd80ea17ac3b0824b18c217b467d80dd0b3608ec1168235100217c43e48163041a32b48c6857306a21cd41ab8d0506f632441c78e031c1115ce40287f30a4e4cec37b424b8bda17bc12591930bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1474099864d00b504ce023851f00ea003425f809b0df61f0c6d08e0d1c6a049c01f834526c223ec5d18d4a8137011c28e8e4c80b7011c28e8075084e108c006805b0316157c04d8e0f053647b46ed409b808e01d42138423001a1f0c099809b1ae20a6c8f68d6482671c9c023409b80761bec0238507024e0d140a6885511e21374312405b8bd601d402384230bde15a43af85ed0b3608d428f822d041a13bc134851d08520034402823f0476200489b9485171a4f3c083837d00b6026c1988359065e0f1417e818d02661a6420b8302831b252c9e58855108e011c28f851d00ea128c6d185611b0d04ce023851d0fba04cc6c38ded05b2394a099c40b0df61f0c43c8e2b0ca6376204dc0470a3e14742f585ed02660cac3b9405b80ea166c2f685f10c3e533a023c00d0bd617bc02d85210a16026c6ff8e1b1c3e1bec0c6846f035a011c2b4875f03b236b431e83410e46252c44981a523c6081443241d98bd6016c0c681ad0bde11bc2b4875f0a42026c70f850b1c361bec00683311b5a18f4391894b11260d3c0d2cdff047620041bd8df1236a3854095418d813600346ff8d4d054e36b2099c6db0b5a167c5f8409b9b72069402d852105360a9c04d834110ca04cc0d68119226d04ce290809b00ea128c31f94dd118a24bc2858d570266453a04dcd5d1bb611bc03091c280b70634006859b03b2149c9ce81e503c6092c3b88e070496010411d800d10024e741bd91b508de01d4251805b1bfa376c1ae809b229618fc6e1409b824a17bc2f688bf1192224c42d8317029a1be40c58b8d0a05016e11d800d10024e741bd91b508de101c03a84a30bde17b431d9147118a24bc10a8dc500b6026c09085030c321be430887230ebe1a4a04dc075094608546e2826b228e232442d88bf008220bc0a7809b03be079ca1e8d6c842b451c45f8893024a0852125c23b001a20049ce837b236a11bc03a84a31b26368c6c88d8d0c760cdc1ae824b29ba3622125c6fd0bde17b445f88c5112624bc9f6872302421d7caf8850283c7079411d800d0b360764293939d031a08b40dc81e30496364c6d18d910dfa0cdc3808da084974e74006824b1c1e37bc37e833d0e023832125d39d04960d0c19a8dfc84974e7403a84a30bd617bc2f6824b024204942818d471bfa1be422981910c76451c90988c503be24bc9a38b80849701d4251824b0772224c10a8d5d1ca6114c0c895a0877301d42518855117e05348a381911ab9092e03a84a31a8e37f40c88572842b1bf4a20863b228e15cc46283952645079611d800d1002166c0ec8527273a0dec6ff8d951c3e37c41a181250dfa08541258d4d0322053442c895103c9092e37e8125001a37fc1a191b51b920d749f68893129607964bb8e1c83b307640f282159b2a00fc6d641e58082010c6c441e383c6010401b8d3c83c736540198d4c83b338643c18509001a01d4251859b042a076431f94dd117e2324449885b03c6113c23781e50772049c9fa824b0c7e0a9cab9920906a2351a1dcce09054e355a0f1c7830c821424006823b0bd617bc400856923da57c40c5837d03c64fd40908e2906a20caa0ecc7830a1217ac2f78dbb1b12049c1dc85690316053442b88c503b10ee60068dab00ea128c227846f083634fc46481911a9508566dc800d00ea166c10a833f0497383416b88631bbd085603a859b1b420b5c4318d8e83cb364c1538d3c83c7364c14d8d8c83b301d4251914b0c7e36e20d2c00d1c0d06363ee8daf001a1f74700859b047617bc40085ed05360a9c6e58d4f08de50c48da806106f6470c9c4414b873a0e5c5d641339aba1f0c6ad408f8cb61a42037c5ef0be21c44614400d80de00342ae855b087900360a5808f00de156c03a84230bde17c400691fd0b3617b497c84ed273a11c432d84c5099e063405693dd23060a5c099861f2bbe0d6c28182ff002a048406d81df034a092c6c441a580ea108c22784a30fc2387c6d68df10fd65104893847c831b17bc2f685f1003600749d684a082e70d8c1dc414b8a4201bc03a84230b361fec3f987db10a5023e006806f00ea108c300886480df003403a859b00de181403081b727e2133a037c00d04fa023c7218c6900de01d42cd87fb0fe617b40a5851f0a0e355422a8173097e1f6c7268e3b1c6239242b687c319c505ce2cd87fb0fe608b411a81e28297003413e808f1c8631a4037859b02960694318818d1aba05cc0a081d90a4e4e746a34173801a01bc0478e4304fa31a40a581a5031a357403a84a30c621064462892f0bd617bc6ce8173035e142c69c85691aae1d7c37d81e4831b01d4251808f1c8618c420c88c5125e003403785eb0bde06346ce81af0ad21d7c1558dc30fca1f7c0f2c7210f764f920c6ce430b360504293939d031a0aac6d441e3841a1f6c3bf418d8282390c006827d18d201d42518631083222fc4188d5f006e015c203818d04e2166c40287fb0fe617bc2f6826f024a20bc0ec81e310f21be42818015003a1f6c3bf86b10dee0c220f1c09b0bda17c434c8481094238da0ecc07509461064462892f1192216c19e86fd121a1c940ef87bb0efd06960478d4d1b5a055e1558e42829711542288d4c811f003403780750b3617bc2f685f10f1e08548f695f12aa2190c29a852680df09f440487fb0fe61994aeb814a801b17ac2f7800d109e) (ReplayFast.packedGroup 6 0x11b41f487ed0dea106434a43e984660f5408c817700364cfc0ab83e909961b6e35484a087d308cc0ab858f09950f562368097036e11b40bb80610092190c39086930cae44d4aa886db0de61bd404b801d00364cfc9aa824b0a3a147c0d9831707d20f541dc43e986b251e41f484cb0f561282391c58f09411c86236871f8abe025a2c5c58b02f11b6e23686db012d1c5626d8148832f0fd40cb81568e231bec9b046658df618d43e1887b10f224dc4a586c127aa1b8ca5b40098c6a1a74204856d0df621ec30588db11ee0022249c1d5092602da0bbc049267e11b40e280950cca18740bb86b182b61ac20bbc1770cca195c32a846d009202542af869507c208fc1f5470f8166132a386cf1305363caa382cf051ff60b647df41778a3a11b4024809502ee1b6e2af869482ef11b40248095036e05da36cc5ad0b3e302a359c1d70b8f074c0164177a67e11b40e280490cca187404a815f0d62195c32d8619226a05dc28b825f0dea04541ac85c7029a0fd43fe87db07cd05de11c817704820d641e4832e8ccb012423680950abe17b2331c64308da55fc024805c8a831504955464d81ea3272312c17f027d1816079811e8c0708a493745f187ee05ec0a645ef84be03dc0a6405dab9a01722f6c64308da1a4a2f5c63f29b9178607f82fc8aeb01a4032814c8acb08c48c5910f0db213a22b0c03903ce451229ad2ff02fe140a295c63f1bad143e31d921489f70cf4a2044ef921a46bc01041f183e2053226ec1032361134e058814c89a3527466b86bf19d5120624e849b0d521652006c00d0d6511f6006872c887700342b2421b801a086a21ac00d1f2910a60068f068837003474c4419801a44ba0dac00d0369105e006955287730034af7438f801a418a1aec00d28310d3e006955a866f00343864335801a1c1218cc00d2a2d0a660068298862f003491342fb801a55920ccc00d033103d600680f484970034a174241801a46da11fc00d22b108ee006870e826f003409b4235801a0bea116c00d23790856006866283cb00348ce4179801a05e20d2c00d0ef90636006916482b30034895412d801a04b2097c00d025d055e006880a829b00341204149801a1c34a2d4133808a4f8a05fc00d0d661122037cc310f410036724806f1b72003471f82db05ae35f46f380ab00ed02f637d815881371c2c6b34077841650f203ac6190c221a42037c077017a34e404d8e4300de01d41c0823b10020a6c6a08d5b05ae351405582ed237e471c16540bd80ee08d4037409b80de0aa403a407780de0a9c03a406f9a7e01d40068e3f00de04cc0c885170ebe1e4c6d6824b1c861f743c18daf1b86114c3e495a280df003471f806f0a363622037cd3f00ea0e043c9800d1c7e08ec2f585ef045a05040c881b900de15a46e185170a0a113c6d686031b7501d66dc8e07062e063419a814900ea01dc0ab8075080a00d4134800d1c7e1f740d280570a0a4bbc45f88c905b6216c6d083191c9e02f4a2a4077882a101401a82690f26003471f85eb0bde113c22b84530ad2390c28c850503161f7404d8e271b2e049c0a6857300ee215c05f88348293085418b823f045a0a746b2811f1b0607940a443358f1e055a18cc793228a393a18bc2151a7208d616d8d5a842b355410a82351c860aac6dc424b8f26003471f8dad0c62115c9088dbb0a1e4e746e1805b1b5108d66dc800d1c7e145c70c87dd046a114c712423581721e4c31f803504d21f74204800d1c7e17ac2f88e251c921a7447788bf11922314478885b125e146c28c85051b3a393471d86fb024e453c8a284fb0aea21e4a688c9f2bd210d465b42159c62003471f85ed0be24f120f2c2ed0601078e308868e83b3130ca1641a585b638aa02dc63b00b506360068e3f0a2e3862099c0751b11026e6ae8e1f08a638b203ac00d0a3638fa037c00d0a3238fa023c34f0e3d00360068e07008e3524721405b867a480a023c05b008e147c006807500de04cc6ad406f80de011c28f8075013606340ec81a51b390766023805b1aa24ea49ed8d4505b234e20d2c00d0322381a099cda10322383203ac0470a3a1fcc3fd859b0fb601d404dc09b0f86392203ac04700ea166c11a851f045a17ac11d800d00b606e42f68b81041a12fc037886717c101be116823b008e147c006805b0372141c28e807508461f742cd87fb0fe617bc2f88e271b3e38246ab819100de1f6c5ea8bdb085e2f0a037c0470a0e147472887c31c9d016e0238507034a36ec0d2805b0266063403741a580ea011c2118429084e07643ee800d034a380414d8dca834b01d402384230852109c0ec81e303ca016c0d2813283cb003402385071c120a6c6ea41e3808e147418c41d980c247b42af8094834b0634023851d0fe61fec2cd87db00ea108c0d28e3727b60b6c6c341a5824e17ac2f886fb068a412c4bb81df12961dfc47895b309f2168438a418d808e14743f987fb0b361f6c28f807508461f7400685ef0bda17c42b68d1119c6346c2178e011c5a365c1a186fb26c257244bb406f808e14743f987fb0b361f6c02d80470a3e01d421187dd0b3608b411a8daf1b624f6c106838f00de1dfa099c05b008e147c28e800d00ea394c6d08e0d0df60d0c6e0863d2096453c0f3894b1b0623c425f93611c69016e09987c300b63702099c05b008e14746e1405b808e)) (q (ReplayFast.packedGroup 6 0x46fc63e836b069e1dc43e48c9d02ae1c8c0d7c3cf098a21d41f340bd835a0b3421981af285a11840ec8643094612fc34991ed0c9219948388ee32016411c86c90e9006a101c05186a30a3e14742838f9b220243d431e80bc8ccb26347e18ff51f82401c13684070a3a141c80686652009263613482d720ca41b483484070d3a147428390730cca41aa0d7c2cd131626340d682cd0866530417f8899207e196434986410c560bfc44c86f52aa21b8c4c3948f006e26446da8fc3201a1dc434f81f511ca062c0d78f631326230c49b853909461b043dd83eb07ce0d2c1df88eda3463f3a29cc659291e1dc40fa811b069e1bd437988ed193a03bc225849f0a72163c0ab49938842534c25184b11ffe503480348e5a91e0eec459875b11c9264616b898f853a409a4c6c2cd0866530417f88992b79262e83089899fce0b5c85f48e58ad2112c4728c9c930f3aac16b8e8a93073a9c16b8e84886704640d642cdaaa206b417f93e6835b1b7c219878f05fe1bcc37a84332bf203bc0d6822b059926067fa82db1e750b3613986850cfe1ddc20c87b10d560b320d6c6f50de605dc0d6867f04e61a143bb87b1059a1aac20c8d591c160a6c6df41ad84e61a1433f8777035a1ec416686ab08320b0416d8db4835b09cc342867f0d161ddc0d687b1290a0b2a219c4330dbd20260bb84610cc51d764a783bb180510ce3ae843304be047c900855d2aa1131e6308aef18a10656203819488671d7411384c705fe2024afc843308d245dc2c284650d0e1a0422783f704e61bd4379861313064a8c03986990d56055c1b3903f13023a2c7f38faf1f9e3fd42028637128609ac32988bf10f21fa44c2c6fd2019260e343868104e61bd43798dcf06d6006c3d882ca93030b6c731897f853a3c4a4bacbe3176d202e77182a720152026aa882cd059e542c00d811f1b9e098c40489750ad11d7626382ff023a04543ae808d0be25544a0d475d85fe11bcaa89486898f131c405897f04561a1c34082730dea1bcc17f825f0eba047c3d892010c3e154c4b7497f929e0eec309480b88de131a309cfdd1e560b6c85044c785fe57e407786692aa20b3ca85801300364ddc4bf8227023e098c12f894f0776184c32186930856195c2634613899245dc30990a110160b6c7ed497f85fe554416682cf03ae0fd4a85897d836652124bcc517041923b69bb947b017d23ae3bb882904e64ce40cb84190d56502a2fdc2ad054e17ea44dc095290a08b41e582ca90130ef4404487f91360fdc43f83cb11d9226e1fb82cd082e1aac475475d859a185c3558157059a105c30f817d0eb91fee4b583cb017d1dbe3b787fb05b6226a192c3252919184e6468cd519b2310c3098bbe92eb061c3ad831d06fd25be32b875c92db0a34016457d98022ffc603859f0af925ae16682cb0c2e551a3d0c25b07b2105a19fc7a1067e0d047ce460388de180a4adc0b128d125361e283290c3e502a43dc33510f5241e1f5890707cd251e12d83e6928b02c416847c984b607d406980f50f9124fe125917a9273196c2ba87c8926719fc0cb817907cd24a640b876c924b190419a873e92470c741f347158e2a055a48cc3d7119d245e61c85ad0b3e30b23d8c3f502ae06343d848ff8fee23fa41ac835082d242e0d081b30796105a484c1b32891241e1a583d6920716b4ac544c7a57652c426344b387d64cc406684b290ff1aac43f48ff8d5e21b23dbc7b72931218e0ff886291f30d3c0714323819e035c01683e703a60c8a1b2c365065523b60a688eb86da055a474c8d9170d21fe1e682cc891f123c43f45418a8213840a648e7884611c2471c00d089523862ba829091ab096c10648758fa221d2468c065052d233e1f3808307c1226e44d8e6508ae565a463c0d30f9122ce1be837f06960ef23c0cfe10f023e12452c82305f5228e1d5925a91373cbc79b84551cbd22561b5815686470c8c1eb47b18f6201ca448c251167121ee19b852690eb1f5c0ab48738d7e2fa2437c3cb03ea0f9a436c7590eae01ca435c2e500320fe416283cb02860532433ceaf05ae3a42432c04d1a69218e9ae80df03120d3a42bc6a902ad1e0619c90788eeb1dd43c0815690ab3cec79984511e95214e19d8f22909f04dc293484787960f8241ac3cb02991e36118823701fe3f948c7477b8ef61e340ab480b9cba3c942298f268a8301ac2a04809990615a2402c517099520068ff814e8ff7438c8598ec908a23b4a3f9c19d035205323f5c53b08e11f9689491768fc3030c5fd47df815a1274071861723160a623eec0a92a290a6613e8d59029a054414c47c9852e122c0a8814c8f831fdc3f687908f430cfc7b1459781561ab47a88597094111ee23d81788f27050c214477f8362067c1a741b3834206cc0a6477d869e037a3b9c13100591dc608d8113029915f63cc9285123a246448089070a5e085c2be4743846208dc09f47358e6a4fda396c4db0db51c9e23d808302f11c1626d85908bdb4df442a45d5826a062219fc33f068640321a6c7850d260ef41dd865706990fa68b884a087ab1d0c7aa422184760caa0bbc51707aa04740bb83e9045a1fd43fe83f5023214743ed83e304420f9a00fc01d003e006c33f85d488db1c142368f3f05aa419a236c2d705b63c721f4c2330c8611b439083e90fee195c20c85ec8e431bcca9d43e98466) (ReplayFast.packedGroup 6 0x43f229ec291023a045413bc6df21fa0aa414f861304ee411a148c29109e70b6c73182ab1e950a4608e811505b61b7c7a582a9053e184c789827797320184148861706d2256c0a6405580aa402c13b89811d1610ce22a900884ef0454a7c86df2bf209da0d6c1ad059d015636f8433022a57e413b80548867532c16d8432894f20142154433930253ec7314277889e06be0d682cf0c1e201499e41ad816225f202ac76f099245dc08e81150ede1b7c227890b290a226c2b48585059e0044a828617230600a6ada83bc803f1bcc0d680550236007c0d7867f0d1609dc0568db5291e10643b886a900521c8a13bc0550d16007c0778276803f06bc80586f3035e06b402a801f1b6a02b4a1d86850cfe10ca00fc6f3035e015434581ad002e007ca1680d70d0a20a46da87771265007e02a853d002e06b408d8113023206bc17f85431b6a1a1433f88291fce3fd47ff8637006e23bc25380570d3a22fc46588eb1f8609b40519343003e20c47d795bd0ca6456c3bc84f30a521c54802454382323a2a29ec1ad00aa04640d7868b0a7a50b406b87770a851626019871c8a871a144148db50b1d14f647594c084ef19fc7d941af80aa06bc13b81ad1c8a1bcc08d853d005203ba29ec6f31c8a1a1433f868b105211149c780bf0ea616220d7d43b04ee015417f86850cfe06b408c8017035e02b4396853d207d06be13b80550d1606b417f81190de623ac00b811b02263914342867f105206bca1680d712661fdc3578542835f391481f91bf18fa15d43aa82fb0022006c03481ae8b1f005c4994029815a1a1433f868b10521ddc20c948f282e0f3c0fa858f126600a40ee458983ea24ca29ec829237e1bcc17d4433802e1cb420c4299897e50b200fd1bf18fa0bec2ba81f5003d09de379843300aa06b43c788eb017b0b5c82c82a7130d015605e846500aa402c0d6811b05fe09dc251829904fa31f46ac801128e215d213bc0bd08d206b408d86f50de60bfc08981192876015405e86870d02113c14c827104fa46fc63e8d5906b6004400d853d0fbe1cb4120836b06e21d6c43684910292162413b82a7212516267648ec11d72186c775453d835a046c14c827d1ab20bfc63e857500d2006c00891bf04e21bcc08980bd0d0e1a0429e88ff035e090229ec3cb265d09dea1c88bf04ee0a9c44990790256429214cc055035a046481f405580aa0a6417f8898853302f4234805505fe31f40328069002214f4a1d827d1ab209c40d6811b0ee20a6425187df0fba3faa14cc1ad00aa0a6417f8c7d04fa356405e853d02362fd4032801d0036014400891bf06b61a04a1d82710d0e113c08385dd0fbe1cb4120836b06e221b43ab875b0922140c2c4462187520e8c60245899fce261c7ee8fcf200a18dc4a18841073a16222eec1ad05fe31f4034827d1ab21dc437a86f300ca006c0088681237e09c434388ff035e177229ec0bd08d2015414c80bd287614f230dd439066616268ea812a8a7b0bfc63e806500d2006c0088681237e2fd416b827d1ab209c434381ad130e0a9c37986f50ee241641b585dd0e5a06ba14cc055035a02f43408dcf00220bfc08d8113265e02ac13883cb0531015605e846900a90b8608c8e7c83b3046474b4055817a113c0d6810703b204644c389911fce015425184a709623ffc80384651b6a02b4afe8241023250ec8c0849b0c3e16243b8853d12de0b361b695bc80ab3ebc02a86371286210445f818b2b7a224c21e83bb077a40341ad833106960d547e794411ec5076617f80bd089e06b408395212bf204640ec8fe71f5e3a2c7ff863700aa044c37a811b094e0b3442041d9835a02f417f95f9023207648be829d207a129c82141d988ca18e417f93e70d324cbc22781d920820a7431c82ff2a42041c81e884102261bd408d82cd831656f443f83ba83b309a47628e9b1d9a1014a1c83c50ca622fc75a88790dfa1c0c77285091db902f605e8643101247b481f80bd08c20b340d681d9101250b425f864323da18843518e8b1d061a4c02680cf200e56f47ff8fc31b6a044c08d80a305c2186c3b8813b025a04e48028f631f9e00cc9e042e1819e050c17083ba8d470b5c29f466587520e8c651463d87d60f9c1a587b68a7318dc3e190a6862b52140a888b2835f09f46ac87c9035e51c205ec2cd05fe02f431081ad0dc60464089811b0c7a36d47458fc320163f9c136869f0c6e14e432d91ed237e31f4320835b0022006c0c18575201a1f2447c84a3128622fc4618893126e1b043dd83e707d60efc1e383311f9e1bf418a453982323a2c37a86f32aa2041c7d780550d46403433286590a72128c06b82a103162394ade4539aaa214e2332cfaf0dc6041ca1d8ff50ca61992351c6410d26092c3e7892506ae56f2332ce8b1f5e015431b84050cca128c4a182a1117e062cade8879077a1bf41a58fce8ccb18dc20291811ffe129c4778cd9117e230c43c89370e361b0231ec1ad0236044c08c82ff017a18f485f8ee30cca014402a8c7d208d199631f8ee31c8a1884083903f0cb647b48df8c7d0c820d6c008801b030644043e488f9094650e442088bf054e09dc0c5889321420ef41b18355210e51047cd463d835a0b3408c82ff0c4255444c382d70c7a22644c7463d85ae378c0d68119130e046c37a86f302260bfca1d82a7053a4164813912d0cb6))) (q (q (ReplayFast.packedGroup 6 0x17c08d883480bf026402687ea80ab00dc17f93e72672185c08980ab255a046c3fd8030806f007c01b88290dee461c17f80310dbe555400d956f0aa2507201bc05f0dbe097c01882ff2bf203bc01b822b00aa154c07a403785fe57e40778031011a00dc1fa896a80bf1b7c00f81af0776070417f80311132017c11388b280bf06bc1dd83f700be00c20d7c01f03820bfc0188899035e320c1be822700d612ec37b882b08ce15a20e0c7ef1b0103d6921822b01ea047a0d7c94f0c2503d600692010c2e113205fc3e707d60c741eb405f88ce00da02ad243023e02fc30b9200806f00c40318115023a0bfcafc80ef288a111c30b82cf01623fc4a424031803e015408c809f003e00c437b82ff00aa548420b801f00aa046401886f705fe54840d7811b02261b4c36888070ff21ffca1d86e3038209c4644887d0306004400d801d0aea03d44c3803700be1f24a3888cf09460f1c0ed95310556193c2038fc31f9e07641558fc10c9e18b449889350cfa1b043af87bb0ddd00de00f8055023200c437b82ff2a4206bc07a86d30226070443e8c890306006c403811b0aea261c00e80110556193c3168271080e201c7f38fc30d461f24a38803706c6233c251841d1f9e1edc45f81d990624d2499686f90e0614a4281900481eb007c17f80310dee03d402a41c181ea56bca908986835b0b8416b81d881eb54843a9405f897e460202ac01f00aa017c921822700621bdc40387f905fe3a7c644887d003603d4aaa8123119e0f5c1b185fb0e39017e00f82ff00621bdc02a805e81973d2c78482ab1cc5017e9218227100e1fe402f81231fd217ec644887d18060d8c07a891880bf555400d887d254d015600f8055022a047401886f7100e0bfc13b900a80ab1b7c00f82ff00621bdc40386d100aa04542aa81ac80ab007c01886f70ffe015402f93290dbe012417f8115023a201caaa85c70ab6521202fc6df003e0bfc01886f70da2015402f829128760adcafc84c922ee156c200405f900e070202ac01f05fe00c437b88070ffe015406586df022a047440387ff2bf255542ee80b100be0532200ccd50802333a065c6e3003e0bfc01886f7100e0a443ff80ca8523007c17f80310dee1b4408a811d05221ffc93386df100e5554009855b0e290a4640380830382488c3ff861b052201242ee95f91806121c235913485230a44a26841a8c37488c08a811d0ffe0ef41da819f0be2005c1bf81cb078e233a20dc41b2bf2300c94d861a8837132430d86128383045422781ad0dbd00c600f80310232027c00f803102321fd43f782ff0382106a076c0ed0ad1106e20d84168383007c17f943b0fde1fb43fa8825105200c408c841b03821ccc31189870ddf4f9400b87570ee207d427983eb07ce0cc41ab83bf0ddd188e02684bf28e246043b886230ead1bbe20387530c5a193c1558fc11ec61bbc8064753a0de0b5c8044733803e0bfc4128829006204643f787f5083607044c388df0e661d4a3abc22f120e033406981428ea7101c8048fc30c9e1a7c9f295ad1ec61d4c3b881f509e60fac1f38fcf06620d5c1df86e720191d4e11783690ea51cce16b82ab20dd14f6117853c8383106c4c381c10d4740241568fdc89e707d41e383e683830b5c0e082ab054e4172219c51d08e1070616b81c105523aba20dc11b0226106c9f386170236044c219414382a2050c1dd4433a54e51cc41a441ba7ce185c99787390526106ca9841af835e105e83282d71fe906be0d782d70866261a0d7c98708aa41ba018c01f035e00c404fc58f201500c635181af003e0bfc41288290dbe490c11387f52bf213cc3ae8f051ff23a1c7f9862d0062102434e809f082e3f3413782a51f5a1d4c1ad8757077a10f419883550f423ff47af83e70dfa510409283bf112e1ccc41c864900a2460a3aec2db1cc20aac79e47538776097c47044f3a486089c3fa875309e6101c3fa87ef2012105c316864f06fe1d5cafc8fff0d3a105c7e783bd087a0cc41aa87a1201a3d8c1f383bf0dcd1d5e12f85f1221602bc6b74753a4860eec12f88e1254d1c8e1a88d688e3b3f8476082ab21551a8e0d7801f05fe1fbc3fa882510521a8c09185fb18051a8e92182270c26105c1bd894f04be14f64708738882f0f144a38416835f14f417f80490d4606bcafc871c835f14f408a82ff0fea06bc351853d00921c76235871c835f11ac0d745c784e602140cf814d082e02c42e34715906a067c44d46a38a7a007c08a811d05fe50ec3f787f5105220ac02a86a30a7a012400f82ff0fde1fd4414882b00aa1c8c60184872a4611ac08a811d10521fbc38a85f106291c8e08a846b0fea06ba38ec115023a1fd438a822d029a067c04a4715905220943f780170e2a1d7418ad3cf06291c5604281cb0d5f1acc1f3405f8092017c0cf846b01291a8e02495f91806121c23587ef2a461fd489a93cf173205ec2f882bb0c2e536a2eec613090e0124235913517321834253453d803e0bfc3fa853d0bba402a30dc381090e314c2c245dd803e1b8c17f87f5104a20a441587ef0197015429e80ca8803310c64d8cdb2516223c20040cba012032cafc86de890f13f4046894e819718b408384c922ee3c247f38fff007a107434e809f117e232446188cb109224dc24380cb0d8215ac0ef85a70bbe401a29ec2910a7a163e77185438556) (ReplayFast.packedGroup 6 0x1b9e04b801f0d2a0464a4285b7093645dc356c39711dd17ee6b582fc8b8f0f2c36f45998f5a229226cc0bf012e007c181948509b24b24178877a89b3136404b42c7994619dc65042618a3648e2012c025208d02fe05f88ca83ef204c96740bf8a8e11bc05f40ff863a1ec43fb886d058e553413040bf8b8e0c042e3889b23921c0c36b80bf008a34cc41892cd01fe0bf41ec81f71ea2219426240bf88d6226c9188825101a48cc0e0859908ce4b5c2ad83bb0b8e1c0c1c086ad0bf645dc37b849b017e170c4b945fb80e2242c92a95030bf51ab626484670b8e1c0c96b86e70d5a1b7a485cd051f7a188a44dc3090b8f232c2e38119003e119c18192d7113644a436f489b803e0c0c2ad83bb0696022c043811d022a046423584cf18da175c44d45c78b8e232a475c747178d171e2ad83bb0696046400f838111d611ac8bb85c71fa623fe10e86de8b8f11bc08c801f00e200c447785550b8d23be8048f4b05b643f2475c11908d6132244dc2e50032226c1f382ff058a050c0a648e5930a3f3a471c2610931232e2ad83bc91470f341f1489b85ca00641f382ff07ae05343fc836905f9215e42b8308911f007c181487f8b96133a433cd6b09cd0a5614a956e90af48c4180484f849a12f2424c441091a01ca41ac20303f20532418c0450e06037a413c7cf0495202613a848a900f07fc0fa814c900b1ffc47f45dd8c1a483209ac1350bb900c66848caf179a00c467b47fba2323f2a3f5c6a509311cce157867b0cee315a1cbd5b10e650e161ce8397070a2e6a3c8cfe72bc63c22357c8230f211a9635288568297052c3578c4e8dbb4dfc9a286dd0a611f9645283b285a7139427192d7045208dc169475d8eba57e23efc67b0cf233223eed2d70ded1f26a538be68f8f185c30786908f4352149e784308edf5784666475da5ae44a23abc92306b11ce61ec826483c718640f1473399b219dc66b45c78cee171a38ecc1d0cee307a389c5f3122d065e414819689df010427746638b561f1a222c713088905de33181768bdf0fe42f745bb904e16ea10ac27d0429064e126819288fb205c91241cdaa46073205fd519017d0806273889883ef08040fb847c8e2b0ea45b147038026469a37bc4a30fc91bbe4288886867f0cfc98a46e78992128436cc5bf099d120e00984828d670df43c788b28d5f0e8c5ca412ba6da361409546a39f7a204c666469786f6548c0a8467d874a0e8c5e9466592ea0e8c1d48cc48c4733d46569509179517eea3085fa8863548c218461ba1424244258909c8bf7485c5d745dd827205322e3cd0528c232c22a9c737030115460ea802d0bbe213a29ec251175d12ce2d484b289ab310413f8c8a8967204c52e9510895311fc0f2448780964d5a223c35907b60cba222c3c906510fa61f48072883b0334069802c88370f241a5835c882f0e5c1d282ae881b0e04a30440783a6099a200c4a907d50c96153946e84730fd411c432381ca3cd217fc48b0d5d08566ac821485c307d43b842a184b6490c4bc42918cca2eb41d28bc084ef11547454239812a1acc0d9421983aa164a0edc22f016e05420ecd5a9089906be1fb8151005a053409c837e835b089c808417d82da1a5a0a3c3eb07ce0c7445140efaae603bc1cb839f177503be07782ae81eb0124ae040ef87520e945c9403799a233645df8c9b006305bc0a3401f803e00dc41486f70da6461c018855b1f65017e398896280ab07d40da4037803e0bfc01880371132046474f801f045600dc08c80b905fe00c444c80f50472017c0be877103ea0154026947109864c4407784f307ce1edc22f8e9d04321b64a458cec81df00dc00f822b0ee207d492280ef0062059c22f956280ab01542ae8037003e08ac0be877103ea06bc1f581d906ae4f941f381d3077e0cc407a84f30f6e237c08d834f00be08e402a818b02320bfc0188899020e005c0d681db00220354223844b2bb203ba0edd471005a128c02882a120520b5c7d582a51fd906b60d68867130609dc328829f080a1a7c7408e690dce3a520ecc037003e08ac0be877103ea06bc1f58055023245fa0d7c037003e08ac0be877103ea03d408c82ff006222640ed873882fb015400f822b006e046417f817b0346046c29e405f847203d402a818b003e08ac01b811b023200c4227817d035e1dc402f81f5003a49140779563088a059c30c864909e60fac1f387b706620efc0af850303720d5c0ec829105ae3d8c806840d1f9d0a467ba9073081a41420ecc8670c5a09dc34f81d884ef39ac73f8eb31d4600fc8d142398a960152115c7f5100e1bda0edc01f006e046c08982ff006222640b384d5119e0c941da41d985ae3a049c38e8c80bf017c0ec844680bf461c07787f500be1dc20ecc04d0236044c9c7941d08921bdc30687ed104a44fc19184b2835f537c16b901c82fb113c07a8055003e00dc08d811900620bfc117823900d605ec0be88e30976187437b87ed104a1d5c29e40f580aa00dc08d811305fe00c499c80ab27ce4ab430b883500d605f42264055803e03d41de83bb00aa00dc0e082ff00622264ada88b300d612ec37b87ed104a005c3ab40f5803e00dc08c82ff0062226439c405f897e49148f3913e80ab00dc08d811305fe00c499c805500d620d202ac01f05fe00dc99c811904e602ac02a93e70c2e044c9568031089a)) (q (ReplayFast.packedGroup 6 0xaf41fd88b510be24044ca83232bd20c82191cbdd1aee2dba15eccc519762d844d08bb6851f0e0457785f91236247c4348185051e139c0b5428f851e500c5fe929d16810a3e5af929d196908962df8e9c84030d2c0d780e101721574061855b131e11c421685552aba20943f687ef101a151c1c089070c7a06ec117876106fe080423984c10a4e13b41478b81126202941908d1f07f622d4480822513290a3eaae828f057a4dbc190c84f16910af66628cbf1976331c3cc852c851f2bbc920857c844b46642d38d18814b08941fd88b5120246640528c290b3e3092052c5ad014a346a112c9032abd06be1aa855d0186156c4c78471104a1fb43f78547002e06bc26786d918b21414323834b07ce1c5c42491fd274e549c3b041af8aba030c2ad898f08e2155413288250fea1fb43f7801706960f9c027876102d608941e582ef11360b1400681ae844b0f9c48395270462075c03682248507185c14792ff05a2107a061c355018503fe3fd80e08187005c4d286810d0e030c07f93a30ec20d2c19183e70eba1ffc3fc86d72a4221f4a9340ff818626943438681002e4a6c26785050ec20a0c0b580ff07cd0a0e0c083210505030e4d286870d021194a9c85550702005c070876107ee0d2c02785df0f6203943ed859b057a21d41b580c31cc625fc78447b1802e0f9c379875d82d603fe3d8836b01fd177e1fb897322ee141415e875d02d6177c3a1836b10e92696918816a83df26945b48d05195a2f2c678807b1f7a07ba311c07b0c452696a3081f68b3b22446634485890a16a42ce49959a5a34748cc8be492873c247a783451df122466668cbd25322ef23e2c2551121127e3e2849e90073e5c84190bb09de43ea193c017005a200c06d4221864e088249cc4810b2514ae80490850a563e62463cb4f15de2d4a44cc3f706d222648c78806909f30d45c18c2700f6213a2efc63d0bbd198e33189948f0b0d5c3c2920e88831a0422047af90b62fca2cec4850b3a330a331c7af0de21674639406f8cc601bc60d8c370b4630aa151c2a320111b9e37388c71dc20aa474548c7855a0a9c804474385fa1d0c2f04803891604fa326c64d0ec9002625580088cc7198c4d2441b8fda106a3b9c5c312850b2607d82c885f31a9c17c455184ea1dca112c2250aa11b8612d88c68a7309c449c4289867a0a221a6c6410699106e3fc841a871b12c429c417d871a05f22a0c8030a81123e37084438886123a498c931186a30ec2cf8c2e8887110c1fa44d989b2055a498c9310b5a1684693486790ce229217cc2f92a1526c617b8306935f3e0c8518fdd2096426a4d6cd2928c233224d5c59d17c126a661a85a51a4116ae2d5859d185d269686f89a4931f263c1dd485b97de16742d58bf0841b3c7c7d041c580c20712080c4e71132040201dd4bf041900e601d8039007e3c2201dcf6300763be209dc13b005919761b383c902ad0fd632e84e8864f0fd4193448f805a1974247400390b6000a4d3c5452589269668385a51a4511062208470926324c469649a180f612f229ac619232614d2080c4e509c6040443e499fa8c22dec5ff9299180926764c991ac92571b1c495465d81fa19724cdcee5053a41221dcc13507710bae17583b49333066c0a649979fce40f414e8ec4932b1bc463b499383a2164a4c8d2d7222622924c7c3ab006126360ad91c483ef329c5ae8baf196601ec0fb49238d52460233ec67d19720ea449147e18de6065a061c0c315de1f82061cb690186306a413c8272bad261635f872489a702bc269496ba56e02b44b5498385ae3dd24c0c19d0c5f0d3c95b45898ec618bc2c4497d87ea20cc3f5497986420de24bac07f22dd218e95280e08fc31f845ae47b981c2037c00d886287a70f4c3dc487b8a9221ec962496b8a361312499c6f70b0910864998420840f081c92b41db846e076a4a3c819259d250e2809428926745240c744b38d7e1e6c25949318b4e3482395c72b0e6e01ca492c9fd07091c5649283a30e29249659c83a5167d248e33e8bb083b3444c147818703b205423dcc6ab0f71246609a832a922f20ac9184391872241da485c6d5003e56a495b4417851a05aa1cfc41719460e7c62742c985920bf23cbc0e90f2d23fe274810118f9232e1258072914b1b8408182fc91370bb40b5488f898a02b436d47fb8ff64ada432c2ed2bcd0de643683789063373c176943e902705ac18480f705f91ad678786b51f95109637d842487a32f3435c8bd0865f04d419741dd87a20772071c0ab01c51fee05684c4840308048fe430d8b7e0c32375c8b712761baa373d09f1d7a0aac7ee412f822604ba211c42325351ab605584d985e255521fcd05921420b5c7ee4391a1460cec7ee4385870a0e445c9838b17210e461d18391188d0e5e16e85308673169c5b743158cb21a42181c13506590c0616e84e2806300c410fc3f902d7223c18040bf82d61fec19c834520a500de7a884e6806313641de83bb017e025c00f811907020d2c018875b11fe00a2018c097003e0c0c08a8119290a01c42b4831510fe1ab496b84e70dc210b49a28b8705fa4bfc9648d6b02d210ec2db880d12e60e5c01880370dce32c4654821f175d1b9e93583fd179e2f1c45a89590ba50c56aa280970092145c18a87ef24711ab6356809702321b9c4b946ad812e007c34a81190d59) (ReplayFast.packedGroup 6 0x26420aad0f71dbe0aac803406d84e201b4016413fa0b63f7c16b90a88273405416b9074823f41cc16b900c81e7328492a8ce4811b33a492a8ca4810b02cc24e405d8f061a5202ac2f51129009e013821f022a01740d980170395009e02e808d019a034c0ad8027002e1042013c08d0226009c05c805d02b60b0402a405d810a04642af801f0732005c08f825f027205540ae80f30be205740af817b00ba05aa09cc11f04be448c2ac855d28be0ebc1c0854b004e062c00f92a718222e1c09c413d88a63e3208fc085023207d40428113010a0464042825f027a004c054811f02be4ccc0ac413d810a097c08f848702ba057c9f285d7076a1cd4141411f803e157c2ae86950ab20e04384834b023e0874953411f82d6007c34a854b004e062c08f81399d8607a429590bc81131d5c1f540858112021408a8123843e06ca044c085043e02240ae81550fe6005c07940b182463c0c229846c811304fc0d64085827e06849218089010a08cc118822f04be05ac172801903de0aec17f88cf0e760d1c09e81390fae21d405885e106e20ee209ec15f0a96009c1a3813d0a4d068692183e102d607bc1728018827f06dc046411f970e0bf44529562817f18ec41b408d84be099202ec3e10796074c0eb83c712da4a1a013c02700ba033406b80d302b6047c12f855d227e0464a02405d84be047c013805d011202140ad8517002e19c202ec15b0372145ca104027841a04641068115011a009c05f811f0a3a057c1ac933d0c2a097c02e821f036604d405886de817f083408a8027041a023499e8615003e07dc08f851d0a2e15642af851f00ba0cfc39981af21ed01760d0934b0575009e283851f041a06842af854b0a2e15642138089010a047c28e825f022a087c0a6802706920d6409a870f0059009e01381150342097c10f814d003e02340fb8089010a129c05980bf00ba4b5496b88432aaa502418d8267027e08ac7b440bf822a068412f821f029a02cc05f828f274d02fe046801f067e099a013c21f022a007c04681f70112021412f81ed0dba112c30c861d123208e47a88267017e0b1c35a802705b21d12106c11f03eb007c2ae855f0d2a1b9a0dcc51f037104fe106839b0bed047e0fa811903ea0224042819f023e04fc40485ef02d504fe0fa808904be047c0ad8085011a067c150933d0c2a072c338850d027e03cc18ac21f02990a8600b86b083eb047c12f82a101ae0c5413a86290aba44fc308811308520d2c0fa85f106510c5608f82a101ae056c2ae81a30a0e44fc30a80d303ea04fc079830d843e201a150c11f02b60a82163c2d505ae0f5215ecc9d0431077610f88f8835f216c0d78bee816302c40ee428f90663d4416887b30b210a0e10f816b1c420f840ac87ad03ae0a0c4b183b484cf1ccc112411f84ce06dc0d185170a3a1c2412f816b01ee17bc08f80a9009a0a0e23b83eb07c2502443581d312da0bf2133c55d036e157c2ac801f269e0eac1c08283044a07a60f4946104cd0a0e43292a684cb099408f42678fbe0b1a0f4c26703d226b2133c67b0cee3392132c0f702d5089680490fd05ae41ba0fbc64303ed04f609e82248457303c498422584ea464c12f850112e2099a0fbc31502ed07be0eb840683d319e467341af8f5e169463741938be616ac25640c38b8a08ac1268b60814b156c2ae83bd014a058c2ad85470aba064c2ec852709da13141ef80c301a2036405c81df0aaa0e0422780170ec2050c1fb816b0dae07bc33484650d021a1c26e872d0696201c12081f701ce1d04401822503d206bc115c5c50f8a2eda0f4c225049a06be0868185123e22dc1fd859d03d206bc7de8cc4844b08042e2956916e22dd42cf8b7884032d7c5b0859f16c907be0b586d70ec20fdc06180a50326034400b80d90ab6050c2ae803102c6239c1ec834b100e0a0c3c64193818602e4052816303be15542ad855d0a8e0e04227801726ba08041ef8527032654e423286810d0e1d8416086f50de605ac19b84dd0a06136c120836706d607bc401903f0962265a0c9c54701861d942ae855b131e11c425d9233014a058c1008527002e1d840b58647032647f422686170a6a4604635419383ea11042738103032622642fd42018186082c05240c3814a15542ad855d070231b406184650ec21bd4379816b09ba08041ef897303dd08061c085db0b8608048bb81ee84030fdc3f5849b09320dac16440c38aba156c4c78471045607040528c6d02c615542a3876102d648c436b880d104a030ca1088b32b961b7a0c9c4ff0929030e1c0859b0b86030c0c984e110ce0da441a4193a3fa126c1648498818745dc273819316d2188c5e540a581861bd405241f7861a163424883e8835f331465d8b61276e2eda0c9caef03ed02960d780e112d606bc07080b90aba030c2ad898f08e210b42aa82652aba20943fa87f10fda1fbc2a383810696080443795cb044a166c29384c509da57e4177814d02d2064c1868b81126202941904193aaba0a3c15e83ed07f622d4480852f1a1a2f5c5b58c2700f6064a147c28f07f622d445c890110a214bc19185ad168a49445bf43239a1e4a745b6428f912216b44cf4225835e08042ae80c30ab6263c23895cb01c210b441287ef101a089474e834b01c202e42ae85552aba130414783218aba1554aae855b0a8e0e043b0837f02d2)))) (q (q (q (ReplayFast.packedGroup 6 0x12e02580db03f6087c0f8412f843e04ba0ecc27103b108f613886e084671f544134213843e18ba0f4cb51189200ac63041dba01209dc7fa41d7804e0eca0eac6830e4d074e11e82e8838f0964338403f823e440201ac035007e39ca061c255246e030a017c02f01b639520bbc34702ed06fe19990888377398c0f48f4a82d313acade40ff8a3e146c10280fe829f1c4c619414d8b5a0ce208ec56f0b5226aa08ad1df2bbe0de2088c30902d61b5c17e41018082053c8d7914a81eb0bbc0b540f189c60be427240b78eee1f82041c0270062020c08c86128167428416d8fdc8117058c1ac40878f220aa43ce4083816e156c0788621048a009c0458087022a047408c808301ea0ea400f81010cfa02cc3e485550cca2074a9287950b0a1ae42118ccc81e3009c2ad81010cfa02dc1d480b30aaa009c077801f0f92199412887950d720f7c66640b7810e0454041884301e2020c013801f043a156c1a387c901662eec08c827d00e219f433b847d1e9641bc4a082d511060ac2059c0270116021c08a811d0232156c0418017003e1f244a78349074a0e8c0598b85091605340a8889b016e11cc0b48bdf0926125c2c2867d0d8a19ac0888213223d05a6013855b0116047408a8087074a0e8c0598b85003e1f2408c808301ea040433e85550f4a071c40f8665282215fc6368584820304540438083108603c623384e881670e94013855b0746022c0438115023a0e041a4894f003e1f2407780170232020c07a81bb17b2179c40f83ef24c622c4059802d02a2073496087410eb22f7c5cc87a5124e1b14aff8bd28167007c013855b0f92022c0438115023a046404180f524c622dc49d88b911ae22c412481bd074a0e8c1c08349129e03bc00b81bb17b2179c40f83bf07de02cc5ef897102d2088c08082ed2b9602d41698b8f01e219f2080c1d50746007c01387c9103e0e9424980b70b0a125c1f2867d0cca1b1437685bb046502ce45385e707de253c3d29167247a0c2c15b80b303b611cc27881be8167253c1a48381029a0dec05987410202249c362867c8377009c3ad88d9030e0734185814d12e206ec2458bdf170a1e9493192d3078103d6013801701de253c1a48267063a03d4016812d026e074c31240f5804e03bc4a7831d003e1f240eb821d07b602dc3db847307b20b2407a83a521722fac5c28bdf0d721a3207acbbb177a2dec5da881701e90b261d183a90c423334660881101eb1ae42d392b88107009c2ad801701de253c1c08087011615dc01680f50106099e13383a307523252133cbab074a2e92041c08b0702009c2ad894f01de15dc0438017005a020c641801f0f920d1c1f78267102e19dc1d483a52b9e39045d9879b0e8e0b24493893d0d721ba2164c3a507521b0c36286c70cfa2e242738443092e219a133c0830ab6009c3b780270ab6253c077808b070215dc0438017005a03d4041879b02d60b24201858507ce099c332941116a9100e164855b004e05ac00f87c90d72022c1c0894f01de15dc00b848f0cfa06fc36284028593007c013855b0f9205ac35c8381129e03bc2bb801701162eec164848f0cfa1b142aa95930cc90b262ad8381004e253c0b580ef011615dc0438017005a03d40418585096619941f3826782320454233846b25ae25cc3ee91770b7a238a0dfc5550cc903d60b58407058a0c743ff87f92a4d020e013855b01de007c04180f504e6204a07ac0270ab603bc4a7838101ea187c308897881eb009c2ad80ef0106007c409816b004e156c077808301160e044a78577010e00b41a382c901ea1cf41bc40f5804e04642ad808b0702253c0778577010e00b405a80830a6204741a484d3068e0dcc133873d01ea199c03981bf0591099e2648932842b1fdc3f7821504cd0dfe40d83a52921093e040824f103e19e4780837e880f008c00982c50bc10186030846b01250d0e8f695bc864f0d0c2b941b18f1e4d020cfc64308d21a4a04ac1a9012904ee0308271008a34cc08c91dd033e06c418b8327027605321ffc7550d5d04be097945c812b009c4c040938126009c04a43f7868e21c218bc77f0e0505deadd8176821b0114a3c8483022e0c5a061c10d0b72030a1f4c7d30f9a0cd446543d5803e47b41e9c0972b790f4600b8015003a4d74338408f8c86023a1e5c7c10fb5064e0c984ac878f095488b416182c2013a1dcc0170ef212a40cb83e2814b007c05243af81b203440a8439b804e0c221ccc6fd024a20021bfc3a307fd01f6126807d10360e9c8b98a5e86d700144b1422f845e055a1a4c3f7129d0d1e0138119003e11bc34a94850eee1e2419bc21f0dbe0c8e96484d886432494077431b945631c217fc2ff195a093c5e542ff84ae14f2167d0bf216a12ac85d42c789623bfa160c15706ce10d215dc33d28850a860db80308527005400e80928507304c1158c0884cf0dac149425f9ea2133211cc53b0ad108ce35b8bea825f009c097422f8d560b3a115c5af0b46302a106c7e7293d07de321842a83eb3b9487f845521b504e609c910483e7403488082db1e9d07be87c81ed9e920b6c80341e988aa3cea0e5c027003e21cc013801f07a10026134864f0011064e0c989a8835b06b426241b984760f4c0ab41b384da00220d6c6cd0db61f6a0d0c2db208d057e0f9899882bb10ec22541598c3a18543484037806e) (ReplayFast.packedGroup 6 0x71e38582752442507c32282dc83030f7c1ee87d50f9e060416083090e1609d42a9410585ee04144d841818e160f7c1ee8329065a05fc0c080d906fa0bd40b5418187ba1c2c1ef832d00460ca40bf8181061a06f413a8737100906f617782ca83030f741a9870b07be1f641968015003a09d40e3832902fe1cdc0c08371239256f20c0c70b04ea03641be8181060d041636a8104800300040de423d80025142029c00100a50276000809c843f000498c4207800221120f3c00112590486000892681b31f543e781568137154434b4063861a0f9a023c641066601ca000c04701b2119400080578cb2575a023c057008e000472082071b360484124404783ce354c0238e230136011403181b726e1079e7028e41055236da02bc0571c2d0486ad2896481b3011c71140a9814e02a422040478002092402380578a3a0002023ce17008e55e41038d9a808f23cc466804701b208f400080571c8250c42908d8a80af015c1038d3a808f23cc46680571aa6011c47988cd047a00046e894311c81026e723821f1b36000404d85151c71026e0f38d7b12d222fc47880010bca179c27b936d024237dc04d82d91bc9087e000821f0493142471c421f9af6079cabc88f7118a25a472341e79c2e35ec0008523000214946cd8e3d1c8e079c25b85e50bc616cc000890f11e255e42888e38840f1484000404788a2087c9e94001886e0f346bd8e4b0002385c02684c3008e38e427a88f511b60ac41058de5091249147174047886e00042868e16800310dc7258e47079a35ec6db82cd0086179427a874b0002128c12482771c5e366c19d80ad040e37dc0138046886f392c7238e3d086e385c25895b7122623142f58db6886f38f47238e4b086e366c2f28db7087e092421c443fa82610e62838e38886f0f346bd804d1c7a391c72587c30bca178c2898e39282613d425184ab11ea38bc48880ad26be16d21e6ce4705b636da166c5051c7108f62f485e7087d087e8a8843681b3114421b40578bd2179c02b8453087102661ba82cc810f021c04c8347043d021e06c8099010604641a3802707024f3c02480872b7e23bc154907f20163c24ae595aa81b308f404c8083004e0e0423980d9190615a404180272a361fbc1e640d98132020c01380d9279d11ce11e80270132020c1c08755079b03643d0423d81320e2c0138083173a19e41a3811911dd026604c825b04c9026604c92488437550463186bf18f502661c080cd01a6035c089801704b6009ca38820504160c3444d835d02a202640c485d5047a0f3409b865f132224e41c2894f06b20f7c1ec91ad04350e8e3c1868e8717009c00f8bb9004e007c1d1838b174109463c287d504a111b660882f503c9119e1fb834288c748cc8aa445583ca5542209c6eb0825078612981e0889b0f14160430785ea0c1a225c3e10f5a1f6a221c2a10547417c10fc21f05360aa4822421f85463eba043c08720ad052610f814883ab087c0ea432f843e0cba220c21f12110c5e10f831687d3087c1f443b9843e0ee209dc21f02750c8e10f83228583087c160415d843e05720dcc21f0371015610f80548877087c32e4435843e1ee2214c21f10f508ce10f8232884f087c3be4303843e0c0a09ac21f0269108e10f86a48837087c25442e1843e0b8220cc21f10e9104610f8538847b087c11e4403843e1dd21f2c21f0ef50f3610f88e086f7087c2c54379843e11ea1aec21f0ae90d3e10f864c8693087c3b8400d843e003210dc21f043506d610f81b48673087c1ae4335843e0d3a199c21f06690c6610f8318860b087ca0b4199843e0662125c21f0495090610f82408477087c11d4137843e04da116c21f0459079610f81e482f3087c0bc41a5843e0692096c21f0259055e10f815685f32d0c60f8c15128e306a173c21f104a1eac12542d380c6181a12fd40b04bd09ce013830483fb1a7c41f41ab843e10620afc21f06aa03d40d582d3076a0ef40af88470be106ae10f8355035609cc3bc878b03ca0ee419183cd0ace0c24009802307c207f430242d3834e0ef2128c21f127e1f3c3c2424584a2091460d420da43619d4106410d843e0432049c04901250b1e16390e9094a43e2078d2d72bf203c2144c6d525ae23fa117c4bf2b71085610f8dcf05da006c10a822e822b009c00f8115129d088e10f82f883c319ec1bf41bd87e624aa0d5c1ab0061052611881d1029105b61a3905e820320a491840a18e0e01fc0408b3a80a718d437e80330042143cad187bf0f7a22fc02988c0813b010420286fd024a12d416989690ae604043df87bd117e231412281e1112624bc27d82bb264205b49418749115622b445488a1044624b41b0809d0d360a2202dc5831ad5014e277805b048a224c15d81bd09f61bf4092826f0082101417383c30d3e21e402983330c96158a029c053014220ba173c74907e205b4092826f0082101445588ad115222844ac8223125a34dca6c93a10c961b9434d82e70d9d0cceaf5896129b10be68a68119062d0ba618480bf804e00c2010c0bf004104f609e8e7285a718d4392920512d1024e031846301250b267cd89831ec500d601a8f6300663a2a13bc63911e2252c13b42b18156455a13bc6bf229d099e09286fd272109261a286350df64504478894b1309025610f809483f70194af641f18ffa106a06dc347226d)) (q (ReplayFast.packedGroup 6 0x39d47388e77001239ba0b1c0e10102072a07ec0fd227e183499d81631de63a4c74f82a928e63b020b1d33b227e03f4306816320363a7c15394732155058e99d913f01fa183474f82ab055a51cc7f040fd809a03f40b0c2e103fe109a07ec04d01fa038206fc0df0506169c2d28cda81bf334c1158ce28127117c06f809281fb046c0ee40938a2e141c07e90f508be03f4049816302c22e1c74f409382c203f4049900b02de3d4c1558e6682df147407e816f0a3e14a404981612016150c73c8ef5068a049c37d85ed0ac105be07e901702c2441415582a91dde0a8485440fd8126117c0b780dfa27e1834a47804d28e20d3c1a4844901be038407e830c82df058428b85070a3a05bc0f680cb03e618d437d82db20121b7cae5817f1f5e3ffc32888dc82ff02d41478d6a82df141c7a382db2009058e99e860d2689058622f86430cb207dc34980110a924c920acc7e50779052e1a081be82933ddc7b382d71f3d04a6026822e81a311a40a4801702ee190c89f804d029656f4390851f0cb647b41bd81fb28f204a406881ff082104a69d1812882970524026864328f2052c390816b02c205243c781588297052c1ae81ff274505866e391310bc1056618486f50532190c349824b0a0e06320a5d1ed075a2d9a0a4c177003e023c73d95bc82531d5c5b341099db60b5c75440f787920f9a058c3f107da0fbc63f408b81160a6c7e78fe7201a090c7b1408ba05e40f47b78243209100561e2940b0156253430f81bd065a52fc181801502fe0d2439440638702018c0454091803e1a1c1e940638cb6018c37a83810122253c379807501621a4c320864301ee1d6ca4a815723564b64a8081630b0e189a07bc9490ad102c606d854700c61bd404886f308d202c410181ff099e25cc2c240b182c611a44a7816b051a226c32d81fb002e02c4023851901ee058433840f7929e005c18683af06ea161421182c7131502c60b1838102d6226c32d81fb129e02c411a8358816307e40a4409180c603ba045c0db2b79018e37980b1002e065c031807507c5018e03180170cfe1a1437986f50162055c26d8075070205ac04589fd012206e420f408b8702018c3c1808b113619fc0fd836f01cf0c3436f40638de6005c05881970cfe01d407388d11136529403186de81cf007c3458097249102c637987f7035501d61c081090e6201d400f812880eb04242ad810907020c2412d83dd07be05bc1a3816b02b21f1c03a8385029603dc3bb807d0606039c19088d9011e254c5c380b082df0f7c084873107020ffc1c241298bb6208c3ed83cb002e11fc184410987be03ba073c2e102fe107203ec0110036105c218400b81ce09240c3800b003e2d0c0d48b7d049a01f460b807b097a10b40b78c09041a53dc33d8c1b182a4edc2ff880f0489039e0d48b7d049201f460b800b003e2d0c03d8187049a31d442e88fd25e213b442f891d10c2061425e842d02de1d1c3af8a03140a155460d82f9206a46c426e859b01ce08c45f6810907e602ec1038819227204a49db85710df656cc3368673183223ec47b91330392182c61086cb043d06a6005824900fa305c3a3801f16862fec0f084ae801709243af871d183a061c03e8c170e8e24a44b088bb17f6061c23c800b04ee2d0a0c3cbfb074a092203ec24917f601f41d381a916f901f6124807d1836481c5fd407d84922fec2a38c090a9e2df40c3801f00fa2d0a0c3c54f0492151c6048c1d17f62df41d3828b17ee1d6c0c3875f049e09f4459428b8a8e3024124828b16fa009c5a1802b0a9e306a145c2490e9230241ca828b183a19d449489611176002c5fd428b84920a2c40d8bfa8517092400f8b430cf644ea106c2490be6206493a820d1686007c60e4277804e2df2124cbfb24aa092213ac47f0355092660f8557183509162e68c20841b306c122820c8353153c92a8c1a833b194c145418d84160f641ef899c829305242934183869617f20a9cfbd0ed905363b4814d16e616845bb4065858e0b3a025c19d03520cd400b8095009601940a9418189221c12082c46f2bae195c120801f09064b2408686de810709543cb94fc80bf02ac966403b8e160d44a5f87d90faa1f3c13a81810076009c91c80830e6e017c3ad818701b20d249728d2b0d4e1b7a02fc05f0ad1020e01d81810e160d44a5f8083020a0d240c3818306e603640c682950865063600f86410f06547a082c7d50076007c3e781050c82092c1d1410580761f643858351297e04141a988d507c1041628487d90f9e017c1a887d90076009c3ea83c501060604219845f099e25cc1d0810518060d9c21d84df12f9041601d80270e16020c21983c5044e060413a87370a8e20141cb91fd116500ee01d835107c204140b44181830206341a89335078a009c1db8c0306a2009c3ec87cf00be0e0a0c6c70b06a2511ca5f8349020906061a88105266a05a61e286de820b0c2408287d504ea05a406c818d0da61caa0b4c03b0f9e1f5408293a31b8e0704385835106560f1413a86410de6090421d837102d22012082c70b06a200ec6e3832c80771c2c3e783df0faa0f741a9832d0652008c00e817f00760c3408280d905820dc40c08308838f402c85082a71dc506060e095bd0266180c086403b87ba06047a8870b07be0cb4011832906a61f649d2803b0452071c06c83710221) (ReplayFast.packedGroup 6 0xdc65c41618ab233140138b63030a247c97b83df031103a662084d5078e03a415c816083470e040d1807f28c22dd20d1c38128c22dd412983fb117221442e488bd1a2600dc622400f8f361d242ac8ab3156e009c5b081df001e0ad4443888110a2229c10f810b078649dc36180b9018e0adc61f8cad05fa08c475d400f8f36065c441800f0565065e42688ab246a042a007c28504f209ec3cd8749114225643b3871b02e20afc1e188ad114e22a442888d712ce079c08580c701760b6c00793730f9623ec48a86a10b6613e42c04171861e05c41af419384ae09545b1418d8c3e25bc211407d80fa07320c4c8210d45061e3d5823322a905fe1c6817d8c121c02025c0270095058e009816280bb11bc02e41518d160542057c0af037900ee01d872282f3046418b406b80d607620abc68903a904861ea8694821b19041f440fd8232043207cc31d06ed02161108371011901d601383ba801b031c0648b4a80170bc416887a902ad00065d780fd000215545df400182f22f440428bcd00022cec5d78679082500060bc8bd1010a2f342ab8bcf0cea2ebc000800b0dd631c2000c44f010a2f342ab8bcf175e098c4e985cf0a8a48e45e387ed0fe2513c5e280f909d210b45c3800103a250a43b98305001a142c20e942080032f3c3a383ed010a2f340bc8bd110222f244338799171600043638905024214cc458821100e905e65d78085179a05e48f8800b24c622d44ac817d177e155c2a28bcf178e16142e9417d8aaa05e65e59255175d03f692a8bca810b021407e811d8ab6161207ec179179651845d74085823a03f40bc8bcb175e10340424179803e20ac42b811d823a155c0be411d975e2f2c37981790eee04720bccbaf1796208400f8b3b179e1d4490e411d8cfe1a1441489d302f2055c26d811d23dd05f6334801f16762ebc1298bcf02fa1534475837e82fb2ebc2c2817f003e2cec1298bcf26c619a40be816a82ff007c59d8253179e4d8c45c8851116a25644418669105615545df80a10b920acc5e2827d0daa50ac005837f05be1d043a38b9f02ae45845e38fd30f562e9c185831b17a105f645c8851116a220c00f8b3b177e02842e482b3178a09f443340fd977e007c04b8ec3014203f45e788292466461c2a4831881fb19ec7704085803e02140bb846b038a0a8a042c08501bf1b9c06f95bc810b156c04281f700261e243bb8009066d02160c3817d0a3a49542af933d0c1a18543e0804901fa05fc2a485070a2e15e404980972b9a02142c88ca9194e121421790d482fb155c28e851f02fa0cfc630417d830e15242ab8cf50abe2f2c99e860d0c2a14743e0804901fa341c66a80710af2147c049841506b25714681881105fe32b4888817d116a3244469831f08b20fd42178cf0830f155c00480930312061c66a418982fe061e0dd94cb05b6076a0bfd255193505be9648567002602d42534163804602ac2f0416183a6212a03ad11124be01d20aac8e913f905461a3871e808f1bcc023414b82960e42042c42b0c1e12640428594822f112c1f540118036004408b811928f208b2029c33d00a50526246830080bb041402e41398f1e037a08fc8a52aad04260118407065903f6307872f0c8e145c1b540e39efa0d64157401d803a2d9a06fc6432ba501a6034912d1b9e0fe2066c1ab013f092c349407590362054697406f86c60d2c8af4033819a05441864009806601bc02681610446002403a80cd02d60b9400c81510ec101d6026806f02c208dca258033044600240d18547086a0da40884033806611ac3a740338a3a01bc102833f0416077c99d80090066037c00f8027013e0554283855500ea0f7c07140df809a512c01980090a3a01bc102833f041605840ef933b0a0e15742aa854701be10d407e80758cc61bc403a89ae81fb08dc1ac836f0221038e8cd92550909037e7cb909d21e23b7c87b858921f502a623580a8811b055c1e4833880df038408c806f0aaa0022037c04d01c6145c01980092676007c013811b02aa01bc2a3855b0a3a50240c9809f193a4d640ee811f0ea606243b183f906d2204a019c517012600cc283942913261fe4046892280670134a9f8c9d248a141c10c40098126145c89f85070c1e00240198993285202b424e87f9011b573409440338a2e4cec0aa913f0c1e024c28e851f0a2e141c004803301fa184499d804d02c2023408481ff03be037c2688e6d002a04e206fc01f07a2037a046c1df07b2502c09c84d124fe02343e1803e827342340ed81f50f86049e82582c88213086c93f86628067077c89f86110c1e18ac02687bb07ba0f7c0ff8161281608dc1818f7d006a00fc16493c307324202004d13f0c22183428385170a3e147499d804d01c60024a0480e128e232749ac92452552164c1a4803301be06bc0aa40df9efa0d9419f4033803e204c14b947306de0d62004d245227e18542838517009a0af402680e301fa44fc31585070a2e147c28e933b0126058c06f80331dce002477881091d1d00ce07180df0272052406f80e3055600cc8079019202a40047e28fc11fee102c09386fb0c9e028c136866082c703f428385170a3e147499d804d012642340718163001205bc7478e911d2a3a2473f8e870c9e06ca0b7c10905ae3aca084c10905ae3ab2084c3450df625dc4a588f126c20422004cf9d1cd2))) (q (q (ReplayFast.packedGroup 6 0x157400e801b0cb6477c0fd896f06e201cc371883d01320c341ad8699005e03bc1f08f83077e00ac83c8fe10f02424c092831323aa4c9a015c4211fb100a600787830c821a54390805702d5007602e87830aba10f4ade401b802e0c2407282408027004c00f83470f0619048ef95bc8027009c3f4400f801e1e0c03f83570d2a003caeb865b009d003e28c8013001e11a4284897308ca11a40b580e125ae019405685650901004e00f800f08d21e0c28c8251003e576c320861b00760452007c00f0aba0472007c46f107a56f444d83f8800b113c007865b0026005c002924b0da2006a009c013002e11fc37981aa8027003c00f8013003a2094070844f23da190c01482891216091c02c40298d9a175c44787da803b003c22795510de600a400e89530dbd007641287ad047e0f6c44d83d706e2007404240298b8e113caa889450dbd004e007865b089e00acaa881fb07ba254c073865b2bee018c034400f889e007c06e80130de6005c0a9882502d6058c337802901be007c009844f0de6005c13a955101ba00a40b581630cde1eec0ef83dd001e502c45285db030e019c25091d302b6031432186930c92135c071803f024e41ac16b90f481c73f0c7ff900b201a06cc80240df9b8e0384aac80df00af005c13a9551104a1904023810d00ae027c17384c525ae1b6a06fc6cd01c60162014c01f002e09d4aa883bd07b6502c0488111045208dc1a6802923e2218a014c3bb01da15a48e9802881bb004c22780fd2b79024632c801f02d6047c0884013802e1bcc13a801f089e004c06e95bd052602443798067002e054c41280df0ba2038e2a5850281bf004c06e86432b7a0fdc22786f300ce149c00995bd089e007caa8848301be0f6c16886de81bf1bcc20c801301ba024422786f3002e054c30695bd003e113c14980df02d20cb206fd1e905010376412844f013e1f4406e84cb0f5a3d4436f40dd889e209404f87d10fee1bcc0338013003e005c0a980dd2b7a25cc09084670526156462991fb088e0cfc0f480e281bb05dc06f4067904a190400d8160809f0414ade401b802e11fc0d2401382e203ec22788250036145c0fb91d300260cda00dc0670b9a019c28d844f003e31e437980170836013c0b880fb01ba0f6c1a5816b0b82146caa8850510ce1d0c1c482d112b6006c0da937701da0eea06ec44f0de6007c00b841b0832146c2cd8c7907020ed41b38f7d098e25d4463406782e203ec22786f3002e106caa88153104a1eec3ed87ab00ce0d5406e40678de6007c371844f027a19642938537093e019a09ec44f18f256144b98e5528de531c4cb813d068a07bc0be842082e3113c37980170836209432081618f9e027a07dc6f3003e005c20d8825089e4a6c321809f0f5a175c2658f510f561184aa8816b02224b5c07d84a082b745741754005800a492a0a9c6190c3e18441bc95f08297141c802412f84d209bc7e7410f9e9e214c7844079840a01e409740478dea011a064c33927be008c96481108057005c2ed802a818f031c0648b4116924b6c5a6410b9e4641f4843410381822152074c2ed0dbd030622780fd1d8502c60bc92cc80ab0bd4058889b08020f8418483cf0dea0ee402a83b48177469480540b186c6111423691be815f0d8c222846c81070e440a5947e80ff1e0caeb85dd0cae195406c4079804e069c0cd821280870024238402b8e62455423f8462801f0f641d583810ab2009c074800f103600ac1fe88b512b251845ac867b05bd00ae00780e907560e042ac802b0e920782015c25326c622c445388b910a222d44419461190219ec03f81e104ba0ad408587e324b1003e07483ab0702009c007802b00fe2d5a015c0270ab2056c3a4807f16c22d6c4d1867b00f22064a4f94570422083c4af895512ae248444e88a7111a17d40b8836106be166c14e831107be2d94100879b2a260f0c05c82bf0d7a0b8a007c0e907560e042ac802b190e19ec3a4800f056622144ae8082801f03a42ac83ab0056321c3a4867b19260e04007810f02e1003e2ac802b0756321c55b8c93004e2d8400780b1015e0e04074867b018202ec3a4855902061a649b981c30085040e4a281b48163156401583ab190e09fc61f80e90cf6324c0138b61089e0ec41c082590df20c44058832f0206554416884831d69040e0db8eb68163040c058400f8ab200ac1d58c8704fe30fc13e8381004e2d84074867b018202ec64988a5001e02c60588cb68183030413c810b0dde0ad2087c89d12aa020a05dc67b04f60ad44438885115e257422e863b0ed502c607583110f3e02c405d810f0422227c1af40bb9096229c1e040b1842e083c1af931f22d9003e2ac802b04fa0eac643827f187e229465b80e90e9219ec55b8c9301620e0400781c326e61e8c36483df1f7a08f2007c55900560eac6438c9304fe30fc13e80e90cf6229465b874d0162003a021c04301070f7c0a9404392be25844ac88af10a2222422d810b056a02ec0ca87a3032d003e2ac83ab190e0e041ef8fbd001e331a015c0e907560e04013881900562d6c5ab89a30cf61d24a2b949f12be25544b08211041e22bc44e88a711120d7c1b0845d02e20ad4188863f00860afc01383df25022d92015c81901064b3c0158c3d006e3212074c3ab0762156401381a316c601fc0b08cc516c63254074819322da) (ReplayFast.packedGroup 6 0x74237800d803a003401b86d703561a140b786de801b007c00e803d012e120c0058415001a5544007807b0dbe02cc02682ed05de0b440cc83c5011500f6041800d803a554400f800b082a016c00684c9007a0eec1de86df009a1bd41778f51016a0c8c39c836d062900f60c582a1003a1bd40058415001a132400e807b001600f400786d7003e1b7c01581f305da0bbc7a8815f00e6016481f83bf05b623b2006c00b003a003c00686d7003e01ec37a86df005607cc17682ef02be01cc03880a100b240fc7be818b05b615cc0928fce80b7003400f82a100b615640508fa280b7002c20a887e801b003400ec07b0dbe226c15195ad0055003604a9177094600dcaa88973281a003c86086f500f6013c25a879112e645dc00e84a3003e1b7c37b87dd00b635ac7a890f50ad6019c1e285410216080c19d812b0b8200341c980c6803b128c04a917712e6007436f4037802e05440b586d7016e06ac23f8037010703a4ade4037806e0eb41f14037803e01ec01b83e3076200ac36f8f510dee1324050407b80f60a840414039810a002c20a80390dbe57e48bb84c904e60002042c0851e1202343c78f2b054e398c2af80da811b03a425c4085811a0214237807a811b1a54042cf4b1e121b7c44d829f1e2500e601c808507523caa042c04300f7398c78486df053a226c7894043831600c201cc0390316036c01c82a11e963cac1548f088073398c7848039054e3caa01ccf091cc6062c065800f0f1e00e40218331021e0a740b98f1280870d5415740398196003c7a78f4d0702398c0058ef9128602047f187bb00f63c247908f2b11363c4c31c808506620d541a58ef900723c8c092800b053a010c018818b04ce1afc2b9408587c60fac9cf83bf03be08247918ef90576225c42c890d001501ee790816b05e23cac44d8f49011a3d3c03d808f273e043c0428095882a002a03dc355069600e403d800a811f474c7a78f491e12023c3d687a725923d44084840f1e46043c17586fd0ebe05d4005408fa2aa023a046c16b05e2003c1ab808d0f9e059c047c39b02b102361ab816b05e20f8c45183eb039e100c930843c810b3d242678f4d12e61f0c63340839e121c3403fc89b0dbd01ee7a783311e461bf43808f4c80f313f4148839f070201e40bd801f1136314c07c81c12aa20b4424195bc80f30e7c19884fd052205ec00f86e307021b7c07e898d01c2025401a800b00ae202c38c817f0eae175c26b406f86620cfc0418131010901ae005841500e20c94a614069882a465c31b8631001e43f2033c2c5064501868cb800f11bd01364ad86de80930d541de40438056398a011c62d2015002e00580198a3e013a005c04f00160124030804f001605dc221400b82d6013c00595bd05da071c05e86e72b7a003c176801901a202ea00cc6e70c8656f417a82e50032008c04791ed016e06ac23f83e2804711a4373400b82d6013c033814b0086003c321900b1ec600d4005802301a23c2416c8fc305e206c437a846902de0332011c78f00463f3c007900d076a0ef41ad818b12f5008e805800f201a18d402681b10dae1bd421d83e107c6077c3dd93c28017010c007900d0df6102c805863505ca0cc47be80af1f5e09ac026835b06ce06c436b86f500ca0ee421d802308c20f8c0058ff51f86194c0fe819c809b0ed422281d70ef209041844043a54e0bb417a806906621b7c02680270086035c1de83b309860fac3aa882301b2045a034d2a71ec600d4034804d85e60bd417686df009a0c24a3c92330202059c483830d06d206d41dd4069a54e0bb47e182f305ca1b7c08d8043097e01a47ff4043809a0bd4a38834928e601ac306804280d3028c026900b0d3e006425184c301ae033c80380691116254416183bf07c20d2c1ab88e512ee4032034c0a3081209b441d93430ada401403781371f9e00b409280511071019e0b58069254e0bb403382d70b1d01a63c7804f027206c437a806880e708ec1a583c501921132034d03f0c860b5c29f806908d2027a034d03f05b64b242b3897f0035015600f838100d20bcc068830d00a9015e373800f00ad019e83782ab1d55019637986f50119017673980599ec60a747b74057a01a3b9415390a28087010c89f404f9fce013c85e82ab05523b141509090809f2624830804f1fce42fc16d8f330d5a159c0d5404f809e262483080db08de5544900895b0245013e027865b132d013e02786f30dea3b144c490611fce0a9c4cb82152121013e4c490610d1e183c4188996808f0d5403c403b88de03f2017c33d013900ae1508f90805302a4966401d8b6e35aa00dcee31d160b6c16b94c91cc500460088132802706847d7400f8a12006c232851d0026003c28c84c5099e03c42cb401b80ba19043c1851d0686575c00780132aa21a5428c801b06ae177200dc6550cae08fc12f4013802e1e0c00986190c3e011c0f1401380ba005c3c1864100361cfc1ab801300e6196cade40138c821e0c00d873f06ae00742aa855d0a8e119428c800f0a3a133c05c84c50a12017400980170c2e0524aef86a9030256f437a824103f6063404c830d00523af4015807b029a04fa015cb81027d00a638a8665031219f407580c2803b01743c1864106ae0d0a00dc519001e1474267873b0f761314056852100ba004c00b84a30f061904014844f0a8e)) (q (ReplayFast.packedGroup 6 0x163a004c015003e002401c82d505b641c444d903e801300043c7800780020e04004800c8003000400a80131d16020402b8019073a0ea40038095009e142c2129004802700641538028800f000400c8007032200a2003c0210031000600a86e7002a56f400f821d0036046c0898027002e005404a804f0032004c02b81c700c21aec0148001019e0354003802508ca444c0368695026a0552003c00700a20c9c016812d059100a600a95bd1136008a012c095009e041c035884080433d8c00a82a71ce500661fc889b0031005605f8119068e01fc1514013802600543c780150042009c01880230dbe011c089811b02d6002c00992a7044a0bd4155845720161e1c1f28011026a07c2011c9871dc5008600a801f00260ba444d923a802b005400dc6df11360a8c1a395bc802b0464ade80130dce226c1fc80870eee1e24007811302360e2c8ec838f05f6008420c8117003e56f400986e7113647643bb8419028a1e241fc838b05f61eac043801502d60a34007800b082a005c0ab80f30a9210a40b28b87013601ac00d4021803e0f9c04480f70f6e146c130814f09ad00563d487b507cd004e009801f004e1f24006c00b082a009c00f801507f20ba41de8357001a113c34a822529be407416b804c802b05ac1768015003305b4ade401582d60bb400b8027003e0ba41de83bb254e577c34a886d002a009c11386b28027007c013860f0f92002c00c80390dbe00740598831068e003c34a8049077a00ac1a58013207e113c14e80108033007c01387c900130464005860f004e007c004800f0d2a113c00688312b7a0ef403a8015a8160464ade80ab003e256c1ed834906da0c8c2aa882c801b009c1fc803f077a012403a834b05920d6c00c850e8013002c20a80270dce10f4323400581a600ca001c003001a001401b8225113602ac07a92a700ee0022006c0370076001401b804702d6003c00f8035001a00fc164801500aa44b432d82f3009e465c18693a301c20a5c43b84a306b6452c00cc8bf112613ec828908705ae3f3a00ac00b00d200140b5800d0de6229401b8163008e0b24007803f0dea007c20a8019002a0d2c1dc83b506ce10ec120806507c61f440d6935c8033113c04894c0802b0054287400d800a00dc37a86f3001e159c12581e5033e02940064015800a00dc0238f7d025e00d400f86e3117e40fc008805d133605fc00a80190dfe3b7a00cc893080a005475a8e9b1daa1bf427d869d050e21e200ac29d00a640ba008d00d1d163d8c0298fce801b00dc05585670de6001422a82d1077e256c0f295f1001e007c02386f50496067c8cb804f01ea01cc7be889b006a1b8c0da83bd03060f642b493a301c2371c2f9815d0946172c8a589a7117e23142b58893122640fc02e8011001a16c4ac2400d801a05fc4cd4011a1f60aec841400d802a401a002c01f0dc6002c00c800f0de61bd400883f90dbe00fc011865b00de00940068063038e4e8c07080ff052e128c86982c9228e230c49b80890f7600140108609031d009600c800f0046196c0fd80110dbe0fe400f95f7061a4e8c14b855f009600940028088804b157403c40238022006436f803b2b79004600c889b002256f200cc003044a226c1514011807600da006c011006d0026055801f002e002c9538415008a088c0588031098a1e4c7a840038016002401282d70cd205ac36b8167122e040400681c1003e1054001844f0032435c80e95cb05de21bcade81b5077608e4459400382d6003400180ab05de0bb4014830d0cd205ac080800d0012005c14f82a92066050c02292a6800700a40ef802500120b5c011866902d6040400682c90416135c2589439053e232481382f305520c341fc8369076a0eec198818b000500a6004802505ae19a40b586d702ce003400f82ab055200a4118886f09e604441fc813b1d5500a6334816b0dae059c00680092466007c154802905da017c9534029920e0fe2011c01f02d603fc0064019808a113c94980c0801300dc0048f63003e03fa004c019004a008c3718029007a00240278041094613042bd8fff11861a7449b818f0f76010c7458059201a014c7e7834b295d010e0bc80768083007ca318028807b00f40228fdd0052007c23a8d3300ee51e405381228013130c004403d8cd21b9a014d00700521c6402180570cd2006401e804f008a010c02090050046070400f8857104a20a47ee805b031648440f5838703be051a02dc0ef129e1c0c03e40438082401400c9007007a013c0118029003e016474580b103be010c0f540598cd248cc1528faf00b2059cae2816b05da0d5c608943480b31b5c0b54041a00e1424014403da00e1474014c019004a007c371900d002a013c09480291ffd0056806814100820e340bf869f06623df400a8fc280531a741c6800a803300943348023003e1b8c014803d1d16537c22b812900323ffc7b180930a2e147434e84a3200e40343e186c1126a23c4388814a807b00a422782d2805302e40128669038248cc00f810303b604a403896010542002428e851700523f7401e900d200e455495087c30ec6345c5bc8d2d03124b3a026c45705423b8a012d00b0cd201348508025006e1804632404d8552402a011c633004500f64149328806f05ac006c00d006e11a400e4037806e0074007800d0dbe0bb405295bc806f) (q (ReplayFast.packedGroup 2 0xadc178815f1ec600bc7e7834b272d003600286de800f0074002c00700021e3c00087870016105400a800929be4a9c000900b000a0d541a580108013004c0b58015001a002495382ab05da1d4a009c16b002a002495382ed0045001608982710002009c0b583b3000a0ef417a83eb0b320f82006c009002a) (ReplayFast.packedGroup 1 0xc18480090002001c007900d003e001401c900b1b66002c0348381002a05ac132825b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30963 : (runProg 6 (evenMask 217) (s30963,get4 s30963 0) p30963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h40 h82 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30963 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3258 127),(R Z7268 u82 82),(R u1 Z4 1)⟩,⟨Z712,Z4152,Z712,Z712⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5143 u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2509 49),Z6460,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3508,(R (R Z7612 u40 40) u104 104),(R u20 Z161 20)⟩,⟨(R u20 Z923 20),Z4464,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1887,Z5594,Z1887,Z1887⟩,⟨Z2679,(R Z6751 u82 82),Z2679,Z2679⟩⟩,⟨⟨(R u79 Z344 79),Z3719,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u79 Z344 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4644,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2116 106),Z5810,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2929 49),(R Z6905 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3903,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z4916,Z1394,Z1394⟩,⟨Z2321,(R Z6094 u118 118),Z2321,Z2321⟩,⟨Z3110,(R Z7105 u118 118),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3274 63),Z7294,(R u65 Z27 65)⟩,⟨(R u15 Z738 15),Z4322,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1737 u42 42),Z5164,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2535 113),Z6572,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3575,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u1 Z206 1)⟩,⟨(R u20 Z978 20),(R Z4516 u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1923,(R Z5714 u96 96),Z1923,Z1923⟩,⟨(R u49 Z2712 49),(R Z6777 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z406,Z3762,Z406,Z406⟩,⟨Z1265,Z4706,Z1265,Z1265⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5864,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z2986 u42 42),(R (R Z6939 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4006 u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1410,Z4988,Z1410,Z1410⟩,⟨Z2352,(R Z6164 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3138 63),Z7169,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R (R Z7363 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z757 79),Z4368,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1797,(R Z5462 u96 96),Z1797,Z1797⟩,⟨(R u113 Z2569 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3633,(R (R Z7753 u40 40) u104 104),(R u22 Z259 22)⟩,⟨(R u22 Z1032 22),(R Z4548 u96 96),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1959,(R Z5745 u96 96),Z1959,Z1959⟩,⟨Z2774,(R Z6827 u118 118),Z2774,Z2774⟩⟩,⟨⟨Z459,Z3828,Z459,Z459⟩,⟨Z1303,(R Z4757 u96 96),Z1303,Z1303⟩,⟨Z2235,Z5968,Z2235,Z2235⟩,⟨Z3018,(R (R Z7009 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z631 15),Z4064,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1470 u30 30),Z5019,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2380 106),(R (R Z6228 u82 82) u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3189,(R Z7194 u82 82),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,(R (R Z7446 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R u79 Z791 79),Z4415,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1847,Z5555,Z1847,Z1847⟩,⟨(R u113 Z2634 113),Z6722,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3672,(R Z7792 u118 118),(R Z297 u86 86)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4600,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2016,Z5781,Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R (R Z6866 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z502,Z3864,Z502,Z502⟩,⟨Z1366,(R Z4855 u96 96),Z1366,Z1366⟩,⟨(R u108 Z2285 108),Z6032,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3073,(R Z7045 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z676,Z4106,Z676,Z676⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5050,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨Z2401,Z6320,Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3262 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R u94 Z716 94),Z4160,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5148,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6472,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z178,Z3515,(R (R Z7617 u40 40) u104 104),Z178⟩,⟨Z937,(R Z4472 u96 96),Z937,Z937⟩,⟨Z1897,(R Z5605 u96 96),Z1897,Z1897⟩,⟨Z2687,(R Z6756 u82 82),Z2687,Z2687⟩⟩,⟨⟨(R Z374 u24 24),Z3735,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4680,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5814,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2946 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z562,Z3927,Z562,Z562⟩,⟨Z1398,(R Z4955 u96 96),Z1398,Z1398⟩,⟨Z2330,(R Z6104 u82 82),Z2330,Z2330⟩,⟨(R u108 Z3114 108),(R Z7135 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3295 127),Z7304,(R u65 Z31 65)⟩,⟨(R u79 Z744 79),Z4334,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1756 106),Z5182,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2540 113),Z6588,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3591,(R Z7683 u118 118),(R u65 Z225 65)⟩,⟨(R u20 Z985 20),(R Z4524 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1931,(R Z5719 u96 96),Z1931,Z1931⟩,⟨(R u113 Z2743 113),Z6785,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3769,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1283,Z4714,Z1283,Z1283⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨Z2992,Z6974,Z2992,Z2992⟩⟩,⟨⟨(R u108 Z604 108),Z4016,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u20 Z1414 20),Z4998,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2362,(R Z6184 u82 82),Z2362,Z2362⟩,⟨(R u127 Z3152 127),(R Z7176 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,(R (R Z7382 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u15 Z761 15),Z4384,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1814,Z5512,Z1814,Z1814⟩,⟨Z2594,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u22 Z267 22),Z3641,(R (R Z7769 u40 40) u104 104),(R u22 Z267 22)⟩,⟨Z1065,Z4560,Z1065,Z1065⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5750 u96 96),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z2820 63),(R Z6846 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3832,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1314 u30 30),Z4764,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5984,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3025 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z643,Z4074,Z643,Z643⟩,⟨(R u94 Z1480 94),Z5024,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2384,Z6256,Z2384,Z2384⟩,⟨(R Z3200 u30 30),(R (R Z7200 u82 82) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R (R Z7461 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4426 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z1858 108),Z5562,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2647,(R Z6731 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z308 15),Z3682,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),Z4610,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2028 u104 104),Z5785,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2881 u24 24),Z6871,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨Z1375,Z4872,Z1375,Z1375⟩,⟨(R u108 Z2293 108),Z6044,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3094 u44 44),(R Z7050 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z692 u30 30),Z4118,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5055,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6328,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3243 63),(R Z7251 u82 82),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3266 63),(R Z7280 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z727 15),Z4174,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5155,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6536,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z189,Z3538,(R (R Z7645 u40 40) u104 104),Z189⟩,⟨(R Z964 u84 84),Z4490,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,Z5621,Z1905,Z1905⟩,⟨(R Z2696 u84 84),(R Z6761 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3745,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1248,Z4690,Z1248,Z1248⟩,⟨(R u106 Z2170 106),Z5831,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2955 113),Z6917,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z579,Z3942,Z579,Z579⟩,⟨(R u20 Z1402 20),Z4966,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2342,Z6120,Z2342,Z2342⟩,⟨Z3119,Z7144,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,(R Z7330 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z748 79),Z4350,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1773,Z5186,Z1773,Z1773⟩,⟨(R u49 Z2544 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3614,Z7735,(R u65 Z237 65)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4536 u96 96),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1941,(R Z5723 u96 96),Z1941,Z1941⟩,⟨Z2755,(R Z6791 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1288,Z4724,Z1288,Z1288⟩,⟨(R Z2212 u44 44),Z5874,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3003 106),Z6993,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z608,Z4034,Z608,Z608⟩,⟨Z1436,(R Z5004 u96 96),Z1436,Z1436⟩,⟨(R Z2369 u42 42),(R Z6204 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7182 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z88,Z3397,(R (R Z7416 u40 40) u104 104),Z88⟩,⟨(R u15 Z765 15),Z4400,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1821,(R Z5533 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2598 49),Z6672,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z282,Z3652,Z7775,Z282⟩,⟨(R Z1074 u86 86),Z4574,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1989,Z5755,Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6852,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3848,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u94 Z1321 94),Z4817,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 Z2276 108),Z6000,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3049 127),(R Z7032 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4084,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,Z5028,Z1490,Z1490⟩,⟨Z2388,(R (R Z6267 u40 40) u104 104),Z2388,Z2388⟩,⟨(R u94 Z3213 94),(R Z7223 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R (R (R Z7472 u40 40) u104 104) u118 118),Z141⟩,⟨(R u113 (R u65 Z853 65) 113),Z4440,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1867 u104 104),Z5579,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2658,Z6740,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z320 15),Z3697,(R (R Z7819 u40 40) u104 104),(R u15 Z320 15)⟩,⟨(R u88 Z1159 88),Z4620,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,Z5792,Z2096,Z2096⟩,⟨(R (R Z2885 u24 24) u40 40),Z6880,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z524 15),Z3880,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1382,Z4896,Z1382,Z1382⟩,⟨Z2302,Z6056,Z2302,Z2302⟩,⟨Z3099,(R Z7066 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z702,Z4134,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5110,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6412,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7256 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3270 63),(R Z7289 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z732 15),Z4184,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1733 u42 42),Z5160,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2531 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3561,(R Z7665 u118 118),(R Z193 u84 84)⟩,⟨Z969,Z4506,Z969,Z969⟩,⟨Z1918,Z5676,Z1918,Z1918⟩,⟨Z2700,Z6767,Z2700,Z2700⟩⟩,⟨⟨(R u88 Z391 88),Z3758,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1260,Z4696,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5853,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2965,Z6934,Z2965,Z2965⟩⟩,⟨⟨Z593,Z3976,Z593,Z593⟩,⟨Z1406,Z4977,Z1406,Z1406⟩,⟨Z2347,Z6140,Z2347,Z2347⟩,⟨(R u63 Z3127 63),(R (R Z7155 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,Z7353,(R u1 Z40 1)⟩,⟨(R u79 Z752 79),Z4358,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,Z5191,Z1787,Z1787⟩,⟨(R u49 Z2548 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z247,Z3618,(R Z7746 u118 118),Z247⟩,⟨(R u22 Z1025 22),(R Z4540 u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1945 u40 40),(R Z5730 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u22 Z2768 22),(R Z6816 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3820,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1296,(R Z4740 u96 96),Z1296,Z1296⟩,⟨(R u108 Z2223 108),Z5956,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3009,(R Z6999 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z612,Z4048,Z612,Z612⟩,⟨(R Z1444 u84 84),(R Z5009 u96 96),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2376,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2376,Z2376⟩,⟨Z3175,(R Z7189 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3418,(R (R Z7427 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u79 Z785 79),Z4408,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5549,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2623 113),Z6715,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z291,Z3661,(R (R (R Z7780 u40 40) u104 104) u118 118),Z291⟩,⟨(R u22 Z1086 22),Z4586,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1999 u40 40),Z5759,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2846 127),Z6860,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z496,Z3860,Z496,Z496⟩,⟨(R Z1338 u82 82),Z4834,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6022 u118 118),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3062 127),(R Z7038 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4098,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1532 94),Z5045,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u106 Z2392 106),(R Z6288 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u94 Z3222 94),(R Z7228 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3465,(R Z7576 u118 118),(R u20 Z157 20)⟩,⟨(R u22 (R u20 Z876 20) 22),Z4452,(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨Z1879,Z5584,Z1879,Z1879⟩,⟨(R u20 Z2666 20),(R Z6746 u118 118),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u79 Z335 79),Z3704,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z335 79)⟩,⟨Z1171,Z4632,Z1171,Z1171⟩,⟨(R Z2107 u42 42),Z5806,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2912,(R (R Z6894 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z543 79),Z3885,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1389,Z4903,Z1389,Z1389⟩,⟨Z2316,Z6072,Z2316,Z2316⟩,⟨Z3106,Z7081,Z3106,Z3106⟩⟩,⟨⟨(R u94 Z707 94),Z4144,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5138 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2477 u44 44),Z6428,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7262 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3259 127),(R (R Z7270 u82 82) u118 118),(R u1 Z5 1)⟩,⟨(R u94 Z713 94),Z4153,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1659,(R Z5144 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z6464,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z163,Z3510,(R (R Z7614 u40 40) u104 104),Z163⟩,⟨(R u20 Z924 20),Z4466,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1893,(R Z5598 u96 96),Z1893,Z1893⟩,⟨Z2681,(R Z6752 u82 82),Z2681,Z2681⟩⟩,⟨⟨(R u79 Z346 79),Z3721,(R Z7838 u118 118),(R u79 Z346 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4648,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,Z5811,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z6907 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3918,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1395,Z4917,Z1395,Z1395⟩,⟨Z2326,(R Z6096 u118 118),Z2326,Z2326⟩,⟨(R u108 Z3111 108),(R (R Z7111 u40 40) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3291 127),Z7295,(R u65 Z28 65)⟩,⟨(R u15 Z741 15),(R Z4326 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1749 106),Z5171,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2536 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3578,(R (R Z7672 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R u20 Z979 20),(R Z4518 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1924,(R Z5715 u96 96),Z1924,Z1924⟩,⟨(R u49 Z2719 49),Z6780,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1267,Z4708,Z1267,Z1267⟩,⟨(R u106 Z2179 106),Z5865,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2989 u42 42),(R (R Z6964 u40 40) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4007 u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u20 Z1411 20),Z4989,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2356,Z6168,Z2356,Z2356⟩,⟨(R u63 Z3139 63),Z7171,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R (R Z7370 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z758,Z4370,Z758,Z758⟩,⟨Z1798,Z5464,Z1798,Z1798⟩,⟨(R u113 Z2570 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3635,Z7763,(R u22 Z261 22)⟩,⟨Z1049,(R Z4550 u96 96),Z1049,Z1049⟩,⟨Z1968,(R Z5746 u96 96),Z1968,Z1968⟩,⟨Z2806,Z6839,Z2806,Z2806⟩⟩,⟨⟨Z460,Z3829,Z460,Z460⟩,⟨Z1304,Z4759,Z1304,Z1304⟩,⟨Z2241,Z5970,Z2241,Z2241⟩,⟨(R u63 Z3019 63),Z7012,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4068,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1471 u30 30),Z5020,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2381 106),(R Z6232 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3194,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R Z7451 u118 118),(R u65 Z118 65)⟩,⟨(R u79 Z793 79),Z4416,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1848,Z5556,Z1848,Z1848⟩,⟨(R u113 Z2635 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3675,(R Z7794 u118 118),(R Z298 u86 86)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4604,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R Z2024 u104 104),Z5782,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2859,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z504 106),Z3866,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1369,(R Z4857 u96 96),Z1369,Z1369⟩,⟨(R u108 Z2286 108),(R Z6036 u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3086,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z678,Z4108,Z678,Z678⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z5052,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6322 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7248 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3263 127),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u1 Z15 1)⟩,⟨(R u94 Z717 94),Z4168,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6486 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,Z3524,Z7629,Z180⟩,⟨Z943,Z4474,Z943,Z943⟩,⟨Z1899,(R Z5606 u96 96),Z1899,Z1899⟩,⟨Z2690,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2690,Z2690⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3738,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1235,Z4684,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5815,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2947 113),(R Z6914 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z565,(R Z3931 u96 96),Z565,Z565⟩,⟨(R u20 Z1399 20),Z4957,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2338,Z6107,Z2338,Z2338⟩,⟨Z3115,Z7137,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3298 127),(R Z7305 u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z745 79),Z4336,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1761,Z5183,Z1761,Z1761⟩,⟨Z2541,(R Z6596 u118 118),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z226 65),Z3593,(R Z7685 u118 118),(R u65 Z226 65)⟩,⟨(R u20 Z986 20),(R Z4530 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1932,(R Z5720 u96 96),Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3771,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1285,Z4716,Z1285,Z1285⟩,⟨Z2204,Z5870,Z2204,Z2204⟩,⟨(R u106 Z2997 106),(R (R Z6975 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z605,Z4020,Z605,Z605⟩,⟨Z1423,Z5000,Z1423,Z1423⟩,⟨Z2363,(R Z6188 u82 82),Z2363,Z2363⟩,⟨(R u127 Z3153 127),(R Z7178 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,Z7392,(R u65 Z66 65)⟩,⟨(R u15 Z762 15),Z4388,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1815,Z5519,Z1815,Z1815⟩,⟨(R u49 Z2595 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z269,Z3642,Z7770,Z269⟩,⟨(R Z1070 u86 86),Z4568,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5751 u96 96),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z2821 63),Z6848,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3842,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u94 Z1315 94),Z4766,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5990,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3030 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4076,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1481 94),Z5025,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u106 Z2385 106),Z6260,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3201 u30 30),(R Z7201 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,(R (R Z7468 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4428 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z1859 108),Z5564,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2652,Z6733,Z2652,Z2652⟩⟩,⟨⟨(R u15 Z309 15),Z3684,(R (R Z7802 u40 40) u104 104),(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),Z4612,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,Z5787,Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6872 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z513 15),Z3875,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1376,Z4890,Z1376,Z1376⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨(R Z3095 u44 44),(R (R Z7051 u82 82) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z693,Z4120,Z693,Z693⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z5056,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6344 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7253 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3267 63),(R Z7282 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z728 15),Z4176,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6537,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3553,(R Z7650 u118 118),(R Z190 u84 84)⟩,⟨(R Z965 u84 84),Z4496,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1906,(R Z5659 u96 96),Z1906,Z1906⟩,⟨(R Z2697 u84 84),(R (R Z6762 u82 82) u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u88 Z382 88),Z3746,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1256,Z4691,Z1256,Z1256⟩,⟨(R u106 Z2171 106),Z5833,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2956 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z586,Z3950,Z586,Z586⟩,⟨(R u20 Z1403 20),(R Z4968 u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2343,Z6124,Z2343,Z2343⟩,⟨Z3124,(R (R Z7145 u40 40) u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R (R Z7336 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z749 79),Z4352,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1774,Z5187,Z1774,Z1774⟩,⟨(R u49 Z2545 49),Z6608,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3615,(R Z7739 u118 118),(R u65 Z238 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4537 u96 96),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1942,(R Z5724 u96 96),Z1942,Z1942⟩,⟨Z2761,Z6792,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1290,Z4726,Z1290,Z1290⟩,⟨(R Z2214 u44 44),(R Z5886 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3004,(R (R Z6994 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u108 Z609 108),Z4036,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5006 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R Z2370 u42 42),(R (R (R Z6205 u40 40) u82 82) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7184 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,Z7422,(R u1 Z89 1)⟩,⟨(R u15 Z766 15),Z4402,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1822,(R Z5540 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2610 49),(R Z6712 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z284,Z3654,(R (R Z7776 u40 40) u104 104),Z284⟩,⟨Z1075,Z4576,Z1075,Z1075⟩,⟨Z1990,Z5756,Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R Z6854 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,⟨Z1324,Z4822,Z1324,Z1324⟩,⟨(R u108 Z2277 108),(R (R Z6003 u40 40) u104 104),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3050 127),(R Z7034 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4086,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,Z5034,Z1491,Z1491⟩,⟨Z2389,(R (R Z6268 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3215,(R Z7224 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3462,(R (R Z7473 u40 40) u104 104),(R u20 Z149 20)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4446,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨(R u20 Z2662 20),(R (R Z6741 u40 40) u104 104),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u79 Z328 79),Z3699,(R (R Z7820 u40 40) u104 104),(R u79 Z328 79)⟩,⟨(R u88 Z1161 88),Z4626,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,Z5802,Z2102,Z2102⟩,⟨(R u88 Z2892 88),(R Z6881 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z525 15),Z3881,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1383,Z4897,Z1383,Z1383⟩,⟨Z2312,Z6062,Z2312,Z2312⟩,⟨(R u108 Z3100 108),Z7069,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u94 Z703 94),Z4136,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5111,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R Z7257 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3271 63),(R (R Z7290 u82 82) u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z733 15),Z4186,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1734 u42 42),Z5161,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2532 113),Z6548,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z194,Z3566,(R (R Z7667 u40 40) u104 104),Z194⟩,⟨(R u20 Z972 20),Z4508,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1919,(R Z5708 u96 96),Z1919,Z1919⟩,⟨(R u49 Z2701 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3759,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1261,Z4698,Z1261,Z1261⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5856,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2966,Z6936,Z2966,Z2966⟩⟩,⟨⟨Z594,Z3980,Z594,Z594⟩,⟨Z1407,(R Z4980 u96 96),Z1407,Z1407⟩,⟨Z2348,(R (R Z6143 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3128 63),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3326,Z7354,(R u1 Z41 1)⟩,⟨(R u79 Z753 79),Z4362,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1788,Z5192,Z1788,Z1788⟩,⟨(R u49 Z2549 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3619,(R (R Z7750 u40 40) u104 104),(R u22 Z250 22)⟩,⟨(R u22 Z1026 22),(R Z4542 u96 96),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z1946 u40 40),(R Z5739 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u22 Z2769 22),Z6817,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1297,Z4742,Z1297,Z1297⟩,⟨(R u108 Z2224 108),Z5959,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u106 Z3010 106),(R (R Z7002 u40 40) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z618,Z4050,Z618,Z618⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5010 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2377,(R Z6212 u82 82),Z2377,Z2377⟩,⟨Z3177,(R Z7190 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,Z7430,(R u1 Z104 1)⟩,⟨(R u79 Z786 79),Z4412,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5551,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2624 113),Z6716,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3665,(R (R Z7781 u40 40) u104 104),(R Z294 u86 86)⟩,⟨(R u22 Z1095 22),Z4588,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2001 u40 40),Z5760,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6861 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3861,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1341,(R Z4838 u96 96),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6024 u118 118),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3063 127),(R Z7040 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4100,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1533 94),Z5046,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u106 Z2393 106),Z6292,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3224 u118 118),(R Z7229 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3467,Z7589,(R u20 Z158 20)⟩,⟨(R u22 (R u20 Z877 20) 22),Z4454,(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨Z1880,Z5585,Z1880,Z1880⟩,⟨(R u20 Z2667 20),Z6747,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u79 Z340 79),Z3706,(R (R Z7829 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1174,Z4634,Z1174,Z1174⟩,⟨(R Z2108 u42 42),Z5807,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6899 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3886,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1390,(R Z4910 u96 96),Z1390,Z1390⟩,⟨Z2317,(R (R Z6075 u40 40) u104 104),Z2317,Z2317⟩,⟨(R u108 Z3107 108),Z7098,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z708,(R Z4146 u96 96),Z708,Z708⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5139 u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2478 u40 40),(R Z6444 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3260 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z6 1)⟩,⟨(R u94 Z714 94),Z4155,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5146 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2516 49),(R (R Z6467 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨Z172,Z3512,(R (R Z7615 u40 40) u104 104),Z172⟩,⟨(R u20 Z925 20),Z4468,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1894,(R Z5600 u96 96),Z1894,Z1894⟩,⟨Z2684,(R Z6754 u82 82),Z2684,Z2684⟩⟩,⟨⟨Z349,Z3722,(R Z7849 u118 118),Z349⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4674,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5812,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2940 113),(R Z6908 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3922,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u20 Z1396 20),Z4919,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2328,Z6098,Z2328,Z2328⟩,⟨Z3112,(R Z7116 u118 118),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3292 127),Z7297,(R u65 Z29 65)⟩,⟨(R u79 Z742 79),(R Z4328 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1752 106),Z5178,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2537 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z218,Z3579,(R Z7676 u118 118),Z218⟩,⟨(R u20 Z980 20),(R Z4520 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1929,(R Z5716 u96 96),Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z6781,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3764,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,Z4710,Z1274,Z1274⟩,⟨(R u106 Z2182 106),Z5867,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2990 u42 42),Z6972,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z602,(R Z4008 u96 96),Z602,Z602⟩,⟨(R u20 Z1412 20),(R Z4991 u96 96),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2357,(R Z6172 u82 82),Z2357,Z2357⟩,⟨(R u63 Z3140 63),(R Z7173 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3366,(R (R Z7380 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u15 Z759 15),(R Z4378 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1812,Z5504,Z1812,Z1812⟩,⟨(R u113 Z2575 113),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z262,Z3637,(R Z7764 u118 118),Z262⟩,⟨Z1063,(R Z4552 u96 96),Z1063,Z1063⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5748 u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2814 63),(R (R Z6841 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z470,Z3830,Z470,Z470⟩,⟨Z1308,Z4762,Z1308,Z1308⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5972,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3023 63),(R Z7014 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4070,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u94 Z1478 94),Z5021,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2382,Z6244,Z2382,Z2382⟩,⟨Z3198,(R Z7198 u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3449,(R (R Z7454 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R Z810 u96 96),Z4420,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u108 Z1852 108),Z5557,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2636 113),Z6728,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3677,(R (R Z7799 u40 40) u104 104),(R Z299 u86 86)⟩,⟨Z1129,Z4606,Z1129,Z1129⟩,⟨(R Z2025 u104 104),Z5783,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2860,(R (R Z6868 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u106 Z505 106),Z3868,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1370,(R Z4858 u96 96),Z1370,Z1370⟩,⟨(R u108 Z2287 108),Z6040,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3092 u44 44),(R Z7047 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z684,Z4112,Z684,Z684⟩,⟨(R (R u94 Z1549 94) u96 96),Z5053,(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6323 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7249 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3264,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z16 1)⟩,⟨Z719,Z4170,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5153,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6488 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z185,Z3528,Z7631,Z185⟩,⟨Z960,Z4476,Z960,Z960⟩,⟨Z1900,Z5608,Z1900,Z1900⟩,⟨Z2694,(R Z6758 u82 82),Z2694,Z2694⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3739,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1236,Z4686,Z1236,Z1236⟩,⟨(R u106 Z2167 106),Z5824,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2952 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z567,Z3934,Z567,Z567⟩,⟨Z1400,Z4962,Z1400,Z1400⟩,⟨Z2339,Z6108,Z2339,Z2339⟩,⟨(R u108 Z3116 108),(R (R Z7138 u40 40) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3316 u96 96),Z7306,(R u65 Z34 65)⟩,⟨(R u79 Z746 79),Z4338,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z5184,Z1765,Z1765⟩,⟨(R u49 Z2542 49),Z6600,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,Z7733,(R u65 Z227 65)⟩,⟨(R u20 Z990 20),(R Z4532 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1933,(R Z5721 u96 96),Z1933,Z1933⟩,⟨(R u113 Z2745 113),Z6789,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1286,Z4718,Z1286,Z1286⟩,⟨(R Z2210 u44 44),Z5871,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2998,(R Z6980 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z606 108),Z4028,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1424,(R Z5002 u96 96),Z1424,Z1424⟩,⟨Z2364,(R Z6196 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R Z7179 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,(R Z7395 u118 118),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),Z4390,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,Z5530,Z1817,Z1817⟩,⟨(R u49 Z2596 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z275,Z3644,Z7772,Z275⟩,⟨(R Z1071 u86 86),Z4570,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1975 u118 118),(R Z5752 u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z2826 63),(R (R Z6849 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3845,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1318,Z4767,Z1318,Z1318⟩,⟨(R u108 Z2273 108),Z5992,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4078 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1482 94),Z5026,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u106 Z2386 106),Z6264,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3209,(R Z7218 u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R (R Z7470 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4432,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1860,Z5575,Z1860,Z1860⟩,⟨(R u20 Z2656 20),Z6735,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u15 Z315 15),Z3686,(R Z7813 u118 118),(R u15 Z315 15)⟩,⟨(R u88 Z1156 88),Z4616,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨(R (R Z2883 u24 24) u40 40),Z6878,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z518 15),Z3878,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1377,Z4893,Z1377,Z1377⟩,⟨Z2300,Z6052,Z2300,Z2300⟩,⟨(R Z3096 u44 44),Z7053,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z694 u30 30),Z4130,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5093,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6348,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7254 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),(R Z7287 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z729 15),Z4178,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1712,Z5157,Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6540,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3559,(R (R Z7653 u40 40) u104 104),(R Z191 u84 84)⟩,⟨(R Z966 u84 84),Z4498,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,(R Z5661 u96 96),Z1911,Z1911⟩,⟨(R Z2698 u84 84),(R Z6763 u82 82),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u88 Z385 88),Z3749,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1257,Z4692,Z1257,Z1257⟩,⟨(R u106 Z2172 106),Z5834,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2958 113),Z6929,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3954,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1404,Z4969,Z1404,Z1404⟩,⟨Z2344,Z6132,Z2344,Z2344⟩,⟨(R u63 Z3125 63),(R Z7150 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,Z7339,(R u1 Z38 1)⟩,⟨(R u79 Z750 79),Z4354,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1782,Z5188,Z1782,Z1782⟩,⟨(R u49 Z2546 49),(R Z6624 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R (R Z7741 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4538 u96 96),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1943,(R Z5727 u96 96),Z1943,Z1943⟩,⟨(R u22 Z2762 22),(R (R Z6811 u40 40) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3810,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1291,Z4728,Z1291,Z1291⟩,⟨Z2215,Z5890,Z2215,Z2215⟩,⟨(R u106 Z3007 106),Z6997,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u108 Z610 108),Z4040,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5007 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2371 u42 42),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,Z7424,(R u1 Z91 1)⟩,⟨(R u15 Z767 15),Z4404,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1828,Z5542,Z1828,Z1828⟩,⟨(R u113 Z2621 113),Z6713,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z286,Z3656,(R (R Z7778 u40 40) u104 104),Z286⟩,⟨(R u22 Z1082 22),Z4580,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1996,Z5757,Z1996,Z1996⟩,⟨(R u127 Z2840 127),(R (R Z6856 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3858,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u94 Z1326 94),Z4824,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6004 u40 40) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3051 127),(R Z7036 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4088,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,Z5035,Z1492,Z1492⟩,⟨Z2390,Z6272,Z2390,Z2390⟩,⟨(R u94 Z3216 94),(R (R Z7225 u82 82) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨Z150,Z3463,Z7483,Z150⟩,⟨(R u113 (R u65 Z857 65) 113),Z4448,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,Z5582,Z1873,Z1873⟩,⟨Z2664,Z6744,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z331 79),Z3701,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u79 Z331 79)⟩,⟨(R u88 Z1162 88),Z4628,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2104 u42 42),Z5803,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2903 88),(R Z6883 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3882,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1387,Z4899,Z1387,Z1387⟩,⟨Z2313,Z6068,Z2313,Z2313⟩,⟨Z3101,(R (R Z7075 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u94 Z705 94),Z4138,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5113,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6420,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3272 63),(R Z7291 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z735 15),Z4188,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1735,Z5162,Z1735,Z1735⟩,⟨(R u113 Z2533 113),(R Z6564 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R (R Z7669 u40 40) u104 104),(R u1 Z195 1)⟩,⟨(R u20 Z973 20),Z4512,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1920,(R Z5712 u96 96),Z1920,Z1920⟩,⟨(R u49 Z2706 49),Z6775,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u88 Z396 88),Z3760,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1262,Z4700,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5859,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z2976,Z6937,Z2976,Z2976⟩⟩,⟨⟨(R u108 Z595 108),Z3996,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u20 Z1408 20),Z4981,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2350,(R (R Z6144 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u63 Z3136 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,(R (R Z7355 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z754 79),Z4364,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1789,(R Z5432 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2550 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u22 Z255 22),Z3620,(R (R Z7751 u40 40) u104 104),(R u22 Z255 22)⟩,⟨(R u22 Z1027 22),(R Z4544 u96 96),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1948 u40 40),(R Z5742 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u22 Z2771 22),(R (R Z6822 u40 40) u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z452 65),Z3826,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1298,Z4747,Z1298,Z1298⟩,⟨(R u108 Z2225 108),Z5960,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z3011 106),Z7006,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z621 15),Z4052,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5011 u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2378,(R Z6220 u82 82),Z2378,Z2378⟩,⟨Z3182,(R Z7192 u82 82),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,Z7431,(R u65 Z115 65)⟩,⟨(R u79 Z788 79),Z4413,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5553,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2632 113),Z6719,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z295,Z3666,Z7784,Z295⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4590,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R Z2002 u40 40),Z5779,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6863 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z500 106),Z3862,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1343,(R Z4850 u96 96),Z1343,Z1343⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6028,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3068,(R Z7043 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z669,Z4102,Z669,Z669⟩,⟨(R u94 Z1536 94),Z5047,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2394,Z6300,Z2394,Z2394⟩,⟨(R u63 Z3232 63),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z159,Z3498,(R (R Z7590 u40 40) u104 104),Z159⟩,⟨Z917,Z4456,Z917,Z917⟩,⟨Z1885,Z5586,Z1885,Z1885⟩,⟨Z2668,(R Z6748 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u79 Z341 79),Z3716,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u79 Z341 79)⟩,⟨Z1181,Z4636,Z1181,Z1181⟩,⟨(R u106 Z2110 106),Z5808,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2921 49),(R Z6901 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3898,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1392,Z4912,Z1392,Z1392⟩,⟨Z2318,(R (R Z6076 u40 40) u104 104),Z2318,Z2318⟩,⟨Z3108,(R (R Z7100 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u94 Z709 94),(R Z4148 u96 96),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5140 u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6448,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),(R Z7264 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3261 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u1 Z9 1)⟩,⟨Z715,Z4156,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5147 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2517 49),(R (R Z6468 u40 40) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z174,Z3514,(R (R (R Z7616 u40 40) u104 104) u118 118),Z174⟩,⟨(R u20 Z926 20),(R Z4470 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1896,(R Z5604 u96 96),Z1896,Z1896⟩,⟨Z2685,(R Z6755 u82 82),Z2685,Z2685⟩⟩,⟨⟨Z353,Z3733,Z353,Z353⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4676,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5813,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2943 113),(R Z6909 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3923,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1397,Z4920,Z1397,Z1397⟩,⟨Z2329,Z6100,Z2329,Z2329⟩,⟨(R u108 Z3113 108),Z7131,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3293 127),(R (R Z7300 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z743 79),Z4332,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1755 106),Z5179,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2538 113),Z6580,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z7682,(R u65 Z221 65)⟩,⟨(R u20 Z984 20),(R Z4522 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1930,(R Z5717 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2739 113),Z6783,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3765,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1282,Z4712,Z1282,Z1282⟩,⟨(R u106 Z2187 106),Z5868,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2991 u42 42),Z6973,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z603,Z4012,Z603,Z603⟩,⟨Z1413,Z4993,Z1413,Z1413⟩,⟨Z2358,(R Z6176 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R Z7175 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u65 Z63 65)⟩,⟨(R u15 Z760 15),(R Z4380 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1813,(R Z5510 u96 96),Z1813,Z1813⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z6647 u40 40) u104 104) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u22 Z263 22),Z3639,(R Z7766 u118 118),(R u22 Z263 22)⟩,⟨Z1064,Z4556,Z1064,Z1064⟩,⟨(R Z1972 u104 104),(R Z5749 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2815 63),Z6844,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z471,Z3831,Z471,Z471⟩,⟨(R Z1311 u30 30),Z4763,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5980,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3024 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4072,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1479 94),Z5023,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2383,Z6248,Z2383,Z2383⟩,⟨(R Z3199 u30 30),(R Z7199 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R Z7459 u118 118),(R u65 Z127 65)⟩,⟨Z811,Z4422,Z811,Z811⟩,⟨(R u108 Z1853 108),Z5558,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2645,(R Z6729 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3680,(R (R Z7800 u40 40) u104 104),Z300⟩,⟨Z1148,Z4608,Z1148,Z1148⟩,⟨(R Z2027 u104 104),Z5784,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2880 u40 40),Z6870,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,⟨Z1371,Z4859,Z1371,Z1371⟩,⟨(R u108 Z2288 108),Z6042,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3093,(R Z7049 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z689,Z4116,Z689,Z689⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z5054,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6324 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3265 63),(R Z7279 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),Z4172,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5154,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6492,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3536,Z7644,(R Z188 u84 84)⟩,⟨Z961,Z4482,Z961,Z961⟩,⟨Z1901,Z5615,Z1901,Z1901⟩,⟨(R Z2695 u84 84),(R Z6760 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3742,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1247,Z4688,Z1247,Z1247⟩,⟨(R u106 Z2168 106),Z5827,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2953 113),(R Z6916 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z576,Z3938,Z576,Z576⟩,⟨Z1401,Z4964,Z1401,Z1401⟩,⟨Z2341,Z6112,Z2341,Z2341⟩,⟨(R u108 Z3117 108),Z7139,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z35,Z3317,(R (R Z7325 u40 40) u104 104),Z35⟩,⟨(R u79 Z747 79),Z4340,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,Z5185,Z1770,Z1770⟩,⟨(R u49 Z2543 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R (R Z7734 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4534 u96 96),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1934,(R Z5722 u96 96),Z1934,Z1934⟩,⟨(R Z2750 u118 118),Z6790,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3774,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,Z4720,Z1287,Z1287⟩,⟨(R Z2211 u44 44),Z5872,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3002,Z6992,Z3002,Z3002⟩⟩,⟨⟨(R u108 Z607 108),Z4032,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1430,(R Z5003 u96 96),Z1430,Z1430⟩,⟨Z2368,(R Z6200 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3162 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3395,(R Z7397 u118 118),(R Z87 u82 82)⟩,⟨(R u15 Z764 15),Z4392,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1818,(R Z5532 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2597 49),(R Z6668 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z277,Z3647,Z7773,Z277⟩,⟨(R Z1072 u86 86),Z4572,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5753,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2829,Z6850,Z2829,Z2829⟩⟩,⟨⟨(R Z484 u42 42),Z3847,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 Z1320 94),(R Z4815 u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 Z2275 108),Z5996,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3045 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4080 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1483 94),Z5027,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u106 Z2387 106),(R (R Z6266 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u94 Z3210 94),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨Z139,Z3458,(R (R Z7471 u40 40) u104 104),Z139⟩,⟨(R u49 (R u1 Z831 1) 49),Z4436,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1864 108),Z5577,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u20 Z2657 20),Z6739,(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u15 Z318 15),Z3688,(R Z7815 u118 118),(R u15 Z318 15)⟩,⟨(R u88 Z1158 88),Z4617,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,Z5791,Z2095,Z2095⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6879 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z519 15),Z3879,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1381,Z4894,Z1381,Z1381⟩,⟨Z2301,Z6054,Z2301,Z2301⟩,⟨(R Z3097 u44 44),(R (R Z7061 u40 40) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z695 u30 30),Z4132,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5106,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6404,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3269 63),(R (R Z7288 u82 82) u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z731 15),Z4180,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1724,Z5159,Z1724,Z1724⟩,⟨(R u113 Z2530 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3560,Z7657,(R Z192 u84 84)⟩,⟨(R Z967 u84 84),Z4500,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1912,Z5668,Z1912,Z1912⟩,⟨(R Z2699 u84 84),Z6764,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z390,Z3756,Z390,Z390⟩,⟨Z1259,Z4694,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5837,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2961,(R Z6930 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z590 u44 44),Z3955,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u20 Z1405 20),Z4970,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2345,Z6136,Z2345,Z2345⟩,⟨(R u63 Z3126 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,(R Z7341 u118 118),(R u1 Z39 1)⟩,⟨(R u79 Z751 79),Z4356,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,Z5189,Z1786,Z1786⟩,⟨(R u49 Z2547 49),Z6628,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z244,Z3617,Z7744,Z244⟩,⟨Z1023,(R Z4539 u96 96),Z1023,Z1023⟩,⟨Z1944,(R Z5728 u96 96),Z1944,Z1944⟩,⟨Z2767,Z6815,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1292,Z4732,Z1292,Z1292⟩,⟨(R u108 Z2217 108),Z5918,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3008 106),Z6998,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u108 Z611 108),Z4044,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1443 u96 96),(R Z5008 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u106 Z2375 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3166 127),(R Z7187 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,Z7426,(R u1 Z92 1)⟩,⟨(R u15 Z768 15),Z4406,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1834,Z5548,Z1834,Z1834⟩,⟨(R u113 Z2622 113),(R Z6714 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z288,Z3658,(R (R Z7779 u40 40) u104 104),Z288⟩,⟨(R u22 Z1083 22),Z4584,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z1998 u40 40),Z5758,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2841 127),Z6859,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3859,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u94 Z1327 94),(R Z4827 u96 96),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6008,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3057 127),(R Z7037 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4092,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,Z5043,Z1499,Z1499⟩,⟨(R u106 Z2391 106),Z6280,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u94 Z3219 94),(R Z7226 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3464,(R (R Z7571 u40 40) u104 104),(R u20 Z151 20)⟩,⟨(R u22 (R u20 Z875 20) 22),Z4450,(R u22 (R u20 Z875 20) 22),(R u22 (R u20 Z875 20) 22)⟩,⟨Z1874,Z5583,Z1874,Z1874⟩,⟨(R u20 Z2665 20),Z6745,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u79 Z334 79),Z3703,(R (R Z7827 u40 40) u104 104),(R u79 Z334 79)⟩,⟨(R u88 Z1165 88),Z4630,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2105 u42 42),Z5804,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6884 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z539 79),Z3883,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1388,Z4900,Z1388,Z1388⟩,⟨Z2314,Z6070,Z2314,Z2314⟩,⟨(R u108 Z3105 108),Z7078,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z706,Z4140,Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5118,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6423 u40 40) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z7261 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3273 63),(R (R Z7292 u82 82) u118 118),(R u65 Z26 65)⟩,⟨(R u15 Z736 15),Z4316,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1736 u42 42),Z5163,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2534 113),Z6568,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3574,(R (R Z7670 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R u20 Z974 20),(R Z4514 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1922,(R Z5713 u96 96),Z1922,Z1922⟩,⟨(R u49 Z2707 49),Z6776,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3761,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1264,Z4704,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5863,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z2978,Z6938,Z2978,Z2978⟩⟩,⟨⟨Z599,Z4000,Z599,Z599⟩,⟨(R u20 Z1409 20),Z4982,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2351,Z6148,Z2351,Z2351⟩,⟨(R u63 Z3137 63),(R Z7168 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,(R Z7360 u118 118),(R u1 Z43 1)⟩,⟨(R u79 Z755 79),Z4366,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1791,(R Z5460 u96 96),Z1791,Z1791⟩,⟨(R u49 Z2551 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u22 Z257 22),Z3632,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u22 Z257 22)⟩,⟨(R u22 Z1031 22),(R Z4546 u96 96),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1957,(R Z5743 u96 96),Z1957,Z1957⟩,⟨(R u22 Z2773 22),Z6826,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z455,Z3827,Z455,Z455⟩,⟨Z1302,Z4749,Z1302,Z1302⟩,⟨Z2230,(R Z5964 u82 82),Z2230,Z2230⟩,⟨Z3013,(R Z7007 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z622 15),Z4062,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,Z5012,Z1447,Z1447⟩,⟨(R u106 Z2379 106),(R (R Z6226 u82 82) u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3188,(R Z7193 u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R Z7432 u118 118),(R u65 Z116 65)⟩,⟨(R u79 Z789 79),Z4414,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1846 108),Z5554,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2633 113),Z6721,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3668,Z7791,(R Z296 u86 86)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z4592,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2015,Z5780,Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R (R Z6865 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z501 106),Z3863,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1364,(R Z4854 u96 96),Z1364,Z1364⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6030,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3071,(R Z7044 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,⟨(R u94 Z1545 94),Z5049,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2398,Z6304,Z2398,Z2398⟩,⟨(R u63 Z3233 63),(R Z7234 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3506,Z7604,(R u20 Z160 20)⟩,⟨(R u20 Z922 20),Z4462,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1886,(R Z5587 u96 96),Z1886,Z1886⟩,⟨Z2678,(R Z6749 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z343 79),Z3718,(R (R Z7831 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R u88 Z1218 88),Z4640,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2115 106),Z5809,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2926 49),(R Z6904 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3902,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,Z4915,Z1393,Z1393⟩,⟨Z2319,Z6080,Z2319,Z2319⟩,⟨(R u108 Z3109 108),Z7104,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u94 Z711 94),Z4150,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1629 u30 30),(R Z5142 u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2504 u104 104),Z6456,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30963 ok30963)
