import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s35162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 111055640952852) (lf 57349)) (node (lf 1035923583015338118) (lf 981902377450422358) (lf 7748542345840383574084) (lf 1035923583015338118)) (node (lf 59929625469003) (lf 864791188845625398) (lf 59929625469003) (lf 59929625469003)) (node (lf 202318730371180) (lf 127556905590858) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 9740205152082650513412) (lf 3514795) (lf 1062939679261163556) (lf 9740205152082650513412)) (node (lf 92487031319405306755432466) (lf 117658213859368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553853078) (lf 8043744299713359953998) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 1044926382142177288) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422740499) (lf 98966986522676) (lf 7231925411090868355114) (lf 3422740499)) (node (lf 1515577) (lf 123155772080204) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095537184) (lf 1098983321835044876) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719069) (lf 801717702841499660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 188431) (lf 1008913530995081268) (lf 1062947375842787378) (lf 188431)) (node (lf 11806492703664705601568) (lf 136347495530536) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803301) (lf 93464864194602) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457287) (lf 9002902897670079692812) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1098987168514752532) (lf 1335431)) (node (lf 10994736881380117200906) (lf 85771570970640) (lf 9003074065242245660740) (lf 10994736881380117200906)) (node (lf 13893165199) (lf 1008908577555447866) (lf 13893165199) (lf 13893165199)) (node (lf 7986913395) (lf 129749620613208) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624369291) (lf 3457393) (lf 1044950573277397028) (lf 13624369291)) (node (lf 33538661834789) (lf 1135002774078980142) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 860277697908342792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950812216) (lf 1044932979212042248) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691175955) (lf 119857707450458) (lf 9002920928561263624234) (lf 3691175955)) (node (lf 12953526455) (lf 1080987066341130336) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 6376062996) (lf 1990885) (lf 1990885)) (node (lf 115457138689183988937637950) (lf 1044925282898968588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830161) (lf 1135007172595253302) (lf 8707746009480191049784) (lf 6509830161)) (node (lf 42336097181701) (lf 9150395804158429397038) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906726091) (lf 882810542673657912) (lf 15906726091) (lf 15906726091)) (node (lf 3522833) (lf 1099005861823414284) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 6272640672762163413028) (lf 2483200005)) (node (lf 15906152589) (lf 1116971880478474256) (lf 1044956073385754698) (lf 15906152589)) (node (lf 50033618214931) (lf 9150593972437638709312) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 7231754255613330292744) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 3187075) (lf 801731997163995174) (lf 1171471)) (node (lf 101716973740197) (lf 100066027733046) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956382669815962) (lf 127556167729160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410180968632) (lf 7453367386077380771848) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10738647176) (lf 13086818344) (lf 882803388063383602) (lf 10738647176)) (node (lf 102816351084699) (lf 1008905279020367912) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 891817740586237988) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 7305712370893166362636) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351843) (lf 107215269199936) (lf 1099005864776204344) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 6863008549512073887796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 120952655151164) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162407) (lf 127554489204756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 8117369123332002562084) (lf 10134560903)) (node (lf 1581231) (lf 1008885487811231760) (lf 1062977070173093980) (lf 1581231)) (node (lf 16376365266) (lf 1135026961187029064) (lf 16376365266) (lf 16376365266)) (node (lf 139104933028021) (lf 127552475791368) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035172900632860393480) (lf 13086818339) (lf 1098969576328626214) (lf 10035172900632860393480)) (node (lf 65424633258007) (lf 981890282352754752) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980386013) (lf 76972189777932) (lf 16980386013) (lf 16980386013)) (node (lf 68727732084845) (lf 9002920909869565952008) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 963865988708352046) (lf 8117459203021131530290) (lf 14698373275)) (node (lf 1564735) (lf 105558217064488) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 860280998456541222) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 945832893065166860) (lf 17248952513) (lf 17248952513))) (node (node (lf 30239724216359) (lf 1135014321366990912) (lf 127556905418812) (lf 30239724216359)) (node (lf 58829979623499) (lf 963869282075738164) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449731119) (lf 1098986074036666436) (lf 7449731119) (lf 7449731119)) (node (lf 3227955) (lf 97862440861716) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 15569747988) (lf 548869)) (node (lf 22542605918217) (lf 1135024766928781398) (lf 8707773037675025088580) (lf 22542605918217)) (node (lf 51132458639373) (lf 100060658991158) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 115461539430482) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 3260771) (lf 882795692824231972) (lf 1138699)) (node (lf 102816485367955) (lf 136349911810088) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426882121) (lf 8855419057754612645974) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 7231889363602151653384) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 102265521406010) (lf 828755793951522858) (lf 12013723795)) (node (lf 35737953558569) (lf 1008919576698421326) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304993) (lf 105014500835348) (lf 15101304993) (lf 15101304993)) (node (lf 1153060609606975724) (lf 909804095509004300) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319063) (lf 837769597188259894) (lf 9003001997752602951730) (lf 1319063)) (node (lf 1153027620231119008) (lf 1117010363385823272) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136355080093924) (lf 990885382885965866) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260681) (lf 1044946173620207628) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3424585) (lf 1098989367538040852) (lf 1597579)) (node (lf 12550758539) (lf 864776900026302480) (lf 127556637098054) (lf 12550758539)) (node (lf 16175079631) (lf 927847081589669952) (lf 16175079631) (lf 16175079631)) (node (lf 7986896979) (lf 127558113550428) (lf 7986896979) (lf 7986896979))) (node (node (lf 42332338626571) (lf 3178869) (lf 1044956070835617828) (lf 42332338626571)) (node (lf 64324987412517) (lf 98966516072500) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139091) (lf 860288693024784392) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 828737104132898824) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237139) (lf 136350381867128) (lf 1062942977796276266) (lf 1237139)) (node (lf 136902151184565) (lf 1135039057962696816) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990887) (lf 129755190755348) (lf 1990887) (lf 1990887)) (node (lf 2105535) (lf 747674507984289804) (lf 2105535) (lf 2105535))) (node (node (lf 12953329821) (lf 107214866546746) (lf 9002920936257845018680) (lf 12953329821)) (node (lf 11953940559313576148996) (lf 9297996778346138517550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 105015709204536) (lf 16846250187) (lf 16846250187)) (node (lf 3277077) (lf 90163980304404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3195219) (lf 7453232293481722200100) (lf 11074084997)) (node (lf 61026049810471) (lf 7896017190651223769104) (lf 9003074068540780544074) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 119852807848008) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867109) (lf 8707493781512778776584) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3154239495) (lf 3416479) (lf 1044932981225308198) (lf 3154239495)) (node (lf 101167217918116) (lf 1116992773615976502) (lf 101167217918116) (lf 101167217918116)) (node (lf 68725718605901) (lf 1098983321566609416) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255135803) (lf 1044942874816839688) (lf 8255135803) (lf 8255135803))) (node (node (lf 12349341832) (lf 117660831105064) (lf 1062947375842558002) (lf 12349341832)) (node (lf 855786745484361882) (lf 837769590141796392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778560549) (lf 945860936114782244) (lf 6778560549) (lf 6778560549)) (node (lf 8658034753) (lf 8707664920497642422284) (lf 8658034753) (lf 8658034753))) (node (node (lf 1351717) (lf 927848738507571264) (lf 945863679390810172) (lf 1351717)) (node (lf 963883583311200390) (lf 837768491569725492) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177957) (lf 134148203995196) (lf 16175177957) (lf 16175177957)) (node (lf 3506473) (lf 93462515236884) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 828752495416639524) (lf 13355835527)) (node (lf 1581201) (lf 1134986279256686608) (lf 1581201) (lf 1581201)) (node (lf 1761367) (lf 963883575726948428) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 6272631650169745866760) (lf 16980549861) (lf 16980549861))) (node (node (lf 1224996691971784712) (lf 783715955024183312) (lf 9002893904764476096550) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 1135012669683630144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520860) (lf 909832137485139980) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 127552476348424) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87971467575436) (lf 1116988376039227438) (lf 7748542335944778924082) (lf 87971467575436)) (node (lf 516143) (lf 1135012667535654952) (lf 516143) (lf 516143)) (node (lf 13208400242012120989734) (lf 105014501015590) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3187075) (lf 1098955282677465100) (lf 3187075) (lf 3187075))) (node (node (lf 56628540153895) (lf 119859854393416) (lf 15569977404) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 1135006070465953844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 108864469663814) (lf 16040943823) (lf 16040943823)) (node (lf 3359031) (lf 101159096746004) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 107758045659156) (lf 77978150488493595035746308)) (node (lf 1333096278779019272) (lf 1080983768276009050) (lf 990899676335767620) (lf 1333096278779019272)) (node (lf 12249124504285601103884) (lf 1135007169977581622) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177961) (lf 127557442461778) (lf 16175177961) (lf 16175177961))) (node (node (lf 5033517067) (lf 3178861) (lf 9002893903664964468772) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 864786796436258862) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549304248956297302) (lf 8855446081551400173658) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577650871) (lf 8707628889501600137224) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 13087506504) (lf 127554757820458) (lf 14161436819)) (node (lf 66524816023605) (lf 1008923974744932438) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 6375833620) (lf 942181) (lf 942181)) (node (lf 1153060609204256988) (lf 1098955282677137420) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1269903) (lf 100066497495094) (lf 101160975827000) (lf 1269903)) (node (lf 614467) (lf 1135026961187029032) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 882810542271004722) (lf 7449976939) (lf 7449976939)) (node (lf 3244301) (lf 8707809035685718540300) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3244363) (lf 15569977364) (lf 1089541)) (node (lf 1400997) (lf 963856091828633616) (lf 8707854103567829532742) (lf 1400997)) (node (lf 16107962574) (lf 1116998268757803072) (lf 16107962574) (lf 16107962574)) (node (lf 7718199347) (lf 129757942218847) (lf 7718199347) (lf 7718199347))) (node (node (lf 1207006482449645572) (lf 3342709) (lf 1099005863434027044) (lf 1207006482449645572)) (node (lf 64325524332597) (lf 981883685282988084) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139035) (lf 882780300131205128) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283577) (lf 891787497708158984) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 95668450738216) (lf 1062977066817650730) (lf 12282159251)) (node (lf 1531963) (lf 1116988373152940072) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 860280998322323492) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 765688906493804556) (lf 2023663) (lf 2023663))) (node (node (lf 1843361) (lf 963877535123947578) (lf 990893079266000952) (lf 1843361)) (node (lf 1630279) (lf 95662612480046) (lf 1630279) (lf 1630279)) (node (lf 68726792478797) (lf 1098979471933562936) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490079) (lf 127554354970644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 1044928583044513828) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 7084387473004291375120) (lf 1044956073922625618) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 138546787221576) (lf 14698569875) (lf 14698569875)) (node (lf 13724936101522781798452) (lf 801715503818244104) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892722831) (lf 3539325) (lf 1044936279760240678) (lf 13892722831)) (node (lf 134152566751396) (lf 102265050988602) (lf 134152566751396) (lf 134152566751396)) (node (lf 1567320846489067610) (lf 860277698176778252) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 1044943974328483848) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 136350381572136) (lf 7748515314347014651954) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 1008906378532012072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241445) (lf 990896932388569124) (lf 15638241445) (lf 15638241445)) (node (lf 17249050873) (lf 7748461250260765179916) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773348927599102173218) (lf 981891934036115520) (lf 1062957271447273532) (lf 10773348927599102173218)) (node (lf 40136939708425) (lf 864790089333997620) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 945863686705791044) (lf 1957999) (lf 1957999)) (node (lf 3309867) (lf 1062942977795899412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3293533) (lf 8707691955289546227748) (lf 7305658333200028598407)) (node (lf 1466419) (lf 95667980976168) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 1080981565829988428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 7231862342004387381256) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 864780748316999696) (lf 945847187119161382) (lf 9731940489)) (node (lf 101717107859607) (lf 119857237147720) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 105012756414476) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 8707854069482969071624) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120956816408716) (lf 878304193998700596) (lf 9002920932959310135346) (lf 120956816408716)) (node (lf 1564847) (lf 119852807815208) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 945860936248999974) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 882782498684698636) (lf 3260675) (lf 3260675))) (node (node (lf 56628540137479) (lf 119857706909772) (lf 1062970465587003452) (lf 56628540137479)) (node (lf 129207314800843) (lf 8265105214304626065460) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 127556637155398) (lf 16040714415) (lf 16040714415)) (node (lf 3522871) (lf 945857082320945172) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1098986069003108372) (lf 1335429)) (node (lf 58827831894059) (lf 1135030262339436640) (lf 1044956072983101508) (lf 58827831894059)) (node (lf 13893198023) (lf 864793387868880954) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 120959097602136) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624254603) (lf 3285391) (lf 8117477209723059650596) (lf 13624254603)) (node (lf 33538930286643) (lf 963865988238589998) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626206978123) (lf 74771018711048) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621122649) (lf 7453286321284087955464) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1243022085866012676) (lf 13087506508) (lf 8707746001783609655338) (lf 1243022085866012676)) (node (lf 11511308765289750364200) (lf 1008926173768187994) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942187) (lf 108858027065364) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 7231862344203410636812) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 1008906383028650038) (lf 1098979471933276216) (lf 1564823)) (node (lf 1663171) (lf 1117024657037197352) (lf 1663171) (lf 1663171)) (node (lf 8255266859) (lf 1004418177570586674) (lf 8255266859) (lf 8255266859)) (node (lf 3375377) (lf 1098955282677694476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 1062970465587003412) (lf 4630585349)) (node (lf 15906201765) (lf 1134992877669023760) (lf 1044950575827533898) (lf 15906201765)) (node (lf 131956429406352) (lf 8265105220901695832128) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662515) (lf 630578715964833800) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940485) (lf 3424633) (lf 7231889380094826070054) (lf 9731940485)) (node (lf 33538661720085) (lf 1135006072613863476) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 945860934235734024) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 990866690986704904) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429905047) (lf 100066497314856) (lf 7231952437086679138354) (lf 14429905047)) (node (lf 32439015923739) (lf 98960878764072) (lf 32439015923739) (lf 32439015923739)) (node (lf 1597603) (lf 105014366797860) (lf 1597603) (lf 1597603)) (node (lf 9445859000902036996286) (lf 8707628891700623392780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 1080966176089964602) (lf 1044956072177795128) (lf 303139)) (node (lf 56630687883271) (lf 1135002771931070510) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429734148749317144652) (lf 111057050353724) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3227941) (lf 828753594659684372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 7305712384087305895972) (lf 4764803079)) (node (lf 11745419407) (lf 8265006115321614434320) (lf 1062970465587003480) (lf 11745419407)) (node (lf 16443400389) (lf 1080981565829988424) (lf 16443400389) (lf 16443400389)) (node (lf 16980549875) (lf 891787497707831304) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 3441023) (lf 945847186716327974) (lf 13892706439)) (node (lf 31339772796951) (lf 1135009371148746810) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709890977949) (lf 765688908842614796) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 909801897425715208) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 837765199141748782) (lf 8707746006181656166450) (lf 12550627475)) (node (lf 68723839311925) (lf 1080966172666970152) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 1062954526426628132) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 9002839847275296391180) (lf 17249018097) (lf 17249018097))) (node (node (lf 12148056197) (lf 1080971125838446656) (lf 127556636950588) (lf 12148056197)) (node (lf 1477229061188665352) (lf 9150449850652492824628) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7584210991) (lf 127556503724100) (lf 7584210991) (lf 7584210991)) (node (lf 3457327) (lf 882803388063301652) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 909817289648865316) (lf 40134926016521)) (node (lf 32439284424723) (lf 105563585773608) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 1080983764853276748) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 8707601867903835865096) (lf 7986896951) (lf 7986896951))) (node (node (lf 1319057) (lf 1008895936393117712) (lf 1044956070969835558) (lf 1319057)) (node (lf 9076653869361651925158) (lf 138548935098440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 127556167761932) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 9003074032256896827400) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 107214463926324) (lf 8707809056576439468082) (lf 270351)) (node (lf 70922862567457) (lf 138546787188776) (lf 70922862567457) (lf 70922862567457)) (node (lf 16577781927) (lf 1062954526560845862) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 9002893890470824935436) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427527) (lf 136352529055820) (lf 1099008059235991612) (lf 127005338427527)) (node (lf 1053962173196812426) (lf 9150666023434607001652) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723052) (lf 111063492919370) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391803) (lf 1062950674377408532) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 115454224334868) (lf 90117)) (node (lf 1035927981061849222) (lf 981902379597906006) (lf 909834882774548548) (lf 1035927981061849222)) (node (lf 51132458688525) (lf 864791189114060854) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192107241) (lf 1062960575552520266) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731907719) (lf 3539297) (lf 1098968476816998436) (lf 9731907719)) (node (lf 102816619602099) (lf 119857237147688) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 8855401038958056620110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 9002758780282980319240) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422773267) (lf 98966516031540) (lf 7453286339975785627690) (lf 3422773267)) (node (lf 35737953558581) (lf 131951865233484) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695200) (lf 1098955282677751820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653533) (lf 828739301008375820) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778255) (lf 1080962877555081268) (lf 1098976173398622258) (lf 778255)) (node (lf 11806492703664705568800) (lf 138546787221544) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621465828) (lf 882810541734133802) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178761) (lf 7748542315054057996300) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3227975) (lf 990902974870536212) (lf 1597575)) (node (lf 12550791339) (lf 810733704497758224) (lf 1044946177512521798) (lf 12550791339)) (node (lf 131405532717255) (lf 1135009369000869946) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255348851) (lf 134153237332056) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624500363) (lf 3482023) (lf 127554355396644) (lf 13624500363)) (node (lf 33538661834773) (lf 819754098697355316) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 738665112055087112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466033208) (lf 8707664918298619166728) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3691175943) (lf 123156242333792) (lf 1044950573680050218) (lf 3691175943)) (node (lf 136902151184567) (lf 1117015863360159840) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876163) (lf 120952655151124) (lf 1876163) (lf 1876163)) (node (lf 2105595) (lf 8707601870102859120652) (lf 2105595) (lf 2105595))) (node (node (lf 6510092321) (lf 864793393975787578) (lf 1044943977549709368) (lf 6510092321)) (node (lf 11953940561512800755778) (lf 9297969756748374245422) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906726059) (lf 882806688410271800) (lf 15906726059) (lf 15906726059)) (node (lf 3178773) (lf 9003074034455920082956) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 6567788577942053109796) (lf 4630683653)) (node (lf 129753781928076) (lf 9150368766067990708240) (lf 8707854105766852788298) (lf 129753781928076)) (node (lf 12470512453668972421186) (lf 9298167925027583557696) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 7453115184498247565320) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 3219847) (lf 7231925408891845099558) (lf 1140973579)) (node (lf 134702591025331) (lf 963870386285101110) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 127552476405768) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 7748515291257270468616) (lf 2056315) (lf 2056315))) (node (node (lf 12349341846) (lf 10939367464) (lf 97862440943666) (lf 12349341846)) (node (lf 138001260109995) (lf 1080962874132037672) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 891802892548751396) (lf 7315693605) (lf 7315693605)) (node (lf 8658067521) (lf 7453286323483111211020) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368227) (lf 105564055633984) (lf 9003074058645175894072) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 7084369478396991160372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 15569772604) (lf 16175177963) (lf 16175177963)) (node (lf 3375401) (lf 1062940778772611092) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 1044932981091090468) (lf 11208302727)) (node (lf 1433745) (lf 1134986279256653840) (lf 1099005867192123484) (lf 1433745)) (node (lf 16376283332) (lf 1117015860944044104) (lf 16376283332) (lf 16376283332)) (node (lf 16712114405) (lf 1062924286098046984) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035172900632860393480) (lf 10939367491) (lf 882796792335859750) (lf 10035172900632860393480)) (node (lf 93694038668630720082395158) (lf 1008911880117026880) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101304989) (lf 882810539720867852) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558125) (lf 945830694444744712) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 981880387217866798) (lf 1044943977147056178) (lf 8043618171440365453450)) (node (lf 532543) (lf 1008911876090232872) (lf 532543) (lf 532543)) (node (lf 7449927719) (lf 860285396503117862) (lf 7449927719) (lf 7449927719)) (node (lf 17248821441) (lf 990868890009960460) (lf 17248821441) (lf 17248821441))) (node (node (lf 25841275035655) (lf 10939367496) (lf 1062960569982206012) (lf 25841275035655)) (node (lf 50032947060747) (lf 1008905279020531764) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194347) (lf 1098986069003329604) (lf 16175194347) (lf 16175194347)) (node (lf 3277107) (lf 127555294609428) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 90119) (lf 3473729) (lf 129749620326420) (lf 90119)) (node (lf 31338833174537) (lf 1008926169741606947) (lf 9002920942854914785348) (lf 31338833174537)) (node (lf 59928551661581) (lf 981884780365283382) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 115455096979538) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812045835) (lf 3309923) (lf 8117450188125295378468) (lf 1812045835)) (node (lf 133603213615283) (lf 138548935098408) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526963769417) (lf 9150566962934502342742) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880247) (lf 7305676339897124077576) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 105564056289344) (lf 1044936280028676138) (lf 14161207443)) (node (lf 66524816023607) (lf 1080977170736480334) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564941984) (lf 105015306240020) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609606975708) (lf 76971719688204) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319055) (lf 864791194952532022) (lf 1062977067354521650) (lf 1319055)) (node (lf 1597507) (lf 1008926169741606952) (lf 1597507) (lf 1597507)) (node (lf 136355549880550) (lf 127556168007722) (lf 136355549880550) (lf 136355549880550)) (node (lf 3293449) (lf 8707773006888699510796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3457353) (lf 127557442355220) (lf 1335443)) (node (lf 15772115115) (lf 85771571232784) (lf 1062958370959065158) (lf 15772115115)) (node (lf 15101190289) (lf 963875879145504832) (lf 15101190289) (lf 15101190289)) (node (lf 7986896947) (lf 1062970465587028060) (lf 7986896947) (lf 7986896947))) (node (node (lf 1206973497100812292) (lf 3228021) (lf 8707854084876131860516) (lf 1206973497100812292)) (node (lf 64324987412501) (lf 98966516105268) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 828737104602660872) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554745) (lf 1044936277746974728) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237127) (lf 136352529350776) (lf 1044956071238271018) (lf 1237127)) (node (lf 16711622837) (lf 1135043456009207928) (lf 16711622837) (lf 16711622837)) (node (lf 1892547) (lf 129749620613140) (lf 1892547) (lf 1892547)) (node (lf 2056439) (lf 7453232280287582666764) (lf 2056439) (lf 2056439))) (node (node (lf 15100813469) (lf 102265520750650) (lf 945857082723811384) (lf 15100813469)) (node (lf 11953940561512599404548) (lf 864786790799114286) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 122607895248952) (lf 16846250155) (lf 16846250155)) (node (lf 3293461) (lf 882795691481792532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 1044926384021225508) (lf 13221568645)) (node (lf 61026049810447) (lf 8264952072126085890064) (lf 990907372917162066) (lf 61026049810447)) (node (lf 14698602707) (lf 123151745384520) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867061) (lf 9002641686692668473352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 3441021) (lf 8707664934791293583398) (lf 5301985295)) (node (lf 1098979476296319140) (lf 1135007172125491254) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057741) (lf 1098953083654496264) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599027) (lf 8707745983091911983112) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 119857706909736) (lf 1098976173398392882) (lf 1269787)) (node (lf 1126004372998078634) (lf 864791188308672552) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906709733) (lf 945846088077295652) (lf 15906709733) (lf 15906709733)) (node (lf 8657969249) (lf 9002812825677532119052) (lf 8657969249) (lf 8657969249))) (node (node (lf 29139809902597) (lf 963875884313002048) (lf 107758045659196) (lf 29139809902597)) (node (lf 1035941177349128326) (lf 7896044232040197341236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980517101) (lf 891820484734795844) (lf 16980517101) (lf 16980517101)) (node (lf 3162411) (lf 882798990016725012) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3178845) (lf 828752497295687716) (lf 11208417415)) (node (lf 1974465) (lf 8855401004873196158992) (lf 1974465) (lf 1974465)) (node (lf 48934106587207) (lf 981897974504865868) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549813) (lf 6567779555349635563528) (lf 16980549813) (lf 16980549813))) (node (node (lf 1224996691971768328) (lf 810737552788455440) (lf 1044943976341749798) (lf 1224996691971768328)) (node (lf 101717107957927) (lf 10469605448) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 909804096918732812) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 1062924286098604040) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990879889489084556) (lf 1135002774548742190) (lf 8117477217419641045042) (lf 990879889489084556)) (node (lf 1581247) (lf 5100863528) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 882810541465698342) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 7305793435686459179020) (lf 3195139) (lf 3195139))) (node (node (lf 30239724199943) (lf 123158389325896) (lf 129749620555836) (lf 30239724199943)) (node (lf 99740291179273090748661770) (lf 1008905279020564532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 108858027212870) (lf 16040943791) (lf 16040943791)) (node (lf 3424567) (lf 882806686598234132) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 990899676335603732) (lf 1106053)) (node (lf 1333096278779002888) (lf 1135026963804553306) (lf 127556502880324) (lf 1333096278779002888)) (node (lf 1695823) (lf 1116992771199696950) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 1062964968028889170) (lf 17248952557) (lf 17248952557))) (node (node (lf 9597722763) (lf 3244397) (lf 891802892078989348) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 95667981189166) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248956297288) (lf 9298167939321234718810) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9150697582724241866934) (lf 801715504489578504) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243022085866012676) (lf 10469605411) (lf 1098971775351881770) (lf 1243022085866012676)) (node (lf 66524279119913) (lf 1080981568782991446) (lf 66524279119913) (lf 66524279119913)) (node (lf 827459) (lf 107764957872148) (lf 827459) (lf 827459)) (node (lf 1056887) (lf 6125057699778824273932) (lf 1056887) (lf 1056887))) (node (node (lf 1564827) (lf 107214598144054) (lf 990893079265771576) (lf 1564827)) (node (lf 680003) (lf 1080987063388209192) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 882803389875388466) (lf 7315742795) (lf 7315742795)) (node (lf 3260685) (lf 990868890010189836) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3260747) (lf 129749620555796) (lf 872488965)) (node (lf 1400973) (lf 981870490338148368) (lf 1062977068696698950) (lf 1400973)) (node (lf 15034073232) (lf 1135012667535720512) (lf 15034073232) (lf 15034073232)) (node (lf 16577896691) (lf 134155989409908) (lf 16577896691) (lf 16577896691))) (node (node (lf 1207006482650996740) (lf 3252619) (lf 9003074047650059616292) (lf 1207006482650996740)) (node (lf 31339638464533) (lf 1008905283047260212) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 891817738707189768) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 909801896486076424) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 98959536488483) (lf 1099005863836680234) (lf 14429642899)) (node (lf 33539064487979) (lf 819754091852234792) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 765702102982148132) (lf 1925283) (lf 1925283)) (node (lf 2023615) (lf 7231889365801174908940) (lf 2023615) (lf 2023615))) (node (node (lf 15100813457) (lf 981886984287633466) (lf 127555697573944) (lf 15100813457)) (node (lf 47834058006599) (lf 927837185985019950) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930637) (lf 107764957872188) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522847) (lf 1062939679260966932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 882795696314450053) (lf 3408215) (lf 6789203550022498926628) (lf 882795696314450053)) (node (lf 11745452199) (lf 864770298124697616) (lf 1062977069502005330) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 963883575726948424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250566708) (lf 828737101985120264) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745222795) (lf 3359103) (lf 9002839861568947552294) (lf 11745222795)) (node (lf 134152768102564) (lf 1008908581582143546) (lf 134152768102564) (lf 134152768102564)) (node (lf 12839492374438441861196) (lf 738667311078342668) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846315739) (lf 8707754990291166740488) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 138549404860456) (lf 882803389405626418) (lf 10537361547)) (node (lf 35738222026805) (lf 1116992771199516712) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443613413) (lf 990882084351082532) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 828739303156154380) (lf 17249050865) (lf 17249050865))) (node (node (lf 10773348921001831055364) (lf 1008911880586788928) (lf 1098986069003108412) (lf 10773348921001831055364)) (node (lf 48933166964745) (lf 864790089602433076) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211051) (lf 945863680263340100) (lf 7584211051) (lf 7584211051)) (node (lf 3326251) (lf 1098971775351734292) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3342685) (lf 9002839860469435924516) (lf 1122313)) (node (lf 32439284441139) (lf 98966515908648) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 1117010363385823308) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 7305649318299359805448) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 878307490117713936) (lf 127554489614374) (lf 9731940489)) (node (lf 135802102669479) (lf 123155772080200) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 76972190007308) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419772) (lf 9003001974662858768392) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120957017759884) (lf 864790095440904244) (lf 945853784188928050) (lf 120957017759884)) (node (lf 1581121) (lf 123151745351720) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 91265841168422) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 8117450174931155845132) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 119859854393420) (lf 1098999263142838332) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 9150548929844295155764) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 1062958370959122502) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211577) (lf 101160975794196) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 108857557303316) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1135030264486920288) (lf 8707854102468317904964) (lf 10994520702000933650442)) (node (lf 16040714443) (lf 8265006138411358617658) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 120952655151192) (lf 1974505) (lf 1974505))) (node (node (lf 11476787339) (lf 3375473) (lf 1044946175230820388) (lf 11476787339)) (node (lf 31339638579237) (lf 1008901984512376878) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398212635) (lf 105012487421960) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528305946681) (lf 7748434226463977652232) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243022085866012676) (lf 113260637683790) (lf 9002893906963499352106) (lf 1243022085866012676)) (node (lf 106115288719541) (lf 1080983767806247002) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 111057050353684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007711) (lf 7453223273088327909388) (lf 1007711) (lf 1007711))) (node (node (lf 1564815) (lf 1008913531129298998) (lf 7453367412465659838520) (lf 1564815)) (node (lf 1728707) (lf 1135039055815114792) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 105015306551346) (lf 7181262891) (lf 7181262891)) (node (lf 3440913) (lf 1044956069225005068) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 129757942218772) (lf 1409392645)) (node (lf 1351821) (lf 810727101253877776) (lf 8707809069770579001418) (lf 1351821)) (node (lf 16107962512) (lf 9298122889031309770816) (lf 16107962512) (lf 16107962512)) (node (lf 16577880275) (lf 6051162634893771505672) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 3449251) (lf 7453250308979743342630) (lf 10537279629)) (node (lf 64325524299813) (lf 837769596718497846) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 945830694914506760) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284664) (lf 127552476119048) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416376969) (lf 102265520603176) (lf 7748461271151486107698) (lf 12416376969)) (node (lf 67623924949035) (lf 98961147199528) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 90166329311268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 9002776796880513089548) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 1116994973108994106) (lf 8707854095871248138296) (lf 319523)) (node (lf 98531217821735768226848834) (lf 9150593962542034059310) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314408012) (lf 115455096930364) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260709) (lf 91263491948564) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 7453286336677250744356) (lf 4765048839)) (node (lf 16040452263) (lf 9150449830861283524624) (lf 129757942218840) (lf 16040452263)) (node (lf 16443482309) (lf 1135024762163740744) (lf 16443482309) (lf 16443482309)) (node (lf 139104664576181) (lf 909801896485748744) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892968591) (lf 3473791) (lf 91265371176998) (lf 13892968591)) (node (lf 31339772698647) (lf 105563585839168) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 860285394758287372) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 8117477194329896861704) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 864786796906020910) (lf 9002893911361545863218) (lf 14698111123)) (node (lf 1423172670715281460) (lf 1116994970222805032) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 16443547813) (lf 1062939679261450276) (lf 16443547813) (lf 16443547813)) (node (lf 17249018081) (lf 882782497342455820) (lf 17249018081) (lf 17249018081))) (node (node (lf 15369412773) (lf 1116998271643877440) (lf 1062958370958917692) (lf 15369412773)) (node (lf 1477229061188648968) (lf 9298023803242437673012) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7449960495) (lf 127556502937668) (lf 7449960495) (lf 7449960495)) (node (lf 3506479) (lf 891810587452260372) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 90165859549220) (lf 9740061023700435124228)) (node (lf 92484965266054652776169490) (lf 10469572648) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108007568553951430) (lf 1135026961187029068) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798679) (lf 9002749773083725561864) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 1134996725959720976) (lf 1062977066549215270) (lf 1204243)) (node (lf 9076653869361651925142) (lf 113260167282764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 127552744841228) (lf 1843297) (lf 1843297)) (node (lf 139105067245789) (lf 738667307118788620) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 963877534721294388) (lf 9002956961756329164850) (lf 778273)) (node (lf 11806208975238779568160) (lf 117653516156968) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 1062940778773078054) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 7453376395475658784780) (lf 3482023) (lf 3482023))) (node (node (lf 127005875298439) (lf 138549404860492) (lf 7453376426261984362564) (lf 127005875298439)) (node (lf 51132458688581) (lf 9298276004821570879540) (lf 51132458688581) (lf 51132458688581)) (node (lf 202317723713644) (lf 111057050468426) (lf 202317723713644) (lf 202317723713644)) (node (lf 3473723) (lf 1098979471933243412) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 5906071572) (lf 155653)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8117477227315245695044) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 8265006136212335362102) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 1062960569982378058) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731907717) (lf 3162467) (lf 7305793448880598712356) (lf 9731907717)) (node (lf 100617462112403) (lf 123155772080168) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348809) (lf 9298122896727891165262) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 6567806576947399835656) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 107214464581684) (lf 8707664936990316838954) (lf 5570256915)) (node (lf 31339772813353) (lf 136349911810124) (lf 31339772813353) (lf 31339772813353)) (node (lf 12987084341976450662432) (lf 105014366601236) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139104664527069) (lf 76969840640012) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614215221262) (lf 1135006070465912884) (lf 1044956071775141938) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 1117005965339246632) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621465828) (lf 882798991828877354) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211529) (lf 909804096448970764) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3260743) (lf 127556905418772) (lf 1204363)) (node (lf 11745452171) (lf 819740903752515600) (lf 8707773038774536716358) (lf 11745452171)) (node (lf 113813078204559) (lf 9298167921729048674362) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 134148203995224) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 1062939679261392932) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 837768497206870068) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825607806998102042) (lf 747672311309844488) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872528070710259286072) (lf 9002812823478508863496) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5838659591) (lf 123158389817440) (lf 8707809052178392956970) (lf 5838659591)) (node (lf 16711622839) (lf 1135030261869674592) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 15570821140) (lf 1876131) (lf 1876131)) (node (lf 2105591) (lf 6272640659568023879692) (lf 2105591) (lf 2105591))) (node (node (lf 1319069) (lf 878307492936286266) (lf 909828285704781880) (lf 1319069)) (node (lf 11953832472922519257092) (lf 6863008546213539004462) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943819) (lf 891813887665029176) (lf 16040943819) (lf 16040943819)) (node (lf 3195157) (lf 801730896981164052) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 747687702123823140) (lf 4630814725)) (node (lf 1433647) (lf 7084360451406527102992) (lf 1062977068965134410) (lf 1433647)) (node (lf 12470404365078690807826) (lf 113254932774984) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007157) (lf 7748263089678137262088) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 3375485) (lf 7453286337776762372134) (lf 3154255887)) (node (lf 134702322573477) (lf 1008906382558887990) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332555817037) (lf 1062954524547579912) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615707) (lf 882780299661443080) (lf 8389615707) (lf 8389615707))) (node (node (lf 12349259912) (lf 113260637044776) (lf 990889780730888242) (lf 12349259912)) (node (lf 138001260109979) (lf 1116991671687872552) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564549) (lf 909832139095752740) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 801717705391882252) (lf 8658034801) (lf 8658034801))) (node (node (lf 1400995) (lf 107215269232704) (lf 891820483057057852) (lf 1400995)) (node (lf 127008023109831) (lf 9150404814656219037748) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 15570821180) (lf 16980484331) (lf 16980484331)) (node (lf 3424553) (lf 1098969576328445972) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 8707664933691781955620) (lf 13355786375)) (node (lf 1974447) (lf 963849490866470928) (lf 1099008067020685420) (lf 1974447)) (node (lf 134155184259268) (lf 1135030259721961544) (lf 134155184259268) (lf 134155184259268)) (node (lf 136905641205941) (lf 1098953083653881864) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 89620667826192) (lf 1044942876830105638) (lf 1224988445433233416)) (node (lf 93696104730989123407855654) (lf 1080969474155085888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218653) (lf 882782499154460684) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558077) (lf 1044950571398348808) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 121506572230797) (lf 1008901984982138926) (lf 8707755013380910923826) (lf 121506572230797)) (node (lf 516155) (lf 1080969471201902632) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 801731999512805414) (lf 7986798631) (lf 7986798631)) (node (lf 9482761497348356702400) (lf 127552744554508) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 56628003282983) (lf 13086851144) (lf 127557442355260) (lf 56628003282983)) (node (lf 50033081278475) (lf 1080962874132201524) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 909835982755938374) (lf 16175194343) (lf 16175194343)) (node (lf 3309875) (lf 1062947375842476052) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 134148203708436) (lf 155655)) (node (lf 31338833158153) (lf 1008926174237950042) (lf 1044950575424880708) (lf 31338833158153)) (node (lf 59929625468941) (lf 1008906378532159542) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974511) (lf 990907373118521426) (lf 1974511) (lf 1974511))) (node (node (lf 2885787659) (lf 3342691) (lf 1044942876695887908) (lf 2885787659)) (node (lf 6863008549520194945170) (lf 810743600907714606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691900407449987498056) (lf 9298140915524447191126) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 765686709349597192) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 107215269888064) (lf 882798990016872490) (lf 12013756563)) (node (lf 66524279136297) (lf 1135020366265024590) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 4228349972) (lf 843877) (lf 843877)) (node (lf 1153060609606910172) (lf 127552744226828) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1564833) (lf 100066497462326) (lf 1099005864373551154) (lf 1564833)) (node (lf 565315) (lf 1080983764853276712) (lf 565315) (lf 565315)) (node (lf 136355549880548) (lf 1098971775352168490) (lf 136355549880548) (lf 136355549880548)) (node (lf 3326217) (lf 9002920912068589207564) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3162443) (lf 1062964968028782612) (lf 1597587)) (node (lf 102816082649227) (lf 85771571265552) (lf 1098987168514900038) (lf 102816082649227)) (node (lf 16174932113) (lf 981890277923422272) (lf 16174932113) (lf 16174932113)) (node (lf 8255332435) (lf 1098999263142862940) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887797105876965343236) (lf 3277173) (lf 9003001990056021557284) (lf 9887797105876965343236)) (node (lf 33538930286629) (lf 927840489754443828) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139083) (lf 105012487749640) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 9002839845076273135624) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1499287) (lf 138549405122684) (lf 8707854088174666743850) (lf 1499287)) (node (lf 16711688377) (lf 810743593928343592) (lf 16711688377) (lf 16711688377)) (node (lf 1892515) (lf 134153237331988) (lf 1892515) (lf 1892515)) (node (lf 2056431) (lf 1044926382410612748) (lf 2056431) (lf 2056431))) (node (node (lf 1319057) (lf 107214866579514) (lf 1044950574619574328) (lf 1319057)) (node (lf 15369543813) (lf 864786791067549742) (lf 15369543813) (lf 15369543813)) (node (lf 15772246187) (lf 127556168122424) (lf 15772246187) (lf 15772246187)) (node (lf 3326229) (lf 909817289648668692) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074117765) (lf 3277139) (lf 6567806592340562624548) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 9150395787665754980368) (lf 127557442404434) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 131948912148552) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681396) (lf 738665108095533064) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731956875) (lf 3473789) (lf 9002812839971183280166) (lf 9731956875)) (node (lf 134152768102578) (lf 864793393506025530) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839492374438441861196) (lf 105012755857420) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980599019) (lf 9002893888271801679880) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127819) (lf 123156241842216) (lf 7305793456577180106802) (lf 6107127819)) (node (lf 1126004372998078618) (lf 100060390408232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443580645) (lf 105014367027236) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 7231952416195958210572) (lf 8657969217) (lf 8657969217))) (node (node (lf 55528894308389) (lf 963877535526600768) (lf 990899676335603772) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 9150422829054728552500) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 909834889686761540) (lf 16980484325) (lf 16980484325)) (node (lf 3244331) (lf 945849385739436052) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 8117396144929766834212) (lf 13355901063)) (node (lf 1974417) (lf 9298122862643030704144) (lf 1974417) (lf 1974417)) (node (lf 47834326425623) (lf 981902372551442508) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513076) (lf 6789140484234552836104) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731956873) (lf 819744752043212816) (lf 7748542329347709157414) (lf 9731956873)) (node (lf 101717107957911) (lf 113260167282760) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 945860934504169484) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 1098953083654438920) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 120957017759898) (lf 819754099167117364) (lf 1044946176170344498) (lf 120957017759898)) (node (lf 1564859) (lf 113254932742184) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 882796792805621798) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847))) (node (node (lf 56628540203047) (lf 136352529055816) (lf 134148203937852) (lf 56628540203047)) (node (lf 99740291233316286277107722) (lf 1116991671688069172) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 990900776048754758) (lf 16040911055) (lf 16040911055)) (node (lf 3473719) (lf 891813885987192852) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 127556502716436) (lf 1138821)) (node (lf 1400875) (lf 1080987066810892384) (lf 1062957271447437380) (lf 1400875)) (node (lf 12322920488879339945998) (lf 8265123229802647207990) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 1098993770618060882) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403029131) (lf 3260781) (lf 1044943976207532068) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 95667981221934) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 107764958093380) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 7231925392399170682888) (lf 2039929) (lf 2039929))) (node (node (lf 151734014066692) (lf 10940022860) (lf 7453367404769078444074) (lf 151734014066692)) (node (lf 66524816023593) (lf 1117010365802020950) (lf 66524816023593) (lf 66524816023593)) (node (lf 827427) (lf 107758515421204) (lf 827427) (lf 827427)) (node (lf 1056879) (lf 6789140486433576091660) (lf 1056879) (lf 1056879))) (node (node (lf 1826971) (lf 963877534855512118) (lf 127555697344568) (lf 1826971)) (node (lf 1614019) (lf 1117015860944044072) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 1004410480989077554) (lf 7315742763) (lf 7315742763)) (node (lf 3293453) (lf 127552744783884) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 134148203937812) (lf 1409359877)) (node (lf 1941675) (lf 1008892088102420496) (lf 1099005865715728454) (lf 1941675)) (node (lf 16107815056) (lf 1008911876090331200) (lf 16107815056) (lf 16107815056)) (node (lf 16846332147) (lf 134155988795487) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940491) (lf 3375481) (lf 6567806593440074252326) (lf 9731940491)) (node (lf 64325255864357) (lf 1080962877085319220) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 891787499385962504) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 945830694041911304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 98966985670696) (lf 9003074050948594499626) (lf 12282159239)) (node (lf 33539064422427) (lf 837768490630152232) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990851) (lf 860285396368900132) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 7453250294686092181516) (lf 1958111) (lf 1958111))) (node (node (lf 15101075617) (lf 1008908582051905594) (lf 1062950674377670712) (lf 15101075617)) (node (lf 56630687899719) (lf 981880382318772270) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792429645) (lf 107758515421244) (lf 68726792429645) (lf 68726792429645)) (node (lf 3178789) (lf 1098968476816801812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3424599) (lf 801730897652367396) (lf 1105927)) (node (lf 11745452175) (lf 7896071233846752313360) (lf 1099005866521034834) (lf 11745452175)) (node (lf 14832787653) (lf 981897974504865864) (lf 14832787653) (lf 14832787653)) (node (lf 139104933028083) (lf 74770817384456) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 3383707) (lf 882796790993616934) (lf 13892706443)) (node (lf 1499191) (lf 1080966175620202554) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 747674510333100044) (lf 15101305051) (lf 15101305051)) (node (lf 16846315707) (lf 9002902895471056437256) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 810743601377476654) (lf 8117450195821876772914) (lf 12550643867)) (node (lf 68723839311931) (lf 864793387331960872) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 127556167958564) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 1044936278015410188) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274414891845003001860) (lf 1008913531800387648) (lf 909835981346619452) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 7896071253637961613364) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211047) (lf 107758515585092) (lf 7584211047) (lf 7584211047)) (node (lf 3359023) (lf 828760191729549332) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 882795691481989156) (lf 22541129293831)) (node (lf 30240126951443) (lf 100066027552808) (lf 30240126951443) (lf 30240126951443)) (node (lf 118211661586583) (lf 1135024762163740748) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 738665111585325064) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 89619861962768) (lf 1062940778773020710) (lf 1187981)) (node (lf 100617327796375) (lf 131951865233480) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 990868890211549196) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658288700) (lf 1062977064535949320) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 107214463893556) (lf 8117513246216660074546) (lf 270363)) (node (lf 35738222010401) (lf 131948912115752) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040911015) (lf 990883183862710310) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 1044942875085275148) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 123158389325900) (lf 129757942218812) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 9150566944242804670516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 1098987168514957382) (lf 1974385) (lf 1974385)) (node (lf 3277113) (lf 990893079265738772) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 127556636950548) (lf 1138823)) (node (lf 10994736881380318601250) (lf 1117024659922944112) (lf 1062977068562481220) (lf 10994736881380318601250)) (node (lf 13893197967) (lf 102259682246714) (lf 13893197967) (lf 13893197967)) (node (lf 2105585) (lf 15570034776) (lf 2105585) (lf 2105585))) (node (node (lf 13624270987) (lf 3408241) (lf 8707773020082839044132) (lf 13624270987)) (node (lf 31339638579221) (lf 1080959578550435886) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072694859) (lf 74773166194696) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515480) (lf 801715506368626696) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 151736094466052) (lf 117658684194902) (lf 8707755008982864412714) (lf 151736094466052)) (node (lf 12416639157) (lf 1117012564825276506) (lf 12416639157) (lf 12416639157)) (node (lf 1892581) (lf 115455096930324) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 738667310608580620) (lf 974959) (lf 974959))) (node (node (lf 8191210140627507527822) (lf 1080963977066709046) (lf 882806687940509752) (lf 8191210140627507527822)) (node (lf 1613893) (lf 1135043453861691432) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 127556168073266) (lf 16040960235) (lf 16040960235)) (node (lf 3457297) (lf 8707854071681992327180) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 134155988795412) (lf 2483134469)) (node (lf 1941669) (lf 79169669365776) (lf 127556905533514) (lf 1941669)) (node (lf 1728595) (lf 8265123235300205346880) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 6567671468958578475016) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 3473785) (lf 1044928583178731558) (lf 10537246853)) (node (lf 64325524299797) (lf 864791194482769974) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 74773166751752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 1062924286098374664) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416458889) (lf 105564055535656) (lf 8707691962986127622194) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 963869282075574312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 882810541331480612) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 801717703512834060) (lf 8658067577) (lf 8658067577))) (node (node (lf 352291) (lf 1116999922454822970) (lf 9003002001051137835064) (lf 352291)) (node (lf 98530627489893313900199942) (lf 9150666020136072118318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788191944845590604) (lf 12818513980) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3309861) (lf 882796790993436692) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79187223900077411688054791) (lf 3293529) (lf 7748434241857140441124) (lf 79187223900077411688054791)) (node (lf 96218744414351) (lf 9298023783451228373008) (lf 134155988795480) (lf 96218744414351)) (node (lf 134155184259268) (lf 1008926169741606984) (lf 134155184259268) (lf 134155184259268)) (node (lf 139104933028069) (lf 945830694041583624) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 127554489384998) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 105563585871936) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832853149) (lf 860288693293219852) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 1044946173351772168) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 878307492130979886) (lf 7748524321546269409330) (lf 12550627467)) (node (lf 11658900736126696767540) (lf 1135009369000722472) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15369543845) (lf 1098983323445657636) (lf 15369543845) (lf 15369543845)) (node (lf 17249018049) (lf 891789696731414540) (lf 17249018049) (lf 17249018049))) (node (node (lf 1026919682161262724) (lf 1116999922857476160) (lf 945866977925742652) (lf 1026919682161262724)) (node (lf 1663051) (lf 98961147363380) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 1062957277017636932) (lf 7449927759) (lf 7449927759)) (node (lf 3522863) (lf 909824986230177812) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205138888510980100) (lf 3473761) (lf 990882084149493796) (lf 9740205138888510980100)) (node (lf 92487031319406406334308386) (lf 10469605416) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 999917328870719638) (lf 1117015860944044108) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 747672308961034248) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 10940022824) (lf 1099005863568244774) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 117658213859404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695256) (lf 1062954524816015372) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105067180253) (lf 747674506507747340) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 981883685752750132) (lf 990889780731117618) (lf 221207)) (node (lf 11806492703664705601592) (lf 119852807847976) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 1098983323579875366) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3383707) (lf 1044943974596919308) (lf 3383707) (lf 3383707))) (node (node (lf 819750800901554310) (lf 138551552344140) (lf 1044943978355015748) (lf 819750800901554310)) (node (lf 59928551710789) (lf 7084387493895012302902) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723052) (lf 990902975072010314) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506491) (lf 107756703416340) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 120952453562388) (lf 286725)) (node (lf 31338833174565) (lf 1117010368419266646) (lf 1044946177378304068) (lf 31338833174565)) (node (lf 59929625468997) (lf 9150449851752004452406) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194349) (lf 1098989367538212938) (lf 16175194349) (lf 16175194349))) (node (node (lf 79174032212100) (lf 3228003) (lf 7453367401470543560740) (lf 79174032212100)) (node (lf 133602945179827) (lf 131951865233448) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769431) (lf 8265123247394833252438) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 765686707470549000) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 100066498150454) (lf 9002812842170206535722) (lf 5570453523)) (node (lf 66524279136309) (lf 138548935098444) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248821469) (lf 90166329114644) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131228) (lf 882782497342128140) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319067) (lf 1135014320561684532) (lf 8707854092572713254962) (lf 1319067)) (node (lf 17248559289) (lf 1008923970718318632) (lf 17248559289) (lf 17248559289)) (node (lf 131957033582820) (lf 105014769680426) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227913) (lf 8117477196528920117260) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1062960569982205972) (lf 1335435)) (node (lf 15772016811) (lf 837755302262030352) (lf 1044950575559098438) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 105558217130048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 127558114336860) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 3539313) (lf 1098968476817227812) (lf 1155085)) (node (lf 29140480991253) (lf 864790094971142196) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 860285394489851912) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710125068344) (lf 828737102253850632) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5838921751) (lf 131952335356016) (lf 127554758049834) (lf 5838921751)) (node (lf 12953526453) (lf 1117024659453182064) (lf 12953526453) (lf 12953526453)) (node (lf 1925351) (lf 15570034708) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 6567788564747913576460) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 102265520717882) (lf 8707773031077955321912) (lf 10805813393)) (node (lf 97926681079912863791333380) (lf 7084387489496965791790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 909828286174543928) (lf 16040943787) (lf 16040943787)) (node (lf 3227925) (lf 828752495148040212) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 7231871364596804927524) (lf 9463472261)) (node (lf 25841409253391) (lf 810727102596153360) (lf 1099005865984163914) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 117653516157000) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867123) (lf 1044912088490803208) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 3391869) (lf 801731999043043366) (lf 5301739535)) (node (lf 134702591025317) (lf 1080963976596946998) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057755) (lf 1062924286098661384) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 8117450172732132589576) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165808402568) (lf 117658683621416) (lf 127555294691378) (lf 101165808402568)) (node (lf 138001260044443) (lf 1135006070465789992) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564517) (lf 909817291058266148) (lf 7852564517) (lf 7852564517)) (node (lf 8658034785) (lf 1044932979480477708) (lf 8658034785) (lf 8658034785))) (node (node (lf 1466531) (lf 927847087293972544) (lf 909834881834975292) (lf 1466531)) (node (lf 1035945575865442498) (lf 9297978767246163886132) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091621) (lf 15570034748) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457321) (lf 828755793682972692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 9002812838871671652388) (lf 11208351879)) (node (lf 16174817455) (lf 981863889644388368) (lf 16174817455) (lf 16174817455)) (node (lf 16376365252) (lf 1135043453861691464) (lf 16376365252) (lf 16376365252)) (node (lf 16712114357) (lf 6125057697579801018376) (lf 16712114357) (lf 16712114357))) (node (node (lf 1224996691971784716) (lf 89619861667856) (lf 8707745999584586399782) (lf 1224996691971784716)) (node (lf 93696104730989123407855638) (lf 1116998271174115392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 891789698409218060) (lf 16980353181) (lf 16980353181)) (node (lf 70926889492573) (lf 8707809033486695284744) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 1080959579020197934) (lf 9002902918560800620594) (lf 121506840682637)) (node (lf 516151) (lf 1116998268757737512) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 860288695038050342) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 1062926485121630220) (lf 3162371) (lf 3162371))) (node (node (lf 30239321546759) (lf 117660831105096) (lf 1062964968028782652) (lf 30239321546759)) (node (lf 99740291233317385855918146) (lf 1116991671688036404) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 945864779774967878) (lf 16175194319) (lf 16175194319)) (node (lf 3326259) (lf 1098976173398310932) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 909834881834975252) (lf 155659)) (node (lf 1333088032240467976) (lf 1008926176385433690) (lf 8707809066472044118084) (lf 1333088032240467976)) (node (lf 12249124504285601153092) (lf 1116992771199664182) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177961) (lf 127557443248210) (lf 16175177961) (lf 16175177961))) (node (node (lf 5033271307) (lf 3457383) (lf 8707745998485074772004) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 837765198671986734) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549291054346977352) (lf 9298276023513268551766) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577781943) (lf 1044928581165465608) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 10940022856) (lf 909820588183748650) (lf 14161240211)) (node (lf 35737953542185) (lf 981902376980660310) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 12818284564) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 1062926485121302540) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269911) (lf 107214598111286) (lf 9003074055346641010738) (lf 1269911)) (node (lf 581699) (lf 1117012562409111592) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 105015306321970) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 1044950571666784268) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 120952453791764) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 927827294809604112) (lf 1044956073117319238) (lf 8633913991695749628042)) (node (lf 16175079569) (lf 1008911876090298432) (lf 16175079569) (lf 16175079569)) (node (lf 8255332403) (lf 129757942898796) (lf 8255332403) (lf 8255332403))) (node (node (lf 1207006482650996746) (lf 3309941) (lf 1062977066414997540) (lf 1207006482650996746)) (node (lf 33538930286613) (lf 963869286773473332) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 74773166522376) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283625) (lf 882780298319200264) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1761431) (lf 138551552606332) (lf 9003001993354556440618) (lf 1761431)) (node (lf 1116998273120780468) (lf 837765192095219752) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 860278799299035172) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 6567806579146423091212) (lf 2056383) (lf 2056383))) (node (node (lf 1581217) (lf 927843788759089210) (lf 9002956965054864048184) (lf 1581217)) (node (lf 125357547602052) (lf 8265006131814288850990) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941613) (lf 1098983324787834936) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 90165859352596) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 765702100633337892) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 7084369458605781860368) (lf 1062964968028831826) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 136347495530568) (lf 16309248211) (lf 16309248211)) (node (lf 13724918087124272316468) (lf 765686706262409224) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745239183) (lf 3506557) (lf 828753594928267302) (lf 11745239183)) (node (lf 1098979476296319140) (lf 102265050955834) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1567305453124927564) (lf 76972189450252) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 16980599003) (lf 891787498916200456) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 131952334995496) (lf 7453367409167124955186) (lf 6107389979)) (node (lf 1126004372998013082) (lf 100060658843688) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638241477) (lf 90166329540644) (lf 15638241477) (lf 15638241477)) (node (lf 8657838145) (lf 7453313345080875483148) (lf 8657838145) (lf 8657838145))) (node (node (lf 10773132748219717271556) (lf 981890282822516800) (lf 127556502716476) (lf 10773132748219717271556)) (node (lf 48933166964805) (lf 9297996781644673400884) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135039063399416036) (lf 909834883244310596) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260715) (lf 127554757672980) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 1044936279626022948) (lf 13356032135)) (node (lf 131954281660560) (lf 9298275985030361579536) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151126) (lf 1008923970718318668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 738665109706276872) (lf 2023543) (lf 2023543))) (node (node (lf 1187983) (lf 837759150552727568) (lf 1044946175365038118) (lf 1187983)) (node (lf 135802102669491) (lf 117658213859400) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 945832893937762316) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 1044956068956569608) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084556) (lf 837768497676632116) (lf 8707773027779420438578) (lf 990879889489084556)) (node (lf 1564855) (lf 117653516124200) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 891803992060379174) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 7748515293456293724172) (lf 3227907) (lf 3227907))) (node (node (lf 56628003266567) (lf 138549404860488) (lf 127558113525820) (lf 56628003266567)) (node (lf 99740291233317385788735498) (lf 9150512901047276126260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 127556637941830) (lf 16040911023) (lf 16040911023)) (node (lf 3506487) (lf 909828284765110292) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1062957271447273492) (lf 1204357)) (node (lf 32438747488267) (lf 1117015865977405536) (lf 1098986069003272260) (lf 32438747488267)) (node (lf 12322920488879339913230) (lf 9150593966940080570422) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974509) (lf 1098993765584724050) (lf 1974509) (lf 1974509))) (node (node (lf 11476770955) (lf 3342701) (lf 909817290588504100) (lf 11476770955)) (node (lf 1482805) (lf 927837191219560494) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 630578720997998600) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393817) (lf 7305712368694143107080) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 151736094466066) (lf 10469605443) (lf 1044942877098541098) (lf 151736094466066)) (node (lf 11511056563710617616424) (lf 1135024764311535702) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 942183) (lf 108864469516308) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 738667308729532428) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 981884785264377910) (lf 1062950674377441336) (lf 1237135)) (node (lf 1630403) (lf 1135030259721961512) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 945860937054306354) (lf 7449960491) (lf 7449960491)) (node (lf 3326221) (lf 1062926485121859596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 127558113525780) (lf 2483101701)) (node (lf 11476967565) (lf 1080949682140479504) (lf 9003074066341757288518) (lf 11476967565)) (node (lf 131956429406352) (lf 1116998268757835840) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662547) (lf 1099008059235991647) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246859) (lf 3408249) (lf 765703200144965670) (lf 10537246859)) (node (lf 64325255864341) (lf 1116991674104348724) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 909801897895477256) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058410315284712) (lf 74772696760328) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642887) (lf 98960543219752) (lf 828760191998033970) (lf 14429642887)) (node (lf 67624059232299) (lf 864790088797028392) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990819) (lf 828752497765449764) (lf 1990819) (lf 1990819)) (node (lf 1958079) (lf 1044928581433901068) (lf 1958079) (lf 1958079))) (node (node (lf 1335331) (lf 1008913531397734458) (lf 1098979471933505592) (lf 1335331)) (node (lf 47833655336967) (lf 1008901980485648430) (lf 47833655336967) (lf 47833655336967)) (node (lf 13429788193594314408036) (lf 108858027065404) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195173) (lf 801731996492808212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 7231925407792333471780) (lf 2617319431)) (node (lf 16040452267) (lf 8043645186436697161744) (lf 127558113525848) (lf 16040452267)) (node (lf 16443482323) (lf 1008919572671742024) (lf 16443482323) (lf 16443482323)) (node (lf 16712114419) (lf 882780298318872584) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222791) (lf 3408255) (lf 909818389160493094) (lf 11745222791)) (node (lf 31339772796967) (lf 1116994972639232058) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 860280996711710732) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250203) (lf 7748542312855034740744) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 819750800632234030) (lf 1044942877635412018) (lf 14698127515)) (node (lf 68723570860085) (lf 102259413696552) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676901) (lf 127554355453988) (lf 15906676901) (lf 15906676901)) (node (lf 17249050817) (lf 8707691942095406694412) (lf 17249050817) (lf 17249050817))) (node (node (lf 10773348927598900822020) (lf 1080969474624847936) (lf 108857557303356) (lf 10773348927598900822020)) (node (lf 1477229061188665412) (lf 8265006135112823734324) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7584211023) (lf 990899676537126980) (lf 7584211023) (lf 7584211023)) (node (lf 3440943) (lf 97860561813524) (lf 3440943) (lf 3440943)))) (node (node (node (lf 22541129293829) (lf 3375457) (lf 891802890870947876) (lf 22541129293829)) (node (lf 63225610018867) (lf 102265050841128) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164759) (lf 1008926169741606988) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896983) (lf 1044925282630533128) (lf 7986896983) (lf 7986896983))) (node (node (lf 1187977) (lf 981874338628845584) (lf 1098969576328855590) (lf 1187977)) (node (lf 7010591510958326464662) (lf 136349911810120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 127552744579084) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672121417788) (lf 1099005861554978824) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 98966985867316) (lf 1044950574216921138) (lf 270359)) (node (lf 70922862567481) (lf 136347495497768) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577781959) (lf 127556167974950) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 8707745985290935238668) (lf 3318163) (lf 3318163))) (node (node (lf 100617059360903) (lf 131952334995532) (lf 134155988795452) (lf 100617059360903)) (node (lf 1053955576127045770) (lf 9150593965840568942644) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723052) (lf 945866978798223434) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359035) (lf 127555697311764) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1062958370958917652) (lf 1204359)) (node (lf 10994736874783047434250) (lf 1135043458626453624) (lf 1099005865581510724) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 1135009369000837178) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 129755190755416) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 3441009) (lf 9002920925262728740900) (lf 11476885643)) (node (lf 64325255864371) (lf 1116988375569465390) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033349713947) (lf 122604673466376) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710259515448) (lf 8117369107938839773192) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 117660831678550) (lf 8707773023381373927466) (lf 1237015)) (node (lf 136901614297269) (lf 1135026963334791258) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 12818513940) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 8117306059743079727116) (lf 909407) (lf 909407))) (node (node (lf 4362346513) (lf 1116992774085738550) (lf 1044942878038065208) (lf 4362346513)) (node (lf 55530505183301) (lf 6862999539014284247086) (lf 55530505183301) (lf 55530505183301)) (node (lf 16846266603) (lf 101161445589048) (lf 16846266603) (lf 16846266603)) (node (lf 3490065) (lf 1062977064804384780) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 1099008059235991572) (lf 4630618117)) (node (lf 1941645) (lf 1008885487810969616) (lf 1062960569982320714) (lf 1941645)) (node (lf 63228026216531) (lf 8855446067257749012544) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 630578718649188360) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 3539321) (lf 8707628905994274553894) (lf 702640716170477700)) (node (lf 64324987297813) (lf 100066027700278) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 990866691188293640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315186360) (lf 1098953083654209544) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165808402568) (lf 107215269134376) (lf 9002839868166017318962) (lf 101165808402568)) (node (lf 94905178124558541550600218) (lf 981883680853491752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 882795693293994020) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 7231925394598193938444) (lf 8658067569) (lf 8658067569))) (node (node (lf 417827) (lf 1135009371618508858) (lf 1062977067757174840) (lf 417827)) (node (lf 98531217785703672605851654) (lf 9298276001523035996206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314358860) (lf 6376063036) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3326245) (lf 91265370996756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3342681) (lf 801730899531415588) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 79169938063376) (lf 1099008059235991640) (lf 8781505959233624260750)) (node (lf 14765670596) (lf 1117012562409111624) (lf 14765670596) (lf 14765670596)) (node (lf 16980582645) (lf 74772696432648) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187857) (lf 3539327) (lf 1062940778772791334) (lf 1187857)) (node (lf 65424633258023) (lf 963875883843240000) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 105012756185100) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 8707773004689676255240) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 95668450983982) (lf 891810588660383794) (lf 14698111115)) (node (lf 1423205656064114740) (lf 105557948629032) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9003074085041038983332) (lf 1098968476817285156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952545) (lf 909804095509331980) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368103) (lf 1135012670153392192) (lf 990902974870536252) (lf 1368103)) (node (lf 50033081294923) (lf 927840484519903284) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927727) (lf 1062957271447494724) (lf 7449927727) (lf 7449927727)) (node (lf 3162419) (lf 945853783786012692) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 127554355167268) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 113260167282728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 1135030259721961548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 747672310840082440) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 95668451639342) (lf 801734196187250730) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 119857237147724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517664) (lf 1062926485121916940) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224719085) (lf 765688905285664780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 1008905283517022260) (lf 127555294920754) (lf 221199)) (node (lf 96718788228421268288241696) (lf 123151745384488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803303) (lf 1098969576328912934) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408135) (lf 8707754992490189996044) (lf 3408135) (lf 3408135))) (node (node (lf 1035927981531652258) (lf 1135020366734786638) (lf 8707755023276515573828) (lf 1035927981531652258)) (node (lf 42336231399437) (lf 9297996782744185028662) (lf 42336231399437) (lf 42336231399437)) (node (lf 202318730371182) (lf 127556906377290) (lf 202318730371182) (lf 202318730371182)) (node (lf 3178813) (lf 108856349261844) (lf 3178813) (lf 3178813)))))))
set_option maxRecDepth 524288 in
private def p35162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e2e275874f0a0149be270850a82bf057493740cd82be03340ce53898a9616229c3c6d1069514162758504a70b15c42c445e58bca178c29d538386de04b417b538190f622e645d88b8a6ff02ec0b8537d8ae216127c6c3fd08163e329bdc38d0086046499e83a8a6f30e6c1ca8462a6ef054c05b8168a6eb1d4c2e58708a6e706c40a153718ea64b749b0853aa6df14ac0118202a6db13cc0d887550a150d361b6834ca6d706c428547d390061f4a9b4c13f26cf06940c7816ca6cb4d849b1422d852a00bc116815d069d4d8e0318202a6c315e42ba873884ff06fc13f413f834a04fa9afc6d106994b763a992dc87131d5c1c4478b90ea1e2a9aec36b035e0e2294ac5ff0fab4a543ea535b818a09421a7c36d069d4d661b686d1069d4d5e0aa816e9f3b1cf432586f49f1717bc2f5853a9f0f06f404682209ee7484c1e892289edb3db47c38f7307fa3e727c3cf6d1f0e0fec7bb4f8788023db67c58f87080e3db29aac72b0e461afa9a9c73f0de94d46097847ea69f100c1ff921aa69b00fc1d5534b830e063c0a05349837a024411053478c6e117a1d5c54107551da620585410b2a0e340de808d007e1da240dc87510354d160c3818f028d4d0e2ae805103b94d0607f8041057e4aac95847ab90ea1eaa99fc6190c161ce299ec81d0f5b200c3d6533b8a4e14a436e4b538af62d4a99cc36b0ec606d41c453378eae1c3299ac74b0bb24cce43e9331914622842ff532f8bb20da4062824e913b1cfc36285b309921bdc2fe88c711922272996c74306fd4cae275874b0a054ca629f803725a14c9e11d8f5aa5b314fc96c53258a8616540de808d25aa087c991d2910f694c8631380fd023209fc98fc7df0f454c7698187510e714c6e35686b50e714c66048821e8fbf23043ef41498a7619542e74145828a06240a453178222114a173c36705cd4c5601c83a700fa4c4e3c28814a5d70d8c975531180720e9a987c2eb16a54c3604c83f4a61723543ea5309825e051a974c67525d14c1e3a584eb0bae105c2ff9305a52a20f2981c6cd0d9614ea100c1c304014c0604c83f696a7070c5a952ff86d60e2297ec54d0cbe161297dc6cf09be1c3297cc5d90bfd4bde2ec81e104a14bd604c83f8a5e71b4c22784bca5e313ac0d192eb0a064bbe406887f910221fa976c36706124bae0d18382a5d30d9c0f085d904a2060417452e78d92053c19e52e586da1b6496ec5e30e7146de27984e30a1546d627a836d0db61ce28d8c65f0e1505ce3218111052105c60b8818702e546ae15591a581fa046a8c8c56700b60f02835c07f1ea71edc3c2c8c30f091dde07980868ee714f48d985510a9e1534835919d236e011496e91910f7a1ddc40d87bb0ee622b48d9854f233a0e342a8906b008a14f41d591b30a9a46dc2a7919d0a9646d42a8906b0a7a148c28f83fd1ea6101c8d291b107f24b0c253862523554b8e02380f3017d1b0636887388d7b1b0439286bca5c3224c3dc52df8dd210342de52dda5a2464296dc81f10250e8e1c683a2a5b31bac2de52d78dd219420e8c1b903a14b560dc803d03ad4b4e2c985b8a5a306e4967c2bb03ad4b361c683aaa59716542dc52c9834a050a963c3a70b7a4b1640b88939166224a961c2bb25771bac32847cba5761f2a7a9c3fd0816469404c8f52a5831dcc45686508ed308843e5876910260eaa95fc69102720bea95ec0f7010d20b641692bb9182204a95cc5f508694ade41688c10f69074e01f81bd0a92074a95ac54500860eaa959c0ff02354ac62a382bf03ad4abe348813908fd4ab61c9862501fe1122955c11b25531eec3d4c8990f514a9e41688c10f1d4a9635486af0e710ebe02783aea5471a943f488d511694a7e1cc929e8b7f15c4178806b040516ee2df850f0b754a862c984010b794a7e2d680a307ed4a2611d9288a53b1b641a5529b8a9e15548575299872a10641d7851f07ed1c4627c85f1084d1c3e38787230e214a5e39085ff11a64a5646a889aa5272304416481f8ed2207a852c23f21494a4646087caa51f1bbc2de4007800e000c2ca821e909b04bc0ce48218ee621323f1c7730fc51db63b688209dff08c477f4835906a1f42946c037006600d477d528b8b7a20b44608890a51308f47bb5287847a3d9a942c73f0bfd4a0e2a79281872a0eba93fc61b24fb1acc2c5527b8c36161a41ac77710691f0646087c0a4f31f843e6c8b30f991e7643e813791461e7209ac133026e00ba098c135026200ba93bc12b025200ba93ac6cf02ae12f2603c0c501d12d4e03782028efb1fdc46a88c487030d8c1c0477b8bb21d2c27680c50342140c43b887d0efa1dec430879d1142128c07384050bf92d2e5a5831106060c3c5a94b4b9696301c1828b6696970c1c1898b4aa34f06240c7816ea343054c0ab83f8a33746848d3840b2335468620283ff234149ce20591c6a4db46f415d906c9ec73d8c7b3840923e13d8e20584071ec549ae0dc81d2a4d349ac9369268a4e33cf478b82a91ed149b693690830536452a937c7290e4608a41a7526ba4d60ac414c82ad20cd49b614f82b520a949a6934926ba4d60a9415d9052a4d741cc150913ea4d341a489b82a92331499e033806b03390e961c683a4a4b349649338033006e3bea933d2591c9a00f471c5259806a00ec0208e3a9f273e4c7cb840924b13e4e20584071f25) (ReplayFast.packedGroup 6 0x1412a08d30b0f31503e36483df094550360658416a62b4c54073540b8db61302a04c5c90a7502e605c80b5005d501e33f9405824e11c2a01c12d05f5500606293ff87024f6c07353fda79217f29fdc14f0d920cfa9fcc6590e0d4fde0a784a2a79f4f3c0a053f58316065c0a0420f841e084c0ef830106122f149f9c12d05f94fc60318200a7df15c410053ed82ae12fa9f5c07901d14fa62bd83cca7cf1b1425153e58a864b5497085bca7c71eb442f53e1834a05aa300c1610db612fa2fdc6010e2a17ea9efc74d07014f7638c85fca7b71e7c40653d989ee112c93a53d78e9e0e029eac04903b94f4e3d18118a6b71d3c9ad53d1828a4f3e096832ea79b175c9e5c3b3082d4f2640788a6a78f01249a041b38366236a9e2d3bd0a094f0e0d5850aa7834c8404353bf885e10ac5fc8bef0bae17fa9dec87f11494eee41e8798a7734be45d053b78bc209429dac57126c54ece07493150bfd4ec64108818a75f1b1425053998236003c0585371915a21e29b2d34f06fd4d6e1c0934f901a21fc281534d8fa61ec29a0c55103b94cb60ab8bf4a643017c030819c8f5f1dd43d753198a961612445c18511154c563d088a6a62306940a052f1818e03a2976c1390d224abc22682ff02220a4a96fc8a10bf94b76088864305254b5e0e19370845b071c11641498aa60522963c38d258d1dee262877aa5a3070c9b252cf837e4c82961c38d26294ac618692e8a4df00d408c51b18a7e4b5a8d5c5472585301e29f92de91bf0d8c97848dd86da4e6246dc4f324dd033627a80cc91b310149a748d788164d3246ac6cd25b9234e1b4935a91930d8c99648c783724d021d5c38d0755230e1c693109183166c98c48bb80824ac2459c54725a1228e3a792ec9103010c8d54777808e1dda43ac751236109ee0df827a839f06e40e7438386c60e0a127c369049d08760de821c844306f4110421f837a087a1f7c39107dd219e0cf8c068a0713ac28143bb871e0eea1e0c38f07810ba61b382e883eb06ec0fa41f3837607ca128c36904a10fae1c883ea85cb0d9c17242e386ce0b8a126c369049907560dc81d4843706f410d41d78372075a140c1bf050109f60df827c86ff0d8c1bf437d86c60df21bdc36306f50e9e1c683a69023010c1d244478726111a1dec38f07790efe1c783be87870e3c1e144438726110a222c3930889128e27684a2882b13c420a477f90221dfa407c811101d1fc640887f08fbb20443ee47a190221e820c2c881030920ee440883a908b220442248039102219a3cfc8810f3d004640180108f7f200c3df479790061e5a3c6c8030f191f9e40187e68eeb21d43ba487190ea21c242ec87510b91e5643a8794909f21d44274569914615a23bcc8a30ef1228645188a09087228c421482b914620aa3ecc8a30fb11f1e45187c690ab22ec42a4829917620a2456c8c9118d218e46488629073232441c47f991921fe2443c8d5110d218646a8860907b235441e47f791aa1fda3f4c8d50fd1226644c88ac90df2264437485b9132216a400c89910011fd644c87f490db22cc4364831916620c23c8c8b30f21216646188588fe7230c3f947b391821eca3b3c8c10ecd211e46088468e43236c390488f91be1c82446c8d70e41222e46e872091132364390488791a61c822b4c88f0ad1146e444851a910b221c28d47b3910a146a3d8c88d0a351ebe445851a830b1ec40c247818f5e06123bfc7b3030901763bf805c8ef31e0402e40118ef200423bac77500211dc63b880108edf1dbc008476b8ed600423b3c76700210d960dc853f259d0cf61b2833c867f0d9419f44a589da1292250c4ed094111be277846e88e313bc238441789e2105a1f4c39107d10fb61c883ec87cf0e441f3444987261122280c4eb0a0113f627584fc89ff13ac27f538b83464e2a9c3c36d270d0e261b58388a6d713cc9b5536383864d8a9a8c4f726a14d7e1b6935ea75b0c9c9ae530f8af64c3a9c6c1a126554bae3a792eaa693166c9a4530d87324c3298bc643262d4bd61cc92f4a56b0e3495a52d58a864b528dbc1ab236d4b9e1b292e6a6030e649805191871e46421d7c395075d4bce27a92f2a53b0db494e529b8aba4a6a93ac4df24e9097e1b8825e83bb07040ee442789f2109a25cc4f509710fd61cc83f487e70e641f942f986de0be217ec36f05f90bfe1b782fe86a30db41a8434b86da0d2a1a4c36d0691080e0e1820283ff070c0ff420583860812146c1c705190a460e3829088a70e6c22941fd838607f21e6c3970799120e27b8482890313dc240447f89ee11fa17bc36f05ed0bee1b782fa852b071c14a428f838e0a3a149c1c7052508be0e2822e87970e5c1e543c7872e0f1a1e4c39707910fde1cc83f687f30e641fc447b89ee11ea23ec4f708f9142e279850a898313d426044bd89ea12f225dc4f5097512fe27a84bea3430e648d0536f864a4e3229cc53926dd4d0e0e09342a55f13dc9574173838e05ca95fc36f257d4eae02792828b7f070c2df53a981fa4e9e13f931fa63e046a9d2c12d02814e8e02183a8a7434cf41d4539f81fe4dea9cec54d0b0a4e6e294866c8f8b22ec3e247eb91761faa9ccc22306914e5e0aa8168a72b206c457539381fa4dea9c8c7ab115d035e2e085c70a75034e06b80d3005d0ea61c683a8a71f14ac0118200a71b0dbc343812d05f5)) (q (ReplayFast.packedGroup 6 0x1bac1998ad8a9cb35a46bc8d770e5e0db4394836b159a0ccc6b182c51afa1c243758ae8a9c735a46bb872f06da1ca4a72830914ee0ccc1aa8d6329c62a2aa72cd691aee1cbc1b6872906de2aec19983551ac62b2ca71c2c50e11538631c828ea9bf023405854dd8666536e2ca8f86a9b31e443dc54d787aa0ea2a6ac169299f2a9c55283551571530e02094bb82324aa40ea54b9808a0a12a57c56f07994e9e3188107088d35de1b6836f274e34bc6bb8d63051e05cc31c8d711a12231c6be4d77a74e34bca5d8d771ad20dbc1b68bc1031a064c1998d61154608cc0b453a7a97252fc6b193431ad635dc6be8d09299e010ca578627274d52fe1b6836f051e0a34290801703b952bea5782ab1ac552dea5e832ea96b012c9414d77a97e52dc69794c3296a151c6bb54b59a12533ca5b8d2f008252d4a69c1190f521eec0eb54d18c4e193aa67c36d06de03ec07e828d1ac553362a386272997193ca64c8b1298f1efc0eb54c58c3609baa61c199031a050aa60c79d28f952dea5c94bf0e521ccc35b8199031a1544a5b54bfa96a0dbc1b5820f065e359c185830d166d52f639487330d6d52ee1538d08a97306640c6855b296f07740248140a96b52bc6b194b11a120a9c1558d2f1afa52ce024855b03b952be1b6836f295d52c60cc818d028135de6bb86b31af952be147828d0a4218e400b8d0903ba35f415f8d2ea95b0cac0a154ab86de0dc4a54c06303f9529e2ec85fca94b0d6446454a3a9462f441aa8bc8a9470d5c1ac8c18a7ff1d340cf93fea94301141d1949fa82a49aa31ec6410c79527636386f6a93701040e754998ab20ebaa4bc1b1025e142c3928480a92b19cc244869ca927168c2e75437819650daa48c40b2021523e0978140a91b00dc1068547056a02047a981d4a917058436d84bca9131d4432f86baa6e31d049b854878eb61aeaa42c4e3010b1d6c9e14083810a020c0175483a7b60e0aa40c6c7067951fe3a7947d83421412a3dc67f024e0ba2a3cc7bf0f610a162a483a8826304c4017828505f551de2eb85fc991f19d41744c8ba37e1a6c9324c5f99162bbc2438c5f098e319a645c48b090a322c2638c8ea8eb04e424154738ce61a82902c15102d1043e7b688d9240a102c921410b821e042c0ce523fa47e3e5c1ff9214963f132c2628b1ea423112c23d4f939f264842a0ec7430d8a1324a0e547186da05540ce546f82aa0d3aa13c127284d4f5e0d193d6a8db05549af5453910e514a2c5c58b0a3a1632a35c79d01cd2fde0aa8bf6a8d3088c1a747818f02039aa33c44b08fd5176a2e815b051951962a9866ca8bb05cca2e828ea8c705f419f54618d8a1bdaa2fcb2309962c12a2ec6410979210e421887ca8b709cc97354598fee4b9aa2bc139090151560978480a6e314049b886f4a87b0e6c1cc84baa86b05540b654278cfe0b9a9e6c15b03394efe19f84a310061ff29dcc7ab0fa12fee22592ae97f31e5c40e4bf58db208ac1a74bf386da50d25f7c57707992fb6322843d08c52f9e86f820921012f660ab84d902dd2f163aa81b29743140c3ce9420968b218c43c4ab7834a05a2453c32126711ceea0a83a8841f1cec136820e882f15442c4420f8e762fe45f38bfb17b21d341078417107a226c9df420f97f22fec5ec874d06c61cec5f3842b17de175c1318ba1168a032c9df889f114a226c45387c5108a4c2c40793cd04a24bdc1c18bf30416081c5e28691041d105e55b817917f21cec5f3842b17de175c5f693cd082e10545f983b107ba0f7c0978bf50902055c26c872b097d2fde111935897cf2fdc39d8be7034609a45ec532d8bb24bdc3ea85fc97cf2fb45fc8bf70e961cec55b81a701ea2f9c281887d11424cb439d535782a2054c017532d84c64ee25fdc2690e752f9e26184c526591cee55b943d0e762f3630e91b6949b055c0b7473b956e50f40d58a4d0e76067c5ec876328ae142a39dd43d179a1cec55b81ab17f21cfc5fd84e50a152f365f68bf9156e50f40d58a4d28aa2e841308b4517b22f345f3807928b216cc2fd88a5114e1e7c40780eb27be029c9ab4bcda8aa2e841308bd906e22fb45fc8ab7287a06ac27984c309b213945fa8bfb0b661b14a0e8355179a055446e8223069e1cb436a94270182067412f810905ea0a42a13d43d156e13945fd9455174209845ec84d917ea1b142618bed17f216cca0e8355179a05540d58a4d284e029c0b44781826e1e02a2ccbfb0eaa142a41fc863107d515ea1e84e3156d51565fc85d9149a03145a2944f17cd514e44d85fca8a31d8c285544f80f24ecaa26c15526b150f621d8a4d17ee068455b826b04ca2f645a28ba10e9e03145f6943d0a0621f409b80e900f22f9aa25c1a5269605a2a24c15102d9511e1d884168ef7053c364877aa88b1c94395870ca8871e5c44b5441845e090aa1fc74306aa4ffaa1ec4cb098a2fec5fa87530b964beaa1dc6890e7150e61ef94378bc21052a1ac6d5069a18f631e8738a86746842135431901a21fc282542f8db20d3a9abd35706aa2f32a16c44b097a1cac23f532da65a05baa15c1b1285304b40a1542781ce1e7c45285faa84b06d4a11c75511b50f6641483d8a8430314073484d89ee2132a0fc743283b0e0437b941b915a201a9e6c42b17ce4f345f7541983464d6a9e2d3c50bf9505e2259350a82b1efc40e54138f3a) (q (ReplayFast.packedGroup 6 0x9ec28c800f0441168e5e085130b4601142a48d0b19b633341538d489a17342c68b82a1054e343a68bc0450a92075c3de881b07521eac68591a51a3e0f541e78c9b1a2e363e03287769a1715240228d0b1b1e0ae40eb87bd0f56047298fc7ab110135e62a4804503ad35260eb87e181fa4aaa2d1cbc10a26338c6c88d091a26352407e82a7008236cc6bc81d70a1e14442a18ddd0b46360c199949b050207843f087cd043935e66c88d1301fa0a9ca764d4981fa0a9c020823f1bba08cc2a18db31b06075c19987b50fbe09ea0f4c7df0f69079e0dd81e703d21eba69ac3fd19f934c60838631089134161fe85930b7907b668481bb06da0dc40f681eb0f621d9c2c78089045d0c6616b831899db003c1404cd1901e22fa5e0c5131a6a34f46688d491a0a34e41518d3d1a120db41b7837119da34c41998b9f973e35e45e04ced9a720a8c07e8cec9af3078459a4d499a0a34d46a482d09abb0a043f387b09ab31f7c3ff4d518e920e0a6a4c0fd052e356428886311a9235e46a895549ab334e414b80fd19da34c419980431a834c7c1404cedaa1e168c6a28d5907fa32e62a095549953101c1d54ca1818a067ca1f451386da0dbc6548513197234f46688ced052e35046ae86391a0a0a5470a8017003e341402181190f5220641d480f52aae021c650555787aa3532aaac043259a54c640e94bf8f5a046a6a0cca9197233446bc8ca929d632e46a4851319a233b414b8d3d2a6234141b6836f052a03ec00f8d41257634e26a0c625071a22a44578899108e111c2348d41297e35e26a0cd090376163c293851b079a159c6a055518ece1e8aa98cd792aa254c468255519a0a14bca758d490c4a0a5ca5f88af2aa21942a5fc625297d55463758d3899db53ac1b6836f051a0a3c07d863919d952fe427881b08924ad424a83fd25ea3512676cd5d1a9234f46828d3919da35e611f8d589ad308fc3844cb9997252fa676c043057a35a265ccd792aa2144ca758cb919da08ec6664ced852e33b411d80ff0086337c6b4cd69257533b611d8cec9af335e4aa9c36d06de18e4162828eaaa308f411d8cfca9770b04a5f4daf8f8207ca289cca90a26151469e8cb98476338a289cca929d60db41b78cb91b5e18e414a828f058a03ec6a485131a0936be6ae8d7984763402289c0430a8214442898d0903760db41b78639052a0a3c00f8297058a35546688d590b4634c408c87a3108e111c2248469092a4a846a280910ece016ca578d40997309c469e9517058a3782654c2711a1232a42a485472a2e378414b82c31b42344c10380411c2a4aaca4d4ca9aaa232a402294eb1a1206ec65c8d791c1e554ca758e0f01fe01146848e33199236b46d782072975551e00b8025017d36be1b6836f052e0acc14786391b5d337696692c50b7132e66bc8d24995332a407a8ccc99533424654820701be554402282b303aa1ef43d5878b2aaa32e466e4e1581f6385265cd4eb01e24acc65c4cdd9a12011410382b303aa1ef43d594eb2a8d32a6aa8804529d632a407a8ced199a3374aab8cc91a01555e15f954d03a932a66848209195233340788c9a9953342402294eb037632a46768cdd19923404aa9c2bf2a9a22ea664c36d06de3322654cd09041232a415f9552995303c46544cc98c720b0c1474ca986de0dac6548cc919821acc161832eaaa73424104804529d6075c078954d197155461388d132aa65542aaac05700f5554e14b82bf2a2d554602094eb1ba2553e0eb954d8f7a552e3d592b2a577189495d5549a5663822aa3d2b319d9551600b80252a2b03d405f45a386da0dc42d19514980f165460352e1a5c216e2aa1c37106d609baaa0c56103fd54fe2ca85931b16543c6ff553d866635f2a9dd4dd0fa21e54a6f55398dd234baa9bc6ef1a5d54d61998d82aa6714bc1174e1581fe0db41b794eb052a18e470a553181fa03fc69a94eb1a9154be046808f1b06543c6e6552d903e204c1d4534d8b364d349a4478d80721e32a95cdd90a923552a94c5270b9d549e1b7836b065d5496297866caa470a9c68955218ece1e3c05554b786de0daca5b551f8b621ecaa8ec0452a39546e1b6836f06e2546c0fe551d8e760752a8dc01f052a14a40ff551980b20202a8bc36d06de3784a708d90aa2b025c1175513811a02b2a88c0450e7649aa3c6c78d074d354620384571aa1542e02c950aaa1f0db41b8950d8b5a028c117478d903a1e34040550b8f7a1e2c040550980264a02a83c59b07d5541629383f69a133424a5594b0aa074e4493755018782145c22354ff90422092a7ec74f098a237aa7dc08129f31e143db926aa573104c06f92b8a9ef151c71952a18b424bd2697c54303ae4b849504d099a5e3422a7ac01d017d531e96694c7103953ce30d8430a9e3023ca77c7bd0f2a02c26bbc419253d35ae25392f49ac701941e643ed8122166c1f64d61811e02c2697cd631ad635dc14b8d611a5e53b602092aa9ad7358469780411aee0a5c0eb853d0a9235aca7294b09ae31564a724d6381fe03f46b88d6329d70db41b794e98222190c14a54e78b42173aa72c04b2501538ea6c80ac9afb000c002822124f20a026bcc37106d653126b0c23b1ac135a69c881189acf04649c8864e9ac335dc397836d0e5206340c9823d046235e46b481691ac25394a718d67058e0b046be87091ac6) (ReplayFast.packedGroup 6 0x50aad8c63708a556be31c866cab5b0acc0ea55ab8ab60b1c02681dcab53115c35b55a780020ea2991c1b911764c8c46055a585d60cbaab7c0412add568e16394b2ab43114c231559f85d60a4400f9562ab3b0b1c9a1559b80820462162c55b058a4f52a7dc05729f556662aa83aeab2f563c9665595856a083a9c5c1a30e9e0e0c977938aab27031c0d09413a82603a2ac8d3bd0bf9563e40e879701615636a6f8bf90755562e45c8888ab13207c4238447088a145c1ef83baab0b016c2b383bea567189474592b2ab0720843b85577a7021a9224bc5930802125c1f352c1a5822062abac7ad0229557e1ff92cca93f14bc22947938f261ea408a53e98c720a4a998c0510aba4a02992c045293e4b3298bc40925993b86335870a9d1b0464745d3910ca13a0e2018afc9cf34cf408a4e6d891e205642c881489e739b413684f309f210ca736c4f309f210c2734c74d0bae067c72dce5b0705399e3a6837c9cb74cc44054e5983461d3c36284c706b2529466ed41b0de9327e244848b170d326e40e87ad110132661cd9316911b0afc0ea48858b420fca427c06507911fe63aa84e527851f9e36d8161069d1f3628683a88ef3164c2a08cdc8d8301bc9f446718eb21afa2c6c7530d81032607e86270556350202ec05d1d0601440258e4d01fe18940188e751cde55cc3d18847088e03242358e730ade39da02ece83118e01720f9c8af0ca1041602d81f280bb19c474185470c4a012c02880310026017476a858d03ad017674185470c4a012c018805d1ca60ad40eb87bb11321f34327405d802a012c02e86711d060eb40188019002e0e54082458d8f6a211c22384691cbe11ac72c83cd0ade3982082cc9f1936163429d8641020916362a381b90c4a0e4c2b0877907f2396c047858d052e075c72a87b5108e1ecc22483e12ae916362b08529193e326c0dc829305220cc4177934d1c9e0d0c730856b26361ce430c858c8ef3151c3128495089221443df87788cf715c4ab146718096017407f8e830cf6012c07f85470c4a0eb401881d70a8e1eec44c86710ca11f3634d8e5e8ce31b7c3388e630b9e18447304671a356395202ece830c4a0eb402580510062149c02e80ff1c9a151c33887bb113219ec32786950b123982338c5470ef1041673085890b0e182c98d405d9d060174312804b00a200c400981051c9a396c0dc8547011e19c43da877983ae19ee15d8e548ce3149c2c78393108e1ecc3b3844708d20ee4abb41059d06231c08245df84a60802082c0510096149c3128031019221443d695731cdd032602580510026111c4278e7480bb163c31283ad00960144018801700260e4c2d085ad1cda1de413881051c9a39e473480ff0a7e06f404695650f9a3e1c10f80c900ba1eca064c0510096393401893d280bb0e4c42387670892111c09280c903de0ee497387f900b904163bc82710026005c018805100960eb473685ad0b42163c31283930372151c33d81d701fe04143da87bb193a32647318e4f25221ecc44c91ab264a3e1c328864f0bbe1b1c39e8671111a1fe419e477980961f9c33d810701fe394233dc5470026005c018805100960eb473686250b4216b40eb87bb1132193c328873d0372163c1c987b50f66211c2938449088e13b423486c5079a221433d8e8b08d63a3233dc67b03720234992876706d2177c09280c903de0ee43bc8720910b3a44769808d07721d9a3f3c013002e00c4028804b075a39b42d685a10a4e163c31283931c9a39e47348e6b01fe14fc0de808d0f9a087c1228e75109e111c42888210fce004428d827f03de0b541028e66909f11a42358ee08f9b149c2c783930fa21f344278775110a111c23483b91dc149e6140927929b539b67368ed59daa0aa41558e4c9dab394415f8e6a9cdb0a5c2d685a10a5e149c312839305260a44198836d1daa393473c8e6901fe0adc0de808d29b639b43e882eb109e1dd4733844700b611a4770c3cd1ce53b562d485a50a4e0afc15a8c9f1ca6553c7304e83809601440188e651cf603fc7418ef90a863b52741c04b1d063b840288e7b1cca03fc01880150b420fe424a955f108e11242888ed4aabf012c0288e7b1cca03fc018958327a53a0e0258e6501fe014473d8031002656147768ef71d064f4aaa7d31b0b113a0e04781b901fe0e4c42387671d06553c288955eab0f183c2e785270b3e167498d9388ab0b012c73280512b0639eaaafc44708d211acaaf558385723afaac0c89325713b56ab78ebe9d0715c42b78e8300b63b52abfc56f079555f63d48792aaf74acc2249579908e1e8aabbc3cd1cb155d62a382bb29de075aab9c2bd256555c62948202aadf0ae4a69556d8b420fdaab5c5ad07f155a628c83eea573164c20283eb2ace4ae42dc5567811e1014056408b87260414045876687d7023c2c983eaaacb0af495d954b115d558e1758202aac31b44384555f879a3b52aaed4ff08890fae20283eaaab70bac1485559a97e2142aabd2ab25a9543e1e794ed88160e9aa3ac0a101460d3aa1fc69128e94a2e28f851d08320f2c6bec01d07ed35260478593080a4a2c1f54d17807a00dc7204d0b845205741a441e9820e0a8414081e903ad2f06685851103a21ed494887df1781342e13e8d7d0fc61eec0e74ccd80820ccc07e82210f9e4a443f187b5050214440eb4bc184fa)))) (q (q (ReplayFast.packedGroup 6 0x236420684092411289e5138a28ad9f16cca4e56cd89c21c2ab65c35715d14fb626c93ecad671d24b5956c98fb21fb2b63c047017d289e1aa8a26ad8b1cb439384e11dc15b0e2ce85cea26f3fa489b82a720d15b062e6853aad7f22b437840e381c6140ab5ec4d70e0d590e02d9642ad77068485556238e92588ab5cca3906b2288a916c3d124595ade20f9454ad6b006401380bea9eb004ca7a53f98e5a1c9c9fc56b38e7a310a785c03d1e155ac61fd84091f111fee45087fa850f196c14382caad5f40dc85482a723095ab68df8f550816467ab55d2dd08c50dfe3a4837ead532c1cb53c35515a15a961aa8acead470ffc80b445188a21302b50c63905215a36b468ae4a0d700dc83581cead3f473c1ea8ebaad3b15cc1e3569b854644fab38d1991fd20aac89b4713ace21c4a56cc35306b22b62b41c6392d0527b64f69697ad2e5a6c24389e693db27b450b569b89165a5ab4cc485162927b6503848513d95a5e502848913d55a56245848718555a4e2a59674ad2319a4ae2568f86b22caab46cab506a62b52b45c5a507ed5a2691783d12431025604a809303395a1e009801501b95a16139942697132e542428b88ac4b5814b1256638e6251542b99662ad0759bc2315681823e0bfab3fc66b0e1159f62738874acf70784a3d48418ae62102b3cc56b0b0d594633596509ab335641af52d78e6e1cb439a87310bca4b5c0e281c72cf20bfa96fd2df0d3d59e60c78350acef070c0e382f8aceb15ac2c155cb8bda572ab39c64508c50a2e145834cac1f478cb0791d0a037404480d83d11cbd59c61cd839708f559be0e3839b0c8614eab36c28705f559ae185961cacd30af485356678556417ab32c6c9029e1282a48d09507a24232785c54324d51c4e09a8480889b11349a846a7a066524478546a38d4e1c4c3515663ac0a523c1e3534f83461d3c265934f061e5292b30c741099613f2a07c40d1ee1210e4219438907f503c41f9438acbf15742ad9220acbb137c9f6565b8e8e1412b2cc283257d595e09c82feacab049c23756298e4e1cc435b55db8e8e2e628cdd5db233659548584ed59daa58a2b2ac2ab057e418ab29c18709795946273870aac9f138423356158e8a5852b26c18f05fd4d963a79364ac971d2c28256498e9613f28cdd5db1f613dce3f582e89eaf3dcc7744f4f808a4b32415c74b27890f6e41583da9e9b466c7ab8f4d07fa3d3ab23c6ef0dd646f2b22cef51dba101472356438ace0f0ab20c3fd075558fe09c82fcac7b01140ea4daf9b5e1ed2071c79d01c504162b38104a5474a8ca3d563b8fd20ba2b1cd2451f3e0ffc90e5637a4b63e542059212a45700f4a8994d924d53b4e9158eeb1da60f3c765522ba45647fc1e99214a4570f441ea922a9dab072476a8e65054e3a92b1ac04124d558ce15f94c6ac6300041d3562f80d6080ab16c32d0b15427696e82fe9e47423c79183ff213942ae3a39576816702cc84e908f07f642aab15c06f040142160359084ac533b5473d562799a21a92849c3fd1185421617882029ce7424c8428e71079e39ca842c3d307aa4212b12c13b0901210620f806f07950f661ec8840a12739d484483d12125585e3a29616917b00d4738482b905622f2b11c1a32aed588694888c0a5bf4b7c45e561f8216114aabbc48b2aee1412b0ec6750d4902ce059908b0802421a059c3fd080e4262057c0b3000602bab0dc0652afd4e069c08504ac33562c35256178cea58562fb86a52c2722e444f4f5f9ebe0ff47ad5611ac22421c2028f18ac23102c1fe8f1aac1f0ffc7b35551aaa2046ab06d22124920ffc7d1560b82120a42b04c1a702d1581e20d9300ac0b01941e556038c4e03f41405601821a0a42affc5210a3a0bacab1801f052953e601b94f883d318c40f45557807a555a666c2a319994d361c8934ca58f1504963550f807e543a95dc2bd2575559629f95648ef30ff43bc54ab863a50a2a00c19f28014b46a5592d0abfb0aac96743a38a820e8aaf2c56b2bc9574e08695d2ab930684ae455fb807a49aaad6c0412b59557e01f955e8b1b0db42c65573807655ca98bc03f262d34162a08d04a873032ca1c540f829e503aa10c19f28414d6e0d0935aa5ef0da497b53ad8a9257ea68bc0451a2d2f660d58bd891af0e3446b48c1837a230245dc1b9117549d63ab93ac89eb13d493a55fb808a0e9aafcc90b125a0d5448454c78a92531aafbc08d2beb165410f55f38a8a535aaf8c4a707f1515e3489456abdf15ac2b687388633081c14d83188bbf15c42ef55ed8cea0b9aaf5c2230fcd0e8e1fe83a2abd3055c25e55e780da0f22af2c59d0a9614eaaf1c57307955786034819cabbf577c7f082a11f5d577e15c82a320bd577618f81feabb7576c8c682bf1fc5576e15482a720795766aeb8d091b5a362c6ce833305ae2f02aebcd09040e36b2a7cc20929f201eaaead36124ce080aae9c1950326574631e8292a8e7121ca3951dfaba2101c1fe91deaba3473420091c6ab9f0d4c55955cd86a62abaae5c5e90a755726062946b2719237e3a788dea8a306d4a2855c7814212bc1fc54c7808a531aae2c7270e5a1c1a9e6c7510d6d03360d680cd010613d49e655c3898a4e32ae0c1a925fd56fe33386bca8e71d1ca3955bd80820afc95955bb8c4e09faadcc847088d56de23593a6ab6b0b0c14855b38642) (ReplayFast.packedGroup 6 0xf9abd5c23d1c6d5ea642d848eaf4f023c1f457a589da13bc07f8444af470fa4bd0d29310d55e7e11f8d02af3b062423e579b8d0a4d42bccc23b1a055e5e2aa928084ff18c413f5795806601fabc9c75b26d55e46375853f0b6d4d960d19364af1f01240318086af1b195432e95caaf170dbc3438738a813170ca04575b8e9a5d6aab5c0a32ad501be037978aa4cf16042bf853a840b499c1025787af0e0afc1548fd8a923524473b578b8af60f2abc4c68d09015e1e7d582ab20ad5e16293851f0b115e0e31e828ea997151ca654e979d3a3a5c1e78e94af0340e480b83fb204d5dfe31f863b0e715df620394c68c6b15c410146338c6a18cc39c53eba5ea1b642d6834ea76f067c9f54dab81964eda6d4cdab1b520672bbdc5e103c2234ab73c74f03465b9abbcc6830d0214eab60c5c52d81520e0cf9482aeef584cba35775825a06c41928142aee7067c063874d0bae4ecabb8c32b0b155dbe19293f2aedb1a1435b55678986237a953d567254e0faaa41d48301d109d613a82e6aed71d2ca3e47d58e8a031497c87d525ed5da60da832d2ecf04bc0a1469d8e8a51f443d887d1172228434e97658e3a17fabb1c02707f15d8632a93ccaebf1a14240575d8a8a3a2e44086271d155636205958caeb71764062944eaeb315dc39c522dabde160a60fd4a3183d485e9a5816a9ddb485c9168eecaeaf1d6c28557558386097aba9c19f2db956c623395b108bd5d4603483c8ae9f1764ba3574d833e0e02b9fc5d92e7e525260fcc3306a6307aba5c5d904a21f54ba357498bb217f43ea8250ae8f1d142ff5745a906039aba1d5e702815d0631c8294ae7f584c2ff573d80ca021ab13d62707055cee2d483f2ae730c9cae057378e461cac35d57358cbe5cce273870ea6671d14999509d8272515c957961721395cc60d78388ae4f139cb8fc66b0e1d5c6e330870eae071cacb7bc65f279950c63a481a325d6122ca1856f58b0215fc98153fd8e9a4ff41be411d8a9203fca614117823a001408b56db8ade161a20ac54b0a4e167c98d858482ff0f7c2eb873f0b66132436285f7114a200c42284a302fe1052b6cc0ff01fa4542b62c35514ed5ace2aa85cead270d54594567fadb22b8ab3ac03529ad56f62a395bcaa1f1504a8752bb8a7e4aeab36c03b2ac959ae2a49702acbf1d1cb59565d8c065a4a2abc5572cbd236e0d888daa81b1784a0655f3807257cab1fc6cf2cb91136344844cac571a44b1f56178af658aab03c5a52c0d35760df8d5cab0f152cac3532d86d24cb2609d7271826585c61b4c1386120c546095617861a300a607d617181e0c3418a8c0096df2e245b74c0f981e0c2461855e3883e578ab24c6032ded5826851820721e515ae2b5854f0b0d3a0610887c5101135a62318c9905a130fe19980c8982f027c1a0810d02c517ce2b585f2905703dc41544238ae6108cb024b21831e12f2415c26d2d8a1cb4393882b2cfd2b16b8d8309062a305a415cac50b9a098c41596f7047a10c4740938f2cd92b162e685af1ad2098c41582690e620c04195831d2cea5cc411e96f92e3e5154b6d84c32b2230fcb048ac5185e30e42448c40958b17441b18ac52dea05e41bc966b1641582646f969515cd56469a59608987f09a42d7832b063a5b6c26183010ba2564461f9649164130fe61f8c40ab2317449c5959115c959ae9968a9aac931d342fe889f16462b1445c966aab231d2cac89648ae63098c2ba57159dde5bfe854820921f159b62f8873103865bfc2ba95cb00d659b22bac57503fd5bd67708b20aca308f4384482b8e5a1c9cb3f823d1055585e5af8b7706162d32415c66b10553b86b8a96e890570b4c39687272cfe1cc4b7b96f52e3e0c04134831d2ca216bc39687271056130c770482b8ba21cc4b94882b28aa2e22415c82b2e32585ab97c74b2b22140a415ca8510564e2c5b2572d8ad65cae2a88586ae532d7c46f8b72ae4f2e045b0830b169d5c962a89674ae472d8446f8b7eae4343ec85782091de95c7e20f8430ae3b5a7c8f4571b98820c346024b5196c62d441858b94ae33068c53c571787a248d2b8ad3c90bf1541e0489506ae2741d41ff9078ae233c841048f2cae1f016c3d7570d9af21cee2a480450e753b964638ee4ae1715149bd57098a8a42c26b4c66b1ad15c1e6bc9415275935a639687271ad15c1616982eb05a13d4e01b807d1ea6075a740d0d11cee3aac1038e80a1a34344105820d20954346837820921a15c0e2a090aeae03150c2a4921cadff15d410056fd8c4e1942b7dc6250ca15be675d907f04124372b7bc56b29f3152c2c34c9f80ae53e25b7cb7716e6121c5b74b89993e2e22b0bcb51172a585c5c956f58cc24f3285ed051041242f2b79c54124255bc62a190a2addf010472b56ed8a860752b75c67515854cce999964aadd31d341c154a18a925282b28c72d0e4e59429ded3bd0bf55b9ea1892eaadcb0f447be4c3f987e585c60256e383461d3c28292ef27ad17e63a685f8adc3198435c56df8cc21aeab6ec74d0bf24f7e9e493deadb71cb43938ee0adb32c941aa8ad2adaf04442314451a8ce13a20adc15b08a15b56595835515ad5ade39896b6ac030d3cb00834aa8e7132c28153818e8e121c9c09472814b063c0cb80a524ed5b4e2d2841b07e55b4626d87069edb055c9f048d98a420a52087cf6d021e)) (q (ReplayFast.packedGroup 6 0x168a2b2c0992a2909fe678827f1b0e36f4199876884ff09fc01f804519e208dc6a6427f9b7a0dc41b6950d1bf20e7468f80fd054609fc05382370b4509fe1fe8cf1011e60020f7c541071a0db41b881ef1b0e54346fc83fd04fe33c401f88d7011e204c40e87ad1a3e159415e8dbc8acb164c68481f11b3653acaa441f18fbe06ec31380fd0f661d9c0f895ba84ff08dc6de97c71a9907be68f827f11ae326c0f78d9a84ff347c2ca8541073a0e346848cf10a26366c31380fd0556326c95a83fd080e34f4704827f11524aec6de427f83761f7c42387b304fe0a0469893a70ace159419d93f710a650126aec0432a6134f615580fd0c4e16542a0838d1a120ff42038df91c32026425383f5083237a42b38d5d066636f2689c23b1a9907be2ca8541073a0e3468481bb29d6144c68f8e09007e023446b80ff0c4a204c3b392910f6607bcafb44f789ee50ea671c63d0529325629085ce983b119caf8846297fb189407f8d66978303fcab782b90a2255ea072c0e502f203aa5d3c7451012202c45c88a12eca1a925d2c18f06992e7e26283df168b140c5a284a285171b541454b598da24cda445c73f2d9d09362ec81e1111609325aad3bd27192d263ae95c0965f4c14a1c416f82ae137c97d823f02dd2a96a3182e891175b2417247358e5a1cd439395ef24f91f8e19187cf8d0e1afa3bac9c5138600ba372c10704fd18be2d083f889071cac2414599838a0704121459786aa30721bbc1c92f0e456c153901886eb00f40eb94d901550d862a585cf06bf149c28f858485f714b4292858485bb14cc29285ce85b714c429185ce848f14741e641eb838a5d52081c68705f5022e6d98375052e040c69e836d06e2022c6c1950d046a08cc6e68ddd19c6101496a952f0f7a1e54c058d1281170dd414b81031a7a34241b6836f01160ccc6c894e90a26374401e81eb1bc233246d08d13040e55340e741eb8206022c1998d910a2634f401e836f06da53a46e888b30f7a1eacab98d128117040c69e836d06de0ddc6c894e90a26374401e808b1992165c6898de10f7a1eacab9408b86de0db41bb8d9129d237441c981031a7a144c01e952f06ea0a5c68481bb192a0d846d08207039e1ed43de87bb25221e54400821b0442092412385990c5e07ac16e82db0eea022c07d82950c7237841af80ab06b61b940cf888a8c5f040c69e8d091b42081c1b6836f16910dde1ba8297020634f468483770c5e368410382d703a2143c5e0462f86ee040c69e8597007a168a2cbc375052e040c69e81d71166150ca958de11bba1844359858a86ef0dd414b8d090f6a4a443ef859706ee1464140827d001e078410d43778f6a0ddc2cbd29102063e1c2d143778f6a1f7c1ba82971a1214642cb85990b2a09f416f836b06da2d546ee8c9506c20ddc30b8b5886ef1d34a294375820634f4684836d06de0dc41ba83771b660a845cf437786ea040c69e862f19c600f4a9183768c5f08cc5d3437786ea040c69e8d0906de0ddc6f0862f1b42081c16b8b328c5f549c3598dd886ef0dd468980fd020634f495588ba86eb040c69e836d06de3644a8b94e91ba2231c689427b83d61d9a081cba51b222cbc64a8d0906da0d841b7836b154a368416b823b19c608f411895351b6637746c18bfd053253741ba83770492091c3e787e304f609f408181010c5e18ac4454aa5974a364468980fd154a0a5c1638de10c4e49e255dcd0906da0dbc53b81e1157549e65d28d91047a08c411d95351bba360c93c8ce2954b344c5d28d9106da06340c9823b2a6a36cc0b482a315492cbe597980729763642c03c36d031a064c1b8823b2a6a601a597cb2f174a3644a9ac231174f54d46d94ba58a2608f46ee98091b652cbe6d0836d06de0dc41b58ba5174e0c24597580d8832586ac05c03b016160261b6836f29d2554c6e88de12cda344ac03c169151d58ee20c83f6aaef122c3a3830d03c25874abb88b502ee58eabf0c6612fc160162ca85bcb00706f40468766b003046c3d397ff8f2202c2b87c1bb2e1d5ff63128448aed71554a7353dd809e02fa6d7cdaf24d54bbe9ee86f290c75dac97796e890a7218c42957fb8cc6195c29d57f986e217bc39c41a7834e02ec0b757b5808e5ed2bfbc09d07ed5fd60979310afe7207c1dd57f184661f9abf7c5530b9d570619195c0afdb5f6c29d83f1097d1f86a4d80410fc15fae0b086db06994d76196935c870323444078380afd315bc6b157e799a21a7abe6c3990aa65f32bf2c32d04dd5f8e1958144afc31d4419586baafbf179cb3c5763aec614eabeec1910981502e0b0940aafb71b4c36b853aafb3112c63b57d78a8e1bb415d96faa62f151498b57d5a9fe0ef29d8c54527615f4e2b686890a755f461299616800713c42768002af9f5e9c419886f099d217e3df885eaf9b168429d57cb889631aabe4c23d047e334abe3c2bb298d5f1601e88b2af8713c427680910b360fbabe0c00f01555e86bd697a109995efe3ac976caf7b012cb9e57b389ba0fe2411d7b30f69000e411881f1062204c1f48003074d5e9e27884ed2f4d4ec61d493b12f77189427684ef0885133627684eb09995ee6bd297b790a21efc45d57b38c4a13b427797b2af6b026401757b3908e110abd8c4ed09de1894bd883aa899b1ba426657b1a762110abd7c23b1abd5eb627884ed0b26) (q (ReplayFast.packedGroup 6 0x10148a780fb083a361c077843481f700442058fd9081a4554202914f1b0645342b3805b1b22104c07d91010b5a028cab595f1092a5b648a8915308d655741e140fb881600448ab861b08160044206915522ae3f6401d8d83229a3644209808d080a453c20d81df042a097c07d805b0ace0e3c0dd876b0eda0efc6ca8d971d29365607b858b047209ba07dc41b0116365407d96d9094e366407b843b0b1609bc28397692efe114a6ccd6d901f6104c02d85670116365474a8d99087613ec28391532efe0f4c22983bf08d2366ebd488249b333a54209805b0ace00ec06f80ab0f1e207c1df8d9787a6454a6c8c0110816360c8a6805b1fb200ec202914f253e440404691531b0e10d406f80f71d2a0f4c03e87870f2202aa6c3c0110816186c8ab4d838022102c8ab808b1b2a10348aa8405229e1064abf801d00da0fd4257819d0a1253ca689c09d083a0fd264dc4ad2e752e8e30d858a80230044689933117463f8c7d2854f1fc20f4c64d82091f6e347e2b8927a9a273f8ca5a8e50993700f4a858f0a974700442028fdd1fb60f0694584192502004c00a9505079500462028011002a0f04940854f22c64a2c8b643c199364cc45d1845520ba417c1e08e6b296a418a64dcd1317461154008801519364a0c8bb4d139746115422d8011230645ec1e08ea5179f007400a92bc9747004400a840d174646245e3c55925012e8e2068ba280231034008845508b246245d1cd4d26624182008cba30a4e10140089169178e45746899298978f2f1c008840d22ea45cc22d917b174610148b485a90b4a365c6cc851f0a4e01641e9933120ba52348bb954f227500460089331081a45f482f845b1936460a008cbc71746147c2938405081a0044940801307822f3c1e5841922d6116c8b843c181fe00ec02c83d308d6360c28b83c12aea209a5e7d16108b6459a008cbc701fe2e8c01d84050c4a2f3c68f93310021360e07f803b08d6359e223957510a1004682d90590b5a41340de808d0021347e28f852726624a0482d8d13802633c620c83ca80230e4c02c846b002221442234bc7881a2e8c28f8bc708aa116ca728e9b00ba4a025e3d4e51d3d2e8e2068cf11a2653945d18e9f08aa3a6a5d1d3311a262f1c22a9173081a10148b483f7083245741e9805907f2135422d917b0a7e2e8c8bb82bf1ea6037c30d843a978f10342028d1319e245ac8ba83f907ee11645e3844f082610648be91611a3e41846a6c2bf117634c63de87ab022d347e02c83d3072a0704028853b0ac20efc41387ad03ba0a5c08b4d1399e2101420680ff1a3e45ac1fc83f729ca125420984191d3e45848be805907a611ac6894d1f88b64cc4678928100ba347c2028d31118e45c4b1d91669a63416cb1d90589a3f03fc20280591a62326c82d8d1f20bd34c602c91712306347e1fc83f708d60f4c24a84131a275f542224cf18ab2153c8c6854f081a33c468984552309344e2a7917697472e8c82e4cf18a9e15748318c9b81fe2f3e15f9556978f45c4af8918897474184af8905a95b315342a7915a959b0aa415d82bf1fad2b2e56582a70572452a565d00d05423f9a55dc6872edd2a3e9ed80e4930b0a0c9b7427b8ce6122435242398eba4d720f7d3470cd907b66de81ef011606340c981ed0472116c0b64239930a09ec11c872f06da1ca40c6837106d62a345538a8f0a161c3455985af0b96068c3a7968d0bb24f12547c1ef0116116c0f6498583da347c15c82a31a9a554c6cd427b83da07bc045845b04720db40c6819306d605b4120d4cf15b25b2c56641ed9a3e08e41b6836f06e2388c15e8a8f1a9a01042a3827b03ae1ed43dd87bf1132090470f86eb25762f3c4c28bc717463824a758d9b01fa189c19981ec8483347c71182bd04f608fc120427b951e353468f8e23057a07bc045872f0e521b7c385827b08aa3822547ce230e5e1ca4b288d1f057a08ec120c23906da06340c9836b29a907b60f68d868473347c12082391b3653ac5478d4d2aa61182547c2391b3653ac70482411c3236f407f82971a1206640cd818d0326010408d87a90f561eec45797d71c4633246d48207293509066de8c9b1c4608e46cd94eb1c120a5c0cc818d0482387c3758d1f151e09ee312827a8483326c55d82391b3653ac7048e23052e347c1208d4d008255344594abb9936388c11c8d9b29d638240cc818d19e2347c01d95730f521eec4598a8f9a9a0b040a1427b8a8e0104a64865084732aec6a68dbd1a1206ec397836d0e5206340c9836f06e2347c07e8d131c3205b45478d872a1a08e411b8df91c3e1c346788391011e1bbc01d8d3d15962a8413d878e951f0db41b88333151d344e55d8d4d047606340c9816919362aec6a6823d1c4636f4684872f0e520dbc1b88e1f0e121bac5458acb03c22a8255dc2710392344c0c68dbd1a62361c199836d03260dc40b68a8f95762a3a698cd31007a08cc6784d3186e20db4a868df9046a34c470f4d3d811e100c0584d31839236f413882972a6e3864689c2d1193707bc22d808a84ff037c13741ef83de387c11e827e90a7152c3b4c60f0b9d09fe6a687691b36152468f80fd04fd1da6a758769073a118a3b4c5490c8a347c70a827faade36f20f7c39d06da0dbc0f78e2304fe366caa985130c723534205828f052e531a13fc27f1a2609fc053839d0392) (ReplayFast.packedGroup 6 0x6560ca8738939b1524b1e42f98d0e0be24e4c03f2b1e0e9a4e2d2931026557a4e0c15506910c5e1b38363062d26a60dc85430b2651e40eb49418a924c92011c02301ee4d1c01148e185760ae481a4441a47e110490184051ee11dd633684628a730e541cd845e8a5754c41d2444187fa102c7c243e58b260ff42dc40238a460e542958397004649ec7ab438b85060be417b872b1749008e1c585230a56008c29c83e524f62504879820b04121104851402380460f9677485230a5649ea011c02307160f9418e87750a4614ac93d91b28eeb2504291852b041a49ec85143e5928208f411888e107ca11061ca839b23660b1c23143e5872a0e641059127247a496c87996f321264e3c40982452c41008e1c58023072a14ac762894107ca4674105921321c6238410143e58a460e54295832b0b12484a1c5c395134a0e2c84483e5072a238490943e5872a25d429a802d0522454c153901087170e2c4d2877513c90e2e4d2838b12ea0f944d48441054223848f449a9934a0e2c1f28e6b041a082447091b305d643ca470c5230a56161c2c4826528151106291852b1cd608248bf90c70b0e09949c743e58a6a00b414883e51282082429c90c687cb25d415082a720090e2e4ba8535005a39d41c5829107c90e2e73a89c51d5215244e0897507160f9674e82a71cbd0e2e1cb839b287e279c1cc8ed91dc63b3c4708535005a0e2c17582931cfe0cc402d89a908820ea4409881f0ece0f94ac249c592ea0acc72f49c18072011473a49a58a46006c0ee495d856a374249fc54924d524363a896de8eeb0e541cc9089212e0ffc1fe90a51e3913f611c810e885b0c040a242db8e561c22087c90d253225741b48397021e1dd44e4842d13b2176449f89d50e960e6416d89e12c7e27444e284c51382273427e887709d603442139279134a1b24443930513ba1cb4b3e477585b627840878775134a49e627392788eeb4a644ae839905b62784b1f89d1127e275401680230052006c3ba84c5107d49e60aa81a6927f043c16d8bc513c1043e94c826f0046006c01680290eea0b6c4f0810f09ce2432087c93f0c2e043a49fc2db13c21d4c014801b017e172c273870d0da226949ed89d505b6278427383992c7e274494c895d098a20fc4e4928b11e706440c5816c9087068407342db90860b6c4ea890d0986131c93c4843a556243494c895d277a13744e289d10b66276449f88f3085a272442193a0927f4aac48693bd138a16cc4ec84dd13a20b6c4ea8741253225740d0850310ee20f4a1c89c9251606440c5816905b6275494c895d0e8206844e080c5014e038c03c893ea77b4aac2d782db13aa1d0494c895d021e029c9de924311e54ef605d890ca557271495593a185b62754b3089cd13814aae16d89d509961d049558395073621e445696730de1490e0629231834251ac28142db921a138c4e2890d0dbe4f344ec82db0b66043c053890d277a2744264929912ba0e6492183df139210a421589d911e6270439f94a724624e82955c39907361b1c955540b8d0e4e3cbb7529984c64a62087c3950732043c4e24acd959a2b2a4f4c2f3040526a61cc839b1352502c4f445fd8b5e17f2a02d7212e2a1bbcb7c438983520e2294cc26125314f6e014801b017e4f363af93c2a60b0e5c98253c58c2e043a94cc265253148c61ca839724620f4490d5279a4f227424e6c39b091612144ee979b13994ef626c9278a667122c999535d872e0e6c99bc12f08f94a6649f9299139223cc9a3933726ba27644f0873f072a0e6416d89c50b663b2c76f947707fe4e86452879f01c94d769ae88f2a66f23cc99b935d80f2270246dc75511b54cde4ec92991392175c0639336a68f008c00d8086a66f4cdc4ea87f912194cde0d0874b27654c16337867328aa273294cc5f125314aae4d286c52816274294cc3970732036c213528b872e0e642f38426a4f3055ca1e471181b61c428bec1a502d9040e1418102a2ef0c94a1451758b665cba8b9c1a528e13c8eb088f22a2db04bca56516ba016420415f91f8a2d345a415d8acaa2d345a47da82a51f4945a615182bd20cd458e38186fd0e71458620c956c9a8b1de46a2515d85fa45562bb86911ac50f661ec940ca2a30c849c1513b8cea55da830c3212c55417e717840b19f1416e2628b3e9c07102c1ff8e02a09b15dc3428d6286ef5e1c1bb4fe18aa61ada7eec59d0b3e1ce2735c5492a21388e81a8faf05523f8270fcb6716b60d545ce4e198d0e522270acae515ab5a4c56a4e098a3e54926d9c1331b651f8e39887270d7d1976b80966b2119195632a865d0a751d763ae87e29bf31d5cab04de98a320a026f0c4e9094e118a0adc15b09d102b604780ac9bbb3ec415190629bb3189c1404ced866633b41104835aa0e20d44604dd18a9254726e6c7052fdd36f63a887090e564f326d9c68508fd36a6111825e97870c345e14da18342596a6ccc12d2c5d365e9d081169b2b1a44b2b437786ee42426c8c22b0db20d426c1c0571b05361e118825e9b07082c0404ad9803a005404344338832579a07dc43304da10c2008c40b002210348aa8405229e455c7ec80fb218615c430d85870a3e154456c905711761ed494888471b060fe4af884952db25ff48a84d83880a102c008914f003a028c1009101048a57da3b5c5a9095a0fe207dc0110816))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac4aa49f58b66257a4f9c1c70a4a14b48a391490c2216124f6c1c7038627b48a8895693db08e44f6893112d227cc186826b05f646524f6c32712aa27b4135896693db27b44ac827313e6071c2fa82fb228d27ce4f68959038e07044f989f512aa09ac11c832105f6255c139906305723f8a4fac32713e7071c0e089f3059225524f9c9ed12b20d5c47f838912d527be165895493db071c0e289c111fd27ae0e381c11596420a4f3d0e12106082475f435182c20d424eec1c7038a4e1a4ecc5eb04bd26f63a49482936f1d6cad49792936304bc0d7832d028526b632592ee902b2054a3f49a78be25a2a302c6050c2618ca06ac04301a92696341857c9327010c07f80d59cf20ea2068c0d501b203440cb818b0322264c988499b97c6237c5e849958096021a4c9c087008e05a24c7c74319ba0df206ac19701aa1084baf49878e9e520a4c0c0bf008e523a369c0870096011c9e244f986b22c1a06ac6d3085203542f380d901a213e49fa8087002e012c3cd858d0d561bd23cdc4e92b611b4e06a85e70eb20364068819b032e062c27c86d30e721aac3408141010e005c02595a08da7186c39596f709f2066c3ac85e70c36035406c80d1032e062c30b86d30c661b742d581412b46021c02382428da71cac35b44c1927623bc03c89a686f7159cb87415b92a623ec03c89ee81ab006c4c080d50e561b5c3699267064a036c2f3875901b207f435b97fb084215f206ac01b083a26044c385e70eb2036c19280d9065a0cac18080d101aa066c0cb818b0322030427c84bf09824c6c39c81730d5610a40ad802f08aa050403980490c2e006c2af97791b2209043cd837b0342067c571437b86f603a23cdca2d1442288c51c8a35269e28a21bdc79b026e1fac405837b14f22a4456f8aa700522af24c3c1910d9e136c25f4351838e071436d835093030344b5a897b838207144bcc617048525d63a68e5a92e3152c2e74949a39e0f4475d492f8a8a0ea2495c32d071106ce3a881b2923f176459785f892231d44b7048c590ce504446948158f3a219a280c7410a011dd6237817d275d1bd636893748a7348647ba8403240d14d6b068f8d241610147bc4523a3be478c8e883fb23e113f618592ea88cb0c34b5d439789ce11921cac84711525bea087c7452e7d00b614182c880475afc43c401b8036008a014c3052cf5006e29c935d00525a5c4f6802d072a0e5c27e89eb1e3a260411c810f0036231427384dd26f2266c50d8a17141e19145d28e7f1d8a26941e782a720ed13f6014935d13da00b41ca84851e3a13f426188df1222231437a4399879e48ca014c4e300370e54014801b2a2900b61cc802d021e0e54014801b04d202fa1ccc4e3005a043c11c89ec805b0e64016891f0a6a148c2738774805b279c502839912f60e542618535005a24ac4978291132a20541a989b128da247a497c3251c3124ae502897b098628241ac8815132a247c462c16722ed205618193648733279c5028f1d140e252418a9566872b0e641ca869526ba13ec4f64395872a20544629379058e24ac492c1a502d224660c78142918b3c7440ac9a507291bd64ba8303131d14c6218843b01a2109a1cdc493102a0e921ccc39b26ba28141ca89f5047a0e621cdc4e31cea4d7448f4395872a23141cc85230a620e6c2e7870526f10e6e46283950c2e0e621cac92f118a1bd41ca839b13ea121c4fc8dd104e24dbc4c9891909d23c740d2897904e64e5c4d6491989ba24621ccc395072e0e6c4b88925073210144c38f6e92e30e5c1cd89711d9e0ffc7c8846b1efd261e2358f6a87330e541cb839907363a72492c40b07fa24924b8c395072e0e6c907846b23fd24be73a88c4924b0e5c1cc839b1ef611ac7c148c5a6ba2312482c3270591231648f86f50986139c2718a09140a27b478e897b118a043c5a4899504e626c40aa81a902d123161ac94188deb4d7437a891f09c627b427383950736118c50486451e3a25ec26e8a03034a08e48bb810f132a0d645d246f5925e1bd448c84e713f91bd673a892f0dea23144928905090e24aa462ce75125e1bd436f89b726f227e433389d912f11bd626186f5124a121c49582392832043a37ac4c3034a13744fa89f326f205a43a086c50c8a055437a89ad28b22312497ce7513ba24bc76c89b70a6a148c4b88a1f034a4de40b4866d031e05540a18ee3137925c676c8e7513ba24bc78e89d9130e069411c8169021e05541aa897093b33c7429a802d13b20a440d29176942f285c50d8f1d13020d6427e4f1d8cce4de24dbc5350a461a542438a1b034a05a49bc818f02aa19b40a189b71dc70c9c1aa810e9db339d44ee84e7125f0e541cd8925090e24ac4828dd1125d3b3e1cb839907363b3a73ac4e309c239d2767d23b08d6489273ac92f12322774482892b09122442482c395073608e40878359120a199c2314e5f864e4ce24eece5f1cea0ffc73f49d993b20ae44ee4ba586062e92762c39707363ffc23590029d3b480423591fa9cff0e541cb839b239211ac8e24e75872e0e6c7ae846b1ec1397e1cb83990736475423591dc9ba3197c2314775872a0e6c3ba4ba5898639644f288cb0fd6509c50289e789c6247a4f2c6c50e861bd24f0c08f0b3608824eec39707364174235905893b30e5c1cd8fdf08d63f6a4eac8a9000a56e24e8c20d1ba1) (ReplayFast.packedGroup 6 0x219650780eb0382070c5ec80a70c365004b7c88e683d707a40f58865123a28641aa89b4923b219448e896989862414afc8921098a132c3b48a12924327ec1aa89aa923b21940e081c5123a09b44bc88fb8e9e068c07580a711f60d545d088ee91f703ac5d088fa923b2414075824504de2414afc81c10a4a14cc0e2891b8176280a47cc95306aa24ea432c9052bf207042928533038a277c4e987410dee092412186c304da173a361c0eb048a185c13741eb83d224140f589df1216268c4e986c30def132c4e146c3920a277c3a086c701d609140e081c50492090c2d7949d119e200c9fb89cf02ae13740d3826f0c2247ba124c0eb014e02ec92188f083d707a40f589bf125a2864a0c93d7100a254c2618249014e05c2124c74f09d603ac1b481c7038607141be91a71e523cc479e81e104920cec4d08969110d0df63a780eb0176500447d41eb83d21d0c0f58807115a1b0c1be80a70dee02ec43285db81d6176c4da48698382070c5f348658986131c26589f10ed3055c8be437d8e8607ac40388ad0d860df437bc923099624521bec74303d6201c45686c3098605c20f5c1c703860df49eb830103d62532361c74303d203ac0e081c50d861bdc2d78243014e50644da89230176176a361c6c7283226d22edcca111f112960e08525038614b40e289fd05ba090c07885872df112860e081c3038a283cb5a96f90c22090a1a8c1c10386071412186112df2250a0f4c1c7038a0d240aa892d038e07141a48155143e241407588fd120e0784485830903d2071c0e2834b06920554482890b0e8612941a88921143e241c0c7818702961c8c361872b1596128421e85db070620243f5947b08fe24722edc19f01ea2392252c0eb10ca21a43ec880f1b564bac1c1891b1246067c21588e483d3006c48281c7038a0d240aa898f11fa287c48380eb06a207840a5834b0d860cc429b81c10a4a14cc29682432ec6071c0e081c3038a07a45a48f1283d3242c1ac80eb1242071c0e181c50ed22e9401e8ccd217643140468f870a1e176c0f48375094a234c3ee8868999b00f40e181c52692023c66690b91af20ffca774acb959624825d2c1c103860714820934920911da666692910f6a1f443ca85250a66070c5d28d790ed243925d2c1c1038607148209049174a411a666c52500324a025d2c3ff007e537a5a4cf271e4a3cac2cd8091199a3bf2503c6312a7a07a24c7c0eb1692263c0f08a069693071c0e2834902aa287c483498f8386070482281c72182281c4c78b2f854e3eea503c1c7038a281a4c7c90506a2071c0e2834b0d860d240aa81c1030e1c8c485890112420c24565898f0c8a0b42565c4c3098e142c491490584d22412548c2732181287e0e381c3038a0d2c1a4872b2c99282607580c50382071412185af265a282450f8a4d9436241a50fc1a91499282650d899693d716bc0538242920b09ac29b85250472241450d82fb0cda287c4a98951126a192c50489ea943f149429b866d038e07048cd8a0591d603ac4c18a05041d286e0e381c322a1285e0e081c3038a42dc104904e941f008400c80869413071c0e283571276281e4e088fc940b1f544b64a038b9e090a4fec1c10a4a14cc0e285cf13f35ad412141eb86124e0c4cc40eb81d6098c0f549efac1246ca4b3c2c913dd24160e381c112090ca60e381c10652259a4fac31d038e070c9c149ef926a0c244b649ed825e5d7a4eec32b13b525ae32f86bc8b333ecc14e906483d7166407581eb086e099407549698cde0bfa4b3c66705952596063948292c7114c230496183465cba4afc0c71379256e0cf96e892b34fd412f4955862a25d22ccc0eb04ca1662468c079137916664688598926307040e188ffae22391a468c5250a66236c2e7459984c61664b5a84e3035605b40c888d091d30d54ba641eb81b617c40f548d183d61c9c9e148c98e4a4daa075c0eb11fd222e2e5824304da5ad2075c88b1192259407584c32799232607584c31116257c26584c512d6258c3a985cb0d9e1c32075ca0312b2222c4f6895b04da23a40cf8bcd12ca232405389ed12b6067c3a7850310fa04dc44581c10386237c07589310602186c86848c9911627b44ad85990b5e172c4b583550d8e507a445c1c70382232444589dd12b223fc468896112ce0b444aa496791a227b44ad835312ce13949b2896492cf071c0e091f320fa0aa48a248d1838e07044684961911623fc4b087f912c9258644588ff12be130c4b389ed12b6068c26289630d9e055c9ec8875034e25844b488e9090e218a4d6c6cf0e15222e47f88c9038e070444588d1860227bc4f689fd12b5222e4fa880b1142201c456896712d623444aa89ed12b6280c4ac83550e9a257c2d9888b135a132c4b4948512c927d64b589ed12b6280c4ac83551cce259a468c8c9038e070416848c993da256c4fc896b11920d5447f8a0312b123264b389f9119225ac32289ed12b61d3447f8a0312b227d436386f311a2203c7338957838e070418082c8919314dc292866d11922594a4288fe919327b44ad896b12aa0d6432281a311fe280c4ac86c71192201c45693530996257a464c9ed12b60d640e381c311920c04181938312ad280e0e381c5138127f6187893093f327e44f6826e93f327e40e081c30a5a24c407b92fd2df127e64f6895b038e07149c3895906a6)) (q (ReplayFast.packedGroup 6 0x7140ad80eb0382172c12180a728410cd6135812285cb056c0e381c5270e1d1c46d89b482470ca409182e381d6071c0e2815b270e23bc4dc893b143626243ea82391375048e0ad824b06521d5cb9c83290672048c4a782e314362672171c0eb038e07040e1827303c2410c15c8fb682470ca40ad824b07120ce407581c70382070c296812311ce286c476827303c2410c15d90cd24fa4322091c0eb0496056c19481a90eae05bc19c8123143609364cb89910ef61fe44cc4123803603ac06285370a5a1494299976302b6092c1c4830104e6093417181231296250c3bd82198ff22532091c27301d60da40e381c1036e070c0e281e125ee359485a9043218a1f5c3ed8219042e0cd40e681cb07221fac0c282e50246048433e86790f5d0b8e07580c502b6092c1c4830102ee0cec0f092f72d920b8a19dc23912a1093607585d906d21d1433a824d06a20cec44781770fe257b21a8c0eb09da1f544a5424d81d61b2419b824d12950cee33a874501d603142ec8369038e223c44387f10fba1e8444d92b11286529c00880e6867303ac4758983065224d450d896d0faa08e4107427f91b6056a125c0eb048a092c252827f04dd092e0ad8bc504950ca607582e1848a09ba13fc15b284a092e491824b094a249a125c27f0bb6092a13fc91510ca092c13480eb0bb216bcb9784c3047e1d2c26288e5141223f2125c90b094a09fc12584a1038e07140ad938701d60da40e0892309d61d3c17082430b5e2424493833706a6176448094530cde19d4bf0892885c303d412581c7038a056c9c3890906a6240407584a5124e176449180a704fe239411f83512b9213f4261971b12510b66406879f284109fe16c827f04d6242a13fc2d9149a1dbc075824504fd0b660e2815b0496071c9c38909120e0d4c4fa890084970df448381c7038a056c9c389091246219427584a102b603ac1b481c70382070c0e288e921820ce413982e10bb2092c19493d7101a061416c90cf1116070c4c1832b05f64372194c15b094a275c93a898285c3071c0e188e9218209cc250833b067203ac491886509d60da42fe88f904a21f6c17081850e8e0ca416c826b219e27744b942e18fb61f640c282e10e4123e607580c50edd1bde4e1826911e917f649181c1004e071400c86f702b616bc2fe48e981d6078447e4865834606843b7c90b04d22392194c74f0e8e1d2c4eb8a1d0652260a1bec37d124517f62e585fc8d87224c3b745fd83461b0c075437d9436056c07582450382071447e85fd06fa09ba41fc12d05fd17f650d80eb04da17f42d7890b03461b0e49385d92db917f613681c10a4a070c29681c5048603c4b7c8abb0b091286250826b11fa248c25081c7038a056c9c380eb04d220fc4dc88ef0bb21d2c997930b113617f4361483f82b603ac0e381c3038a08e493a8a1b140a241c0f0827321691b0e25085db84d207040e289f88943242c0e2815b0382222c25085db11fa0d4c48081c1004e071400c89270d8616bc37bd51504851b0e07585d91246068c770830913ea241a2edc1c50382413c0e390ff038642dc07582450a4a14b4252826f11fa285c1038e8722124444078858524fa3cc434a9113007a130615494cc894b07140e0888b02b512860e381c502b64e1c484437d8b9627e21a8c80b114220343cf80eb038207142fc89eb284107ae27784ed140107a607b96f882b707ac0f4890501d6056c1a8893d12a6252c47c89430e8623f448d88e7033e5074202940086a307a40ad81eb120a03ac12284a504de0d441be89df139e13241ef89c7121603ac122826f0382071421489d30e8212821bec1e9094a03ac122890504de0d440ad81eb0bb6130450983df13fe10a41be44c181d6071c0e0874306b20d544b788ef018a0b2418084c12905176e25280eb048a241413781c1038626821a8c90501d627ec4d589c3124223d43a188e928022034053879f06a201cc43344a584da1292250c6c30492090a217c15709ba4f820adc1e901d607040e286f7094a185c0ad8953127609b412188e7014e32820adc4a50c36185c37b81eb038214940e181c500320df42178a0f2502090c25097212d6a27ec0ad83fd09b21004763437d83d2185c0e081c504da090c05396b50bb628641be8969107d176e05380eb0e86176c41f89690996500447a483f91f6506237bc9050382009c0e28019127a277c25286170942090ca8a89d30e821bdc12444a5920a03ac12281c10a4a14cc0e2826f0b9e03d412144a18382009c0e181c5003210bc50786170c36090ca8a84d9280907ae0f4890501d609140e081c303d6128449e89df1216268c48d826f141e25ec11f84a509b2186ca0244a5938603ac4e784c9085220fc4e344a189422414afc891b01d60914013853304de129421483f6894b283c30d8edd09820d540ad44a1925a1d0c250893b1212129400d890501d6091429b81c10a4a14cc0e1852d04de283c432976321ae41e41048eb2925b241407582450382070c4a9892d123609bc4d0ca0f0c365be248dc1c10a4a14cc0e280bb04da280a250c4a1094b07042928533038a09b448d826d094a23f24c7c26d123b1494296858689432414075824504de247425088fc923b006c50786c70e8614dc0e085250a66070c29688652ec6435c83c8eb30412252c47389432e9a1324406880327ed) (q (ReplayFast.packedGroup 6 0x5e44d0894a835300ac09181c1038626844a241a7838200ac1368123038626844a141798496056c1ef84e70246478c29280192502477a015c2190352093c125815b01d60da40e381c1038607140f580bb034e090cb1f85af005624f44a78939129617643a68d95049a13b4364894705c62542015c15b049606a40d3963f017607ac06f824f024603ac29b81c7005607040e181c503c642dc86090451e52085c01e80ab0f1e1f7c0bc8d9508a6436459786e482f306a40f1824b017607040e282430b5e07ac10c80eb131626744c8874d2e9205e413f41e3849606a40d380bb03d6048c0e085250032078c78b81e913224a04b8941e98382048c0d4824b0176070c12682fb03d1078e07581e3049606a405d81c1038a090c2d7815b034e58fc0f5821901be093c0918537038e00ac0db81c3040e09cc6ca824d08a60bec4f991e522223d941c98107042e00f4a90427381d6262c4ce85d927f90936125815b038e070c34382ff09ce469a0f5c24f01d6093410b81a901be048c125815b038e07040e1852d017607ac0f090c1208a3ca413983750a8e437497e90e083d7092c0d480bb0382071412185af05aa086409180eb127a253c2ec93fd060607aa126c2190352093c091824b02b603ac1b481c70386071485b90ff1b02078416f82d7127a253c73381a70bb21d34402963f110e1b244a5421984d206a60d4815b04960ca41c4824f024603ac0e381c3129e0c9c4c1821905ca267210cca1b065106a61948a1b02b6092c19480eb05f206a43ab816f049e0934125815b06521d5c17c83352e7203ac0ad824b043224d43ea892b041d086612781230496056c07581c7038609cca2d90c10ffa078443f89432b86086219ac24b02b60ca40d4875702de0e24127812301d6071c0e1894b064e0784548897c85f3093c125815b06520e2409180eb038e070c4738327143623ac47682e583c22a42171c67328a5093e0e381c502b64e1c12788ef02460b8c13589a31276067c19c82f9026e26ec405831506fd0b8e0e281c702b64e1c17280a701d6093c47780c5024626e49ff82e285cb071c0e2815b270e093c477812301d6070412185af0b9626e42ec975305c70b8c4d1424f81d6071c0e2815b270e09b44dc8269134626ac091824b0a4a009c2998019049e26d4272842b07ee26bc940963f23be247c4d9424f838e07140ad938704d2268c12581232832130c9bf414b80223cfa091c1230496071c0e2815b270e09a413682e5049e069cb1f833504fe26e44eb8a1106a6260c4ab814b29fa28520a5c15b049602ec0a5427f849602ec07b815b034e58fc0e081c5048616bc13480eb0a4a070c00c85d9066e129413f84e5131e5c54498928108061024903433781d617642d781c703863b84180830f09410cd6127824b024602ec0ad81c1038a090c2d7826d01be071c9c380eb13561bdc4fb83530bb23b844ab897684ff3b844e989cf098a5cba0d3c01b02b6092c29b85250a6614b48d0976309be069a127c0eb024609a4136824f13ae176417284a502f2092c05d81c1038a090c2d781c7038609fc3a5932d131636540968abb05fe272c4ed866f090e585213fc12304d209fc4e9424f81d6068c19a85d9049d0cd61258123017609b40ad814b1429093e1bc817905ca092c09180bb02b607040e282430b5e071c9c380eb265a1fe40bc80eb0bf2226c985824f06f2068c0bd8369038e070c4da8999066e04b417f866f28a50b9612581230176056c0e081c5048616bc1368269038e4e1c075894f127624f42ec8353126a255c77081a3129a052e27281708247056c07581c70382071409182e50676052c19a819f06a6172c1218935014e508409b880b05920c0419583830e92254219ac14b066a24f2124c5e70496056c010852d09ce06940b68191079a109a0a5c33b066a056c0918753049603ac0e081c5029613f44c581e10b96090c97d89c3139e039c3fc89d281cf029c07580c50342131407382490f321c5498588d289fb048c125815b038e070c09682ff0b96139ca2244a5838e07040e183012706262c18282c912e5052e17281c703860d4c0a5830109434e0c0f5c301038e07044b3414b867603ac09181c1038a052c975880d0f3e5084053897882970b941a9833b01d6056c09181c1038a052c0f581e10b96090c053837da8420d460cf8799026e4c2c40588d30e2a0e0a0f5c0eb018a092c0ad899912da172c272971b131a23444cf414b82460b941a9833b0496056c013853306a206ac272842907ee58fc0f5814b02d90d460ad87530496172c97d81eb029e28320f5c1c7038636540f5819f01d603140ad8369038207142e58243014e0d444bf8781038e070c08f831d05ed0d4607580c50496056c1b481c703861394a2296810f010cee00d833505ca056c0918753049603ac29b85250a6614b4478835311d6172c97d976311ce0cec0f089f511d90cee47a81c70a4a070c00c833b0666432c86283fd2502430a19dc8f50a4a070c0e28019217642fc1fe928121710b96091826b038e07140ad938705ca26ec477812313460be6075815b0ea6092c0e381c5270e172c19c92fb13561e6409b89b3107a202c49d82f925d626d42149439135d0be60e381c306020c2417c898885cb071c0e2815b270e23bc19a89a3033e048c172893b062a0e0c406879f0673) (ReplayFast.packedGroup 6 0x44ba5c1c66116931d443844b2f8e561c8c35c4b1f82ce05940ce4acba3320afc7f44a918aaa5392526c6ff0c65287e09e813b0129287609e813b0339286e15b9082943319c435e8553067d0de61bc819c942f0b7c9644a1594221ef2509c3890971284601d8a0f8f561e549cc488d8a8e01044464a099fe211547fa4a078a86151c81f40ad807a02b249dc93b041d252e252894a93bb19d44ee4a058682090a501c2bf23d9280631e829093ff4fcc55d856d0b11182e305967893fb09ac19749fb9d020e0a1a8c35102b527e6047803b016255f408b49f7868e08ba49fc08f127d24ee49d848b09122fc24face23057e0a9c8c149f3898e2bc24f8c48517a911e623c8bee93d73adc1e891d693bf02841fc49dd83c20c349514351861207841a849db86de04b40ce40cf835a033c0ce463f959a18fc7d446d787e21b5cbee842693af0c7409f49d38c1e273e2a596da939b1354a3387250a15272e0d89766938f15247a740d381a6097a4e1c06b00ce06724dfc26303f9177e03185df048526ee08886432ab526e62a293a2936b220499e892e92730dc41b789391a1126ce15f970c935f0fdc1fa85a9097926ae34286be82bb05740ce46e596962ccc107830b166d13ce27986e489fb13cc27e45f989e617e2302c4f30c0909d62798274934713ccbc149a189e63f724cfc4f322e526762799162933313cc671499789e65fe24c8c4f32ba1263e279922c812b13cc04a498d89e65dfa319c4f30c6508162798204931713cc9e0441589e610524c4c4f32f15260e27995d492ff13ccaf7497d89e64cfa2c6c4f30b1925ee27995868c7b13cc31e497789e651c2085c4f3021525ce2798bf292df13cc99048d589e623524b6c4f326c125a627992d092cf13cc98d42e589e60b924abc4f32549254e27992e48e7313cc39c419d89e606724a7cedb1d821024721494d89e65dfcb0f494b867e1aea4a3c4f30dca0f2a471cb1f11c5251601e803b1f4d250e30d9770927f4b5401e94e2927b14a4290858692772f8c2438be0927330340f08bb6926b159c3d946318c620a02498c25304851616290858492131514484492d81fa14aa495d3ef04ca4df2494cc9908c5249e104926a923700dc10494fa850b00dc14293131235248620594a0923f0f54735491b806e015c1048080921700fc1d4490985564e4a483c46b11f253fc9d349058666281a480c6b3174523f60218d9691f7097c137452b808614aa47cc46b232123de01e94ca91eb151c15496fc91e3122c2438c5a91df1a545d148ed85565d72432c86515f123ae6ae92b491d327342a494151e9d239e0ef8aba91cb2e0c2638b7c91c72c1c2638afe8ffb01643fe48d185fa0bfc18e8292911f132c46f488b898a4caa434d5d71aa92196b528ada90c719fcb2a47fd88d603fc2478857103e211ca8047f18c4e14fc37585950ca222a43eed2910fbe33b23edc2b717f91f662a284070dd24b041d545e58fce0a52099c5e5026611f23d7c54d0d6656ba3d0c4cb28311e0634286ba8ef7069448c93e08edf01cc0a24769889611f2170c5f505c11cd60d881408def0f3c7be46f385be0502372c06d2bc11b4e39f864b06221bcca0d8e668d87478420091ee8d134f449884679a5420fe42d4870c8cab06949a281688c7f420c15590548bfb13743b445f9a9125bdc32f931b063e57122f2c47b28ae1a2414840018002003408c45db84ca54322b9c543103a205c3df88931af2601414b86df1c1114ee39f85b328c114ce26a850b0312519a296c4cb22e914962b8858689fb15ccbac401b80361952272c01b2d81129600d97fa8943006cbda446580365fb21c4c01b2fb50dfe00d97d286f3006c9ab436980365bd219fc01b2ef10cee00d978c8673006c933433780365022052c01b01490cd600d95ca8653006c96b40cd8036033218fc01b2bc9020e00d80828263006c09842fb80363e2a05cc01b0171035e00d80d685f3006c2f2422d803608b2172c01b2639052600d814885c7006c98142df803649da09ac01b026900be00d802e84ff006c29d427b8c7e12a4229427580364a942d597fa84e70104260424f8bea4b2a126c0f70281092e1048ec8849315049614219a17a3a3a10bc6850ce106560c9819480eb148403a41eb833e0e0a0f4c67508c9078e39b8734836f1d1413d41a98d9e5b420d3c1a310c506160cf975a82f3048413a415b818e4eda015c1b10055048e022893e82070c7c08141018a925c22073c09927b9038e340976081a7006c12280eb01a501de0d080e280eb14a4b41402bad6e598a013c1bd269900860ad824b09ce006c03a802b02b6092c0138429129a069c29b852d0a4a14cc3a985cb25f65d8c0e0826d024600840e1861b0da65be203ac01b0a6e14b4292853302b600ac3a9824b0b964becbb181c1038a090c053826b004e09b4091817900ea131403b941911e101de26281c1038a00ac0ad85cb048609ac091824b01d6071c0e19419049224f46ca80e703c2262a03ac24f0246056c01587530496172c97d826d04d607040e28243014e05e4364814f09d617d436f80eb06d206dc47a89c311c6250c06281a127ae2034402879f030a1fdc07092e7067e01dc03a88690202085c36185ba82f303ac4e788f70e9e5002013c1c10056056c2e5826d049614cc01383f72c7e048c0e181a70352)))) (q (q (ReplayFast.packedGroup 6 0x11ec23e85792c5d41a6343867095972b2c83452c1a0ba0a4a6d9c29102e636ca958c463094e119a955c4b508c14a2e9458adaa54b00eca9d52a3854e4502950c66121ae2e0a93ac6b10c6649d294cd219298e42a25abcb7916be0d545ab528b86b22be291dd23b079949e66198c2f098e30b293bca0505a131fe60d83571885307ea518c1f17d124fe8fa91e11eca24fc83f4c21986a30841aa8c7e952f17642eb8a9689f313e455552758dba11e2939c22300ea0a527f0c5c51fc118fe8b4863e89f313e456e5267a11641fa921d6d515cd48fe78381d6a4774cec27e50c5831e43128f8c46723e2118a916c2b91af1489628e939aa0bb042482e4c8b9916428a3e7c75b0f9d485e34386b6a42725b49f84aad95622ae45568ab502fe2aaa8bad17523652fc65f88bf397e61014205900e934326848ee520b97de0fca901cb372dce2d02900c46308ce3074253949ea3f75a8431c8f17821a042478b828ea3e312ac22951e397de0fe28efcdcd0e0a38222d2c5a50b52259c1af455b80924d049ea855b0d79433e86793ac9f6f1d5c7db51dd8cbe5fba5f7c5a517dd475e70497eea3ab262466e51a78b56169c23c51a38a3a54a2864c6b12191467626a8162a2eb467c1e791a2a2e7138c0b851638b9a1ae2783c0451e0d45768708970a2a31c64a0f51458ea21ae289ec4192a0a581289dc75b0d6d44be3a8870aa24f062c2134fe18b9a3f82890c82b2d8544262e285ef10562672877c34121c754cc14a50e18a4e147c2c350d984e6462a77dc03f1df53c1e01e80411e0d41060aa9040a1af1cac39186b6a1a355acbf5950ca19f4b6cac245858a521612865cec712cd3f863a88fe0992b14bc64a509988ce118c26a8452a117422c15c82a11fc5422e8a382a72011421e82b8fab054641d278fd5890f4514e678d85392e1a5ac4b574f1b9e363c7c84584031e313c7e1fd83ff1e3d3c6e78d908708124262864c6ab13421292863c46305a204442f28452a18b06240b4437585720dd2860c3d32a31234609688d08fe30a943f84d978332365a85fc543300914ee264853aa17b00fcac640758a5e01d236bc5e90dad42ee31c95b493af04b44eb47af85861eba794c6411e51171e2e385c1216f008413f496d83be25b285ac5790e71429e2d08c1c92c3175c4b04bc180822f0284ec691213916760d29216882b167420a4131acee04c2852c2b905763fea84bc1a526ee285a849c6272a7a30fa844c7e71931420ea748462a0f3118c23384dd08a541de5928ae306b22aca61bd077186e0c447ee8b80986f2d841898c36a0ef2cec7ee8bd29b2336446215065a58a16da82ec10d03390dee313837a957b2b9c1868abca0b35aa456e4ad395c6573c569504f95165b1453c5049abbe401483d82a72285411e39e864b0d3d24e649c8b72927f101449f4c0380420da4359937498032d7c5d581e118012eb66018c37175a44ec6135045a086390c1fe8e48a087102c1ff8edea083027c117410b88be042cad84ec79d8e119a813d6e709962ba227bc4f70e71400e1b489669d8b1b4476240cf9b3206b44e180cf04013fd63a9870c9fe3524434582b912913f8619f8dd10df21ce27efc0a107e93b163358ec49fbb0c3c18a820e81af038c32f96f70e561a0c06b8ec49fb71b447624fb78d9e1ce27c8c72d0e193e3677490f30412428a73ece7d041a082c8224e7d9cde081c73e4f8ba32a41fc1068eba9f0b41fc8ca820721b93e0e72a8fbb04123ea2656cd09195a082469c4f7fac2e45727bdcf59081a46f27b8c6910b190be6b4882f89edf077c0ff896d9a1225b217cd3f905f13dae27e8d6493530e444d44f61841243ba7afd1cf201247dc7aec909228d3d3e57989f315f13cc62628a829e57132c5424f29868a043414a4159869e0564500834a9e4f0b449cb829499c70a0c6714c0996d630245d84f1d988e3c746274efb80863bea346c68d0af93c9610390fc9e3b121c6254f1786da0672372cb4b0dc93c4e5448a75061629e2784c10b08c5092602c82488fb700d43ed4c0983c2302277ec2df02853b8e5b58c2706122aec604437b871e0dea770cb5f2dc62dca76dd1f51db33b647af4dab86da0d046d54ed59daa47e276cc40524e53b568e8900b121245225e1c1ff03fa1474a8446e58dca083c18a8bc29d9f312ca0c8c269d8f09ec2314ec58ea61c2274ec6330c7a0b42747d04d084d3a1e4fa837707aa3b5273fc1970316050a73cc97f24f939d63a286a49ccf02642134e5b8c6626342314e238e621c9c35d4e198ade5e2236ac36d0e72254c36a4dd1867e1ada6d5c19d1b2f04245004d958c6651926c8cbd70c9631026b2c4f3079935764e181fc840b25b41024ced9eea5b947234be1a0e22f847fc4ce3863a500a66ec96d040504ce0b98132999b1cac7f0859f0dab1b5413f44f789ee1a3413f4ca1a2b20a9c80b49f59c4627d4b3390a68def1bdc7ba4c8ba11a0f3c84a4c0d87fe426a5fecc8b24b52fceb51902697e33c1c78783fd1e111a3e27e83ca8d17405473083d1203917be347868b04fd17ae12280eb0bde17ac252962897df16a439c4be788b61af25f0c2a7227911e635586b10e71037603684788137026c06e4bc5a32a47dc34d91e8974b473c1e791d88d730cfc35c494992924762488cb830e5624424f4c57913d12e8688d912107f6) (ReplayFast.packedGroup 6 0x52f4a42815904720902125c23d047e020c125823501de03e48eb8053058645cc2a9802129ce0a9428493bc854b14e4575424b854a0c9c07c823501060a9411f917308ce135414b823d15d629ec24991df049623fa249c0ef01f20a9411e823508ce468c8428493086a098c18e81fe8927077c6848509085609bc12c819d17fe5c1463f42a581f20a9423384e31551092e44284932e1a092c8724c0dad1e2b9a152c0f908ce138c1528a7a93eb39ac80c42a581f203bc1548467192a468c04182a493430aec485cef7041243f2152c509047a0a949e74493981a4232152c261114e4f340f791bb255e0a9483142a9847a020c24980ef082a0aa2249ccad1a710aa607c93c5010608f415486ab0eb6124c69c89a089271aac3ad8cad13410aa607c93c50eb608d411e90d72c521adcbb689890d02431c9e290d701f21d6cb148989297a08d40ac89a30d2a08f411f93c909f60aa44fa92711216206442d8492a78b03bc1b0823d278a0a5c9e453c581f203bc041823d278a0e1c13091b723464f34b7c8a7aa79b229c0ff53c9a0fe5c348e753c581f2020c9d2c32f03624e92793d61703fa15d40338426996729ec99f96f89273237c59b468badf229ca07cc0ef010608d411e823f2346325421d80f90d16014c0109591277a5f346f0468b81de24e421d437586ea1a2a49ccc95234603e40418021046a08f411f84672f9a014c01093bc90eb0904b7c482ba40a3c9a077c8db01de20ac32f80831966119a077c82b086210ec131826901f203bc2e285cd00421d4432f8dd12fbe273c49e88750e5e1bf43678f0908ba27b422948758ea20c0443a89671312130c49c4e9da1aa08247574acf86a62b3a415c8db1056020c21d866b1d3920ae46d882aa213237c580482b9056020c21d8e9d84d203e4077832f2696276a415d64f08ce020c21d8703004208d411e80f910564424a58948f1d3a431a844d08925b94f06393857ca77b02940a0483f907e0cba9dbcb532e291a361e2868ca75b25b42724e97a476524474b8d17098132ce01085cd0b8a1c0c6e8833f0c16161c4ce856f19654e9e04581ed07aa33028ddd6f9255e42c2600d5c7237524e6684893911be30029d1d17107fe3d2a861c2b90576406282bce952186082482b53a18ada2672659c08b03da0f541e78cb29a73022c7358d38a2130dbc2e69108a1db08247444ed79dae0824876539b884e10d26d7c2451b5d0aa683a91410552474a1a2c19d068a4b029ccc1010a8e487a957c2a10576463294cc34b06921c8c0c3850aa3bf10ac874d2e504dd429e069826e9d033a0494c4c7fa6ae09ba612cc7f06b20d4c6125091a7325ba2794d79b255e0cba4b8c72512e13a0690c8f9b07fe4902076d51b01d92ea68488ecd041243a24b8c72b0e6213da0f7c29102520502076c1ff1aba3ca44b64083846a0574041855311b603b4a7381ef23be0c7472f80f7273609ba0f7c32504720cac5d480f704dd03b60ae88db0106154c11a979303de514418e80f704de539c9cd408382ba08d411e813b027a236c8d18971063a397c74080ed01053a069b1826f25ca10d24b8c15d046a08f44b880f708ce236c8d184d509c6118c039830115b209bc853939b274218fc21a92e503be2a9c5398ab514463a044ad53a1864a56941778c9925ca58929cdd357086925c60ae846709c608f41348261064208e49b08970a7334f242fd538f9f620af4858490b8202242a9c3d58521b94dfe32c86f909fa13920aec0f70875020e01082d108c65b5c03a94eb052a05740414bff8b42571a5d4c37104c20cbc358937892e3083c5398ab5151a2a8c3ea8a22882b10544b84b5d97522d740f08bfea6f31aac4d0536188c605cc31f535d8e561cc439984f693bf16844ef4f179e2e0a429abd2e516a61c429a9c0a3068608ba9a7c3ff081649129a6c28319c61cac1a55325841a42a291dcef72e2e487a789cabd1e253dae0c8819b1ed52af655e831506122b22329d23b003a007c329510f8d363e8263ec5950b26443a4b9cc7d091231ba14fc973056e0a7c7eb497392e6403296dc01f295d25ce14e914a8cab25cc99292da827f04fc32a42e385c61c22038c2df00e104fe05e80b705be04fa96dc97325b535f61e383c90a4e35f2973cf951c8e0f547ba51bb883a0672280d64723861bb48dd40238e82008c2804e6786864b9a049c0931ccd4d1eb5c8a28a67f4a2c554409d813a067299ecf631eb6474420691cc9fab0a9415e8fd4a65f1cac2be4a198c22170c50c466989ce119a23ac2652c2d114632c866904fd0b66231847508a107ae16c81eaa65b025405f52e18a864b840eb5325845609fa4f5c9eb23954bde0269340a0cb150483283a896ef4bdc5af8b3906222dda990c23b05a54c76225847324154c6e34d9594a627116ca2852e78b561b72037c06f25cd4c16270870e87171b041c553039aca109a3b0c1af0ec24bfa13ac12f28ae5e2410141c5838a09d25a6cb77169a0c1c59c52fd8ade359297bcfdd18620c4c5e852efa0de5c1c8cf52eb92fe09fa973d62b078e579c2bb82fc8d3b191434e52e58be2036c12f52dba85e09fa228c46308ce11cc22852d78e7213f434945a78b4e16ac4ab4b8397061cac48652d1a0ba0a52329c16309e5193632985110c994b267dc82091ca54b0e5a9962f2ebd15e636092af16a6)) (q (ReplayFast.packedGroup 6 0x115422683da8d47037c3518b6f23d641ec75b90db2de2327a351c42b079247a40678a7a8caf32b40f7457d889a4cfa29bcb750b662de21bdc0fd06f512ee77b8e61057e39da226c44d07a63bdc7308ee51ced113691a9227203a231c84a43dba49a497481888c721450936854820721f1033606680f70289033622d80cd1ae22e32066c0f7019a567422d9793064a195c33386ab0d621acc196824d060211642ac8645035a09b4a58934b028204ac9408015003210c419a83db11c6478c8f78f2720ee5c545b243db89760f0422640cf9d760f4c8ec40cd849a0c0422d84590ab219140d6826d019a0a5c1618327063a0b1cbb883db0a1610ac1d794e525021c8c394948f269600541a689af0a6e09b42be85af2346098c06786a310ca490c54b84892dd51a8eb7c907f228e1f84804457d8026098c0fe857d209e2194921940509122c5a2bec0df127d14de92b9031247a27e47ca43db81ee093413680cd064e1d94bb882c7063a0b0c22d84590ab206b4a58948f2696050409583db16de14dc35197151b32260c0fe933b04a60d2229bc26d0eca008425d84bd08661cac396844d937e15f21edc26d019a5dc422d9257019a52649a5826d2ee20c9c126845b08b20f6ca4584bb2ed647a492d9059081a3e521edc24d11c5033612685590cda113422d81ad019a4c4ca7293ce819b56741368559244a160c33685371c1256bc1808645073a06b4134832f05520dbc09680cf0282064403980cd07b624ecb5786a39e9e2c7462f848916210f6e3518f4f07b62c725c6d4990b391a8e2c59256849b197c0d6866b04d20cbc096824c87b70f6c3514b65a5be2e345a18b651cb22e6a96fd7192656220c4078a731516529453c52af97262dfc2d98b96a533344c7ef884ca4e31834500526d8c322fba91dc4b507e9424eb8a88ff081a5c82171c709265e0b8a2cdc59b212547ce88c808d1eed42d61fe909aa047408c8e74e39807e38e2856c7f11d113bce77c84071de53a7e75184071d3d408e90f9157222e1fc490e4f2b880e0ff48114f1b9d963b042028e408267515c0994a019e362802522ca452716292a4cbc46309b601d4b6b84528037006c19f899697d71c949e04b259e562a2a471c8e316022c942648b1897a707fc2ba933b21692caea2f8b2a8afb1ce42be838884bb2f4c9b28bea8137097404d4faf8c2e43da565cfaf15960ac415690ac966b2cd45a38355166d458e32c86f90dfe4eb28afc5c50e06458a6b4d4f51ad117be0e185eea1df027c877512184da4482864c06721911a362f6868ca14b16b49a949ab8eb626aa7dbc36b1f6d07c615581f08cf3026433c46d386b21b4a482c2a112092d46548948e81af008406b4ac5958a2d4258ecb231656131c58e49df82da05440ab8452935b1d54b6644d78eaa135c4d6409d93be0274317507da2be46e2565d07d056a47ca50dcacb1ec2429450d8fa8a14b0ac41578fb495972b2c8529073057a3e9a8efc72526b946ee11f82a4a2bf467c2048f54a2a706845144fafa4da464a7b0c2b3055a0ad4806429f853e59c276bcbc5041d280e82e828c91c3280c47096691f5d0176025909b1dae3d8402e4a27944e28e287bc07b0aaa539421d90f72ed65b0c8d181b1291e4d2ca5893f5260610d2606cc0d041d2b865708ae8a1ef236c21d4f6b83163daa21bc43721e31c441374fbf9f7e2aaa501d005140641ea7dfc4c51561265603189949e4f2d4c3888f2695c3132457049f9880627e25eacfbf21ee231c8784bcb979657345ea50c984ba07f2154c2a9065d2e965d291e8a18f556c294956282034e64080908ca10b3ff415f91d29e370db41464e9780ca578a6e8c0c5137935a60109547094134e637f937e9a17454c1e8915e952f38543a28a9725bd33363d6811686ff0dfca2a4cad851a19041a7498f8df21bfc4c7407180e200ba56bcb2b06ae2b5a5ffc01503b92e86382936c94ef0d2443249e18eb6374210dc3330435268601c80431c99253e64a91a30aa65f34b618426910b02dc05e802e8cb702dc05e85388bdf1be437f865b275914e60d286f289830d4c53b4493898a2bc2154c5ef107d0a962738170849706440c5816881f305cc23140ef8fce342c1fc40838bf6584c73a407b80f60c9c07780f900f651448d184d5070e46dc1c282350106457412593a7004208f411f82a50d2a4324191976d21ae58a40ac89a30ca652447ab923b1d2e345c26083d507a64532152c0ef01f201ec64a838704c208f42d79465236e0c044539361041e2ad42fd889f11361fac9858a7315464ba4546407b81f208fc8b980ef192a468c11a808301f2008411e823f00f65f3402981b1277901ee03d808301f208f4152846680f708d404180ef01f24574125971d274e0084120807b0a0e468c15490c9199a44ecb14868702b10aa604180f9055201ea22ec2ed05de0d140ca819c855314249e7407b810603bc8ae824b274e00848d18c9500f64324a32407b846a03bc04180f922ba092cb8e8241253211740b987e71932515c4dd823f25ce08f427c91a304820cc48ef8435110a0f2c06f8f1b00aa4e645568d1705762e844d0926b0f6a1ef4948878b13c201ec4a742a589aa06c4a478d6884970aa407c80ef04961d6ca4282a50cce4de41b5836d04810a9607c824b055203bc11a832b0eb61adc343962921ae) (q (ReplayFast.packedGroup 6 0x172c3a980210e1a0da45d14f1b835a1c42784c54f0a493beebc08f2b202610048074c6d89de13b46364edb808e03cc4c54ed9807a53c4afd4ec7a9be510cc024eb79d463a4c3758ea49d1b0ce486b4e73a0de1a6c858470b8e521cbc385445d88ba3c5a526c5210a3a567a301c0430a8a4aca2e0c7530a9a1be42e08603149a4baa733c0f71cb30124b9e497782e6522ca2e42ff92ee0bfa701c50b0ebe10d26eec0fb179a10d26d5c5b30bf52e9e5d3895a9727189c07e8e8c8e972e4c3a595da97272e4c3a28b949b333ddc1ea8e489a6b16541104cf19e0e3bea674ce031a6a33a264fcc9f1f2533b63938f90995b3d0c3f88f34993f327ca0792148f3b1e740724c9f8812101c7cb4c5f8ade33c2299c4d5089614cc285872b2ca50aae1559602810f005c00f808697f3396c84c46938d2648a2241c3d517f1081638884270322062c0cb848304091a36346838895c32b8456e43c9a69606c427984290362523c1e44bf9879e3b42179c2f303fd2fae30b807a955b2ab473b4be5a46a0f4c77b4b9b8896238a5c6c5930d152dd638e90aa848f091c9404b6596ca427c15e8fac96cb0aec15c9028963b421483a4acf8aaa01ea041c5b301052ab61e99094826b119c2318f0909ba2c7c09a845285ff4b0417f4a978c7a399c39c499d811e023488f46938ace43ca31dce3d00223a8a239c4730aee18ec349491d8b16438448e854b2c92457419f899c93f32fa45f285b317b927de393872d0e1127c629a80b9057a2fc24dfc1290285267e99f935f133d13f627e83cc935f0f5473b499f9552265e5678ada9307411478d45ab841a3b220cac70522bd027e04f81950b5627da4b1c5950d1524fe9288f8f081a494a46cd5592559029602980a480bb03dc02e80bb289601723f0d26727911d9677c82bd1cc51a8e35190168e070ae4a6146a3857a4882345c53f0b7a4b1495a405d81ea01722bed2a320e9113619f948880bb03dc02e8144886711047a6853526363c8a218c20721c9017607b805c882b422c6ee926687b703f4ab74375895e3f7a114d34f080a481a0ecd71514f906b6360825f25ca5a7205cced92c1d017613481d90172017413680df00f608c40d682c705825dc421883750af906b605c81ad02824d2ca58812d046209b402e807b03b204a4a4780df082a0cbc1a4844d048208a4b9683da83b302e40d68141269652c4a47805d04da037497e843304d20504096934b038201ec11893bd03b2105419783492dee0904b8e8edb15d50dd6811828506ea235c5fc80ae8afb33b47ba8f0d1f4224247a3443192923d7a1bad023050a102c1ba4229929208a21bacf371f421fc47a34285a2623e7c81d9265231600ec61f424984923dd47cf84071f350926124921d08124982124c40d08164862114cf6523ea473c75d91d90816092205cc1ad00ba014c01086f3011209b403d82430452028ca4780b908620cac0a0812d29624d2c1318d5d04d2037cbb8865d050a413c43292431f1a0dd424595e7085659fa05cc1ad028204b4a58934b04c63574134826d00ba01ec094948f00a60cbc01082430de6028c114844d04820cbc18082850d6624f423393612132130c55980cd01710a16b7c971d16d63b64142444d8cbe3b1c5a444318cd60b444cb846686eb39cc1ba92e6882b0504096807503dd0f6e35990ca850b42048e88ebd050a437a1d6c48b1f19093612691b880bb03dc0a280f700b9064e4cf816d03260544960831d0529017602e80bb289601721a1cfbf1565033646f80cc85c7259c2c540cd93e22f4205ccab32dce2a9a02ec0cd035a09b407b94b127ea523c9a5814113b604a40958021017209a402e9343065e0b8c2a786ad0d6a4384b3c893d25fa1ce41a18243082a267436789628687098c1a1822f002a4a021a1c1ad028203349fa93432696276c6cb863f296209b411491b526be478c2138aac85c703dc9fa81ad2696276c0a08129004204ac05c826900ba098c0fe80cd27ea4d2c4ed832f21ae58a49a18021028204a4a5882e3046a3f8432b834f06850b8e9fa934b13b60cbc86b93432962090c5a482e314060d0e120863f0d150b8e9fa934b13b60cbc86b962926860504095948f06020d346d581ef02e61d443ad8529079a0b8cb7c857d1f190b8e9a18a7b089a2384901405d84da5dc419580f706024cc406682d1035a050409493f52696276ca58826d00ba155411a912105c653a414a899908c21c0c64a42e380420a2c9ac8bf5234609fa02ec1ad028204a4010812b0172090c06682d127ea4d2c4ed805d002a08a446c928080bb06b40a08129004204ac05c8243019a0b4492c93f52696276c13181fd04d2523ca58826d01be0b7c1d690e305162fd41a183db04fe23fcb908f8d0d4610c42098335254e01745f587e105c62bac57a8af3081a16cc46f8c3280bb0f0496b805d0eca1154b8f47e1ae4223fc1d6802117d6113417184552e2a50142068b068d473e3447f81ad028204aca4780cd08560f2494f8beb0a16115402e844d080a2baa1edc3ad035a05040948021025602e412180cd05a24fd49a589db04c607f4134948f296209b41458bf5068609fc35187e108622dbc19a893f25ae1d94b8f845507b524fe010826d17d6496c92e82e3255e1bac53e902727162da23f0c1ad028204aca4780cd085629ec1e48beb0a16) (ReplayFast.packedGroup 6 0x3d2a59bc90d1676521459b820e8d4f243459d805d206207b40d28b410876300c308902f0d4e3f9e0b28eda9e9707b4a47934b20364bf48184e818642480a5a1c05d121a13ec231843b16860c041359202968740c459ad4b502891a8659d890d18061a84817845b20211a86322843d1676017451d890d0342300c27f887b1172069408b80ff0f46211c316865f09ea083c59f87470c52525422346298c5210fc3508b3d06025d9a316c1170f4603fc59d890d00ba28ec60181a1034a2d1c224862d00464dc42d98b430bfa09ac59f8b35087e0db40aa9397167a02f44c5948e8893211c27f887b105224dc499844708921b1401185b10b6a1ecc1da83d6980713145c1c5fd167d2cde3fc8b4709c61a5402e91b714761d8c3af8b371686162c2d98ba724b60c0411f877a921b2cec5c1820f0912122c59e8b4100ba0694486812f11b6138c2c5948f139a2d1c6ee94972f7a5cf459f8419008e01242648e8097072cec5c18b47290a2d042428b3d034a26c64d89767166e0c044474b838ff21d445a084850cbe139c59e81a52eda523c488d4b508cd24362458bcd168121fe196820f06422ccc33a830100ba5aec51d42f38e561c944b682f28d731c941778a008cc31d2418a9626867f0cfc281c05d14590cfe56e833f20ce430c580433f81be409c7a58b070042140c2e685c51f5e0cfc486450395ba037c3308f4b160e409c53e8503170519867a58b07204e198401086b92e360b6c43f89108d731d4433085cd0b8a3ebc35c487f898644ec18091088a07037c28190c30875140e06f90271f5e2b740cf83011e962c1c6018b050e920e0c404880d063a22e443f8ac10cea1a7c3228fe70e1e2c042618502a1873d2c46d8b06a0cf2c1453e831528622baa813cadd15a20d4c555500f818a1d1c245807928253f9e180842915d62bec03c80c7137a2c1460192a09e975a9c56e4971a6aa1f8c8ea447b92e211ea752c5710402004c2a893412bba4df26c1c29d12590f962cf8956849f03dcb9e4123840e56b2082d0c3219a404c833810504123a948c69183296a456c09190272155048e809906721864334082918d04123a94a5a915b201e463cc06917107fa18fca634105820a456c80990671b06463c2a181230f7a1e543c5824f01be03dc07a8ea51e96437c008916721b648ac6bb9106849f404c833810522b6360c8c783e51e9624841279167079e460a127c1230f6a4a4c1f28f4b2026419c082915b008a1ef43ca87b91126360c8c78543257245c40088d770832441c127843487cb404c833810522b601146c1918f02461ef440d83e50026011c7528fe72c8245c27f3d01320ce04148ad80451b06463c2a181230f7a206c1d483d1231a317c8b343e5820a456c80990671b06463c2a181230f72224c3da92930466441c7f3917107fa0f94a8385f5210b104c21a4fe79b06463c11991070b2a404c833810522b6150c09187b91126026405f89c1229642047f39188a103101c9474fe7a2960264809876b0c7e0b447f3937504d62cd27f3c10522b6048c3da881f2186433421a84130832460c8b383cf2b0904160828f4b27564632082d01320ce00f46c1918f0a86048c3dc88930f7a1e543da92930f82430c86692b922e20f048b38105048a42148099067024600f43de87951b06463c00894de9b07048c3de87950f6a404c8338d83152208d47529107006e3f9c06f80f51e9602340554fe7a18643345488ea500ae404c83380370c2e08d48839293047e3d2c21a84131fce438c8b383c122e20e44a83980308064202871d0c3219a207cac283d32305360e8ad86171b0601ec89f4d83a18643348099067201e3a9402281230f7a1e2c8c181cf87aa360a091d01320ce048c7a5803d0c7e073a091d18d2026419c9d5812322b5437e02c83d12f29436e7a5901320ce45c49d180aca197018c3bb50c3a026419c861918d0ae20994a7c918f0a86436c752803721963c248ad94d72305432e8c6857121860994a7c918f21b63a948099067006e150c40e87bf2195436e861918d04ca4ed49b7858aa187430c8c650cb8c7e075a861c57103fe4dbc5d150ab8c7e5c32842d0d1220d404e809823b1e953f861d38fe1102d404e80990851d4a4f1c8c650a780924af2842d0850022429a842c2312109429e11e918ea10b441c019823d231e4cc48ad85411fc2205c1d3918d0aa2186c842509f8ade49ea842c3d10b0e15bc8b35013a0260b32840c0ff231211548bd5013847a404c7529081210a4d0c8ad83d52305421611d918f1e96004484f915b0a8227240469084a13f4d0c840d0812662456a842c231220d42067f3918f052e404c7528541230641661ea88fca027463c809918ca08b1574a72501384764f1c7a582311fce004401d910729be1e5c44b90450a82404a822c011259617d4bb85027a2ce0f3c8c69013a96a456a807c23d20ce3f9c8a5863f201e2a448ad500f9a6248b27f0c08d2ffd3f7e77b8fd5a43e0f5492e4fbf94e60d6453c4fad938618d271cc3a7118638e27c9c043007e3c42547ca8f12b53e467ea969b1ff51ffe94887fe9e6f3cdcb998559075e0a927afc23328991c3638682a501761fe421d48fb846623ea16dc72505b53d3e11890a69e871c0437d863325d53cdeacc82a49e6b1d2434f4b1da1862c72386c4e70e193cae2e597328e1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8223ed58b0d3d07367df8a8a80371dd45b5864f08fa309c2e5823f046a08f400d8c4f0b160c5488592ef20de3d548cf808d039a272200dc77513c617342e2801b228a1c363868aea80371d4423e89e30b9617342e286f9003611c23bac5cb00f6193e79b8aea88fb09ac134850104d23eba1e5c47f08fa15dc1e5406f80de515a31ec63d0e8e1d24617463d98c61d3c618443188624232314d4c110850c6601d83a7103a1eb418c89c88c07602c18cc00f0229087681e86031f6a0c64732821d00fe406481a83d50c063ed403f89f48c0701fc80c90350c9e39941ea8603207e15041188fd3047618f4788421d841208347e2821d1ff518662a885248c0708f402e87750c9e39947da8629041a01fc80c8549008a40f42a582351fa649ac3da881f252601fc80c8619086a149420986031f8a40841e895848c5301fc30c807b1ff5180e03f90190826106481483ff2a0d01fe81e854f2502004c9988319275649647888e650c521fcc03f903507a64084abf8c5f0c06104c81492a7207d1196979846480ff40f418c8e6526623ed43c1861900fe015c7848fc48f0740f418c8e650a9e186410485251f8901fe81e83191cca4eac78887f326623ed492c807f0f061e143e087b72bf614348358297207a153c94080172662186431f85251f8a07d416a893d05211fce30c80df087518a63f993311f6a40f42a783191cca1864292858b1f8a521431447f3a07a153c30c87f32db640823f9d03d063239941e990348f4b316462385b318b51dfe07b84348eeb08fc78847378bfa4bd2353c0472e791a8604c8021008e35a416f8b1e8c33186c81e421d843a099430c421d8ae207fc175810527de0074806861b043a149435083330a3e08bc7e946199a5a096c1298fd3043a0cc430c81050666403210ec21d096e40fa10ec5710632399410e961703fe3a9481082eb0d4214942a7901907a2162caee863f17911a862b881ff05d64fbc00f96170b7e161c290854f0b165d7cbf595a0843b16bc18c8e65048a094c7e985950d423c4411d8fb5006e281c10e92910f6a075c14b8525149a18fa350c0a706323994a6d87d10c36206c81a8f092032150420583d51c711866175867b2bfe007c4cc86b50c324df2346d26d0b4919a603192bc8cb7012c95e464f863240f231ecf930c5b102c7f044b78c22152c2924319863252d480c43198c36162c49e80f7010e0e7418c89ed213210ea18cc0f71cce274cb9e8fb5207e011c78880f703925ef474b9019207a586cbf4980d0ade104c210902907d620dc18c87bf027a286c6bc431997465e6c30d8d2d22ee4b0c4268fc5096e0c647fd44b781ee2e8c8bb861b127a43840438ad905c658b41379357096e088c36e866902c50c667da82071e161eec3fa830103be03dc043893d0b161a5455d8319020a0b4c14846038a96183c696876f00f614944bd93311f8a3cdc7da86030c53082453d460387a640f44e990208337066c39b84268be72be42658af28b831a3427b45a78a9659742c193a1234501ae0ef8d0929ea019c0358b1e835b1b0497297510359140699c843a89ff101c61144f58eb21aea238c05d04dd11bea9f8e2e88db14048cc91930dd2465a22ec14f277d112660f8be917a22f8c3d08bdc887f00fcacb440f8aa617044c743e18a8242021ebd39129a10ede010865a876b0174bf2439f834a0e7c0a0805d034a0e860aa836d1316011c9cb439f834a00849cb9377017a0b7a12bc257172e13245bf4257898a23920e2c61b0b4e071420f82570be50e5e87690b8862f1514328421f8c7a11720f6c2d302fb286c107414da7d2286a092c2030a524b4208fc00b00aa087c12282008047008c59b8b4080472cec02e8a3b034a243427d81a1180613fc43d88550046047c5a384e72496377421d85e70ea60494bb3830110fe480a092c4e7034a2cf44318b3306de26344ef411f967624340d2805d1476068460184ff10f621540118125041e21dc43081ed029a2cf4339846f0eea047c59f814102ae137476d8f6c829b2cec48681a500ba28ec0d08c0309fe21ec42a8023024a1d0445c84fb2ece0c047408301041e58745994125a2ee2ccc43189b11679008e35381170f5622bc3d18b3b00ba28ec48681a1180613fc43d8855034a10f407f8b83024a083cbcd9177167a2ccc21f9407076a05345a380230c8a193c231853d075e5394a25414d8cbe0e5a011c93712661b142248023073e547a092c90d1676017451d8c030d4e2e0c07f81170f46211c0d084ff10f622e40d28747024a111c3128628824b243459d805d1476300c3538b83126e24cc0a6812502fa1d1c07f81170f46068427f887710c221ec45c831707421d9c1f193e70c06525218bc46d09fe21ec41483d6829b19cc3a386a701fe10f408b87a50fe61e8c59d805d147624340d08c0309fe21ec45c8855110613ac49b893308e20edc18b84f5167e053435083979e6e0e5a18bcb3b00ba28ec48681a1180613fc43d87470d4e045c3d1884711720c5c9569494862f2d1c59d805d147624340d08c0309fe21ec42a867308e20ed41db87470d4e03fc08b87a50fe61e8c43c88391172220c2758937126610fc0a6862d0c921ecc1f085b1081d05361d087670d4a030c0a683170efd1a9e59d890d166e2d04601902f0d4e116c22a8b428d4f2cdc0d2890d0d4e) (ReplayFast.packedGroup 6 0x3d2404783ff087d16de375896308160ff465641f383e63cfc8ac914f220200ec202853f0dd63b1a0f9c6270b36446488a8f330a7e1bac2028a1103e5166e3f8859b241107c605c85b71eb647448a0910d238e00ec29f8c7d037e03f4313808d072204643d1929103e2600c3d990d50ac2047a2dbc043256a20743d68797234a3cf4a6f90fe8b1f3b548ed83cf23d5145e07b847fae7a2e921f1c3e3047a250c81d446b84623f42234c551213d0f8e163821d052e0f8c375846908d611fc26dc53f0ca24e5446b447f84760b1c10e83e305823c043f88efe88d711ac99883e3058e087411887f11f9511ae16093311fb111a611d82c7043a0f8c375853f05820a5c28c86271e0200442de88951132193434a8ba31fc50f8e11d82c7043a0b047eb8627037e14fc14b8f0507c601242348ffd007e1f6480392bd00be01940318fff1f76343c8028a1d2a1e204c223858f0b26571c8004469a08a0f8e1f1844da6623ff2223c38f12690f8e78282311f923954163821d07be023429f840b13910f7e1ea900485e30bc46ae419b9ee61f5a0c4c58b004217142a5844d0b8a0f7c0cd9283002e00542a589d30b161ab43a8860b0b0e24f448e873908c21b3c229862f1c3206240cb850b084e03ea0cdd283002a004c399872f03321c2c4d6845509b611fc31794af033603ea1efd1dd0b150ee6025866886fb0bac85d424d83261034126837d08b648ba1bec3c100d109360c98069077209341be840d00d20f049178455244d0efe07e801087730f0491a437dacda01a41e091d8849b0f0480e419390863c34020806907823df42a185af03263e8415f88bb0f6a1eec3dc881f1132224c41c8f8f08aa3e6c7ca86e92362193428c85170c46188434d86990b6e3d541e08f7d19f233dc67d92970bae08a472394e501ee196c56c851f00be0fe425a8a1c845301641e983be8327116c2ac84591f3624fca728f9501fe11ac72388770ea901a611483fd080a01b47ba819300d23c34126845b1f41093645d883908aa3e3a036c22907fa01b4034824d202a0d7615c91ce849b08a41fe806900da093490f81930a86405402081d70f7a1eacacd80ff08ae4832126c22907fa01b40348d4d202901b60c980690a8608a42c9806d08b6115410e925508b6093477b80ff06fa47041ae83ae86fb0acc10694c286bb03d428e80ff049a116c1ae870323ed0d7622d8ef7041208cc87e913323ee01acab189050209093622d8e33009e03cc22a807f24aa03fc12691c1027a04ec7f3932c849b0acca618207132a43f20eac45523c901b60368d4d00d101b6034819303aa1154815806d1cc209349949008849b18943dd889923564022036c3af0a3a01b46b141d580d2150c0c981d5037208a42c98391203a093473080f308aa40ac312846b06ba1ed43d98567132a3f021aec62520120d944ea91aa849b01a40c981d5203a08a401b805907a61154815862508d60f7c3da836520110756818819308b649740ea845524990756034822910aa0f8c31280ff057e01040dc8391117626a43da8561108e1d9c223805508d20ee41e69228832708a42009257045210042028f9b07fa48640c9949924c5064e32284610452100481b87ff00d20afc02083fd243210147cd854303922e4c8c2864306ba0754079865b132a018402f94f5049a06940c9435d8452100403480410ffe150c15f8b93230a0724777835d001a015c02c94c321f248bc987878486bb08a420080690a8610147cd82bf1dde01043ff8b93230a044432181c912661e14992971504120bac9878295245e08cc361833107a644ac1ae8f5306fa4c8a499c543057e01040eacd3103a91ffe11484010dd647ba034c069045210048548401080a08ec7cd43df903e211c1de83df088501a6114840507fa01a4499908c86bb4d243ff835c926708ec7ba459b857a166a472c2c125b9218607f82bd2a064aea034c229080a210c034933108aa116c7d88e772162428c85094e501fe189428e806d1ac642542358447108e22a495d907e80db03cc22a97bd266d01a61148405108601a411d8fb080d3101442188e50aba218484a845b21621154850862501fe355401a806908d2359a034c04f048e01b40348b1f121b03d4a7a486188b623942ae886108aa4282430d0a307a642c407f862510c20a5c8cd82b720de0ec403990a3155a11ac22388490eda23e4526904a91cb10141d7884290c303fc01a846b1e3e0462421d3311e4108a64308f890b5e08a4998902510c23e2420692410b5e08a484d884308b6231c923486190c208ec903923d00ba23941e783d524461a9c76e48e5a1364094903970d05724782320c12f012a190243fd22d057234c243dc60d087521e61ea899290c340944309331213521de08a84c52af21112431c0f315b25b1a430d4991a9a491a42ad7b72559210e22a923890731ef40208829857e552a22ec6c908b9073e01c81ce8ffb036c78d41c38386458a1a2c72f06891d561e987fc8e431d5439046b98e621ae23fac39d19e10286050923a8137019c04d410d821a43ba2e4c5c9159d1fce0d1805d22a51ede14b936085bb0b744a74655804219520acc36d02b1190602e898081df4a7407743458c820d123c2d32523711e0e15b970a8eeb1354bab47218d9e5af209fc073027d193e0d884d50a1517361b3873d0cea)) (q (ReplayFast.packedGroup 6 0xa14155c53f029600d40f986eb17250a160f9823d05820b1c118828485031f2c334411387c6052c155828103e602d41639331006a0a5c11d80fd1ef2044c3d1929129ba188a155c281047a0b1c2ab805124410a060f983e3029600d405a80fd047a0b1c14b839d0556497c1ea937b0a560464288850d0f46207c3ef8281066644d411b8535253e35dc2098229246d0aae1ce814b03e20b1c15583d51faa11a477642ab87c602d414b8541272507ce11e82c7055647e499891d307c60b0414b82e104763da420581f285c30b1c155933123a6052c1ea91ec85570a5c1f180b502960aac998823d05c2158c18b8035239e154422e856f07ae162222ec56907ba0a5c1f180b502960aac998823d05c2158c18b803501fa06fc8e2838f00b22e4caa886e9011a03248e6845d221a1f942d84569852e0f8c05a814b05564cc42b18317006a03f40df91c70722023c2b48703238915a6998829707c602d40a582ab047a0b842b18317238e03f401a81bf0722023ca5f883707d6189c2c987b10bba22c46da83b123961944a6893a92aa21b8434b85cd00ae15a22d8c5bd2391158e998814b047a0b0416384dba3d647441ea8ed4855708f4155823b1ecd0f5e07e869507ae04621b3c23b1ec90aae99882ab0b2a0d9c993441788324c021b3c53f016a189c1f1814b037e0a5c1c6905911021e8c3d587b3115e1584a688695082e47a2155c53f016a189c1f1814b006a03f414b830109b624249d4955507a20d9c1fe82ab1b0236e46bb8db689b74cc47ad823722190aae29f8627006a03f40df838d20b223b444093a92aaa1b8c37087a30f521eac2d887df0a3622bc155867d29a258643528563116a1fa43fb8aa4862f03f420588ea829707c4998814b1d5e0b1c75f83e3052e02d407e88eb0b8a052c0f893311d5e102c345414b8b8a4cc41f180b503e20b1c0a583171d9a136c205869889b707c416383e3016a17140a58317052e4cc476680fd19710c5e99882970a7e1bac74590ac8297171499883e3016a03f40f8823d058e0a5c0a586211d9a3bcc65c414b8b8a4cc41f180b501fa07c41638297062e3b342a082370296392a18bc5c5016a0a5c313853f0dd60c5c4548650862f171499880b503e208f41f18297108e08dc18b8e412cda1c2c76143178dd6189c18b84db1156224c6828e432ad61f9424a92ad1c89171699880b503e208f41f182c71df23af476585c51d2223b444086ed0f461ea4778884710324ad411b89832ad61f9424a92ad1dcd1716163823d03e23be41f193311d9602d42e28ebc8e171f944c186c31d8118ee199870a8c431bac29f80b503e208f41f182970c41052e2059554816b07c4160814b194e0b1c11e8eb71d261f5c399810507c60a5c9988e950c7608dc74289630f0a0ff43d38e9904da02d4b03858b0ed6259a0a5c14b0e660b0499885510e1a1f642b78d0a8fb30cac2c4470d87aa0f4c84f914c82971f643eb873305820b1c082933122821bac11d814b0e1a31423f2c4a72ad51f661f187d705820b1c08282970a7e23f23ebc23d0582460411e82c10e6615443eb915900a3014494047d785820b1c082854507c607c411e82c11d460a5c82c47a7809a3a540218ca7020a1bac29f81c1046e3a144b183fd1d32026405f813525663a6a09ac1670132129c6b58d130a5e04d231dc6eb1c7a18ec3054733852e0b041f1823d03e20b1c39981048f0b3a7c74a4733a3163a848bf853f20b24cc48ab470b9ab20aaa381c0592aa11b0e2c9808f25b2510cc0546998476392a345c23b1c7d19a619980911a69188e118911a8c4323b45c980351d961fc41188e888b7b03fc46c458f9b0e09ba170c53f0a8a47420f9c105125a474a0f8d045047608c40f985bd03e24c9c1608f3d00920f8c19589091746145a0f8c23d0b7a07cc0f8804907c60b04163862105c24744484858f301a145a170c3e3058208f40f985bd0c4200ec14b82e1221a235c40e87ad23490b861f180fd007608f402e82c1058e0a5c170840b064e04643d192912bee0914a62902285c314fc02e83e300760a5c19381190f461e9c94888932bee0b849654621a282452485e90fe8b7b07cc02483e305820a5c2de853f0dd618843f886230076004476346238b2a3cfc7a2804301ee188c83285f52ee23d1a311c3cf2e7a3d02310c6eb0c423cccbae8f2e8c431bac29f803b17264404008860b89b6146434545bd83e6012411e83e3058216f48829129223224241e792bd00ca44722dec1f3047a0f8c16082970b7a4a247a485c5808630fa2dec0490b6e45648c0854501ee23f41e7973d22c916de01d80fd0c4e0ccc6a041f383e20b0411e83e3058e0a5c80981bf01fa16dc0f991351f460ccc01d811b0f464a443ef8de91f0d07ce07e81f322363cec021953111ad07ce07e833303e63de47cc8043023215043d187a92522206469a83a901120f3c89e8f8083e703f401d94dd2772046a0f8c23d07c60b041638297047608c40f89013037e03f40f985b79ed2474c8fc91130076235c046838d102620743b387ad000107ce07e853503e632e488d92a51ef107ce89a8fa324920ccc50887d1269107c6118823b047a0f8c160829703e207cc2a285b701fa5d7437585bd0666376498f87e48b7b3ce488f83ff133a10fa2dbc5450b7a1bac2db8f2f2206102c5c645bda2de) (q (ReplayFast.packedGroup 6 0x37bc5488e0f0f6a0e3c2b3846f29d61ecc3138d9c837f0afca9c41bd819235520ccd7970115063606494f68297032468482091981047e41c8e0e823b022c0cc818d00960502082c40b0f19022e08282350192022c5f58dac8117047c064830110d254ac0458dc51aaa011493587b50fbe052c0648dc5023e3554156830110d2022ca758e0f023a34920a5c2ad1b160c046848d9d2bb20b5c199851904f9047e11e8105820a0324045811f0476554c82f82310476362c67c8dc51c5e367401f953a823f0414064808b06da0dc42d180a7007e090ca868ce9023e017466495430bea3554717846f21164b8208fc08b019254ac2d1837106da029c121950d19d221a46aa8ed91bfd041608285130b461ca439787091a120db41b78371047608c466f8cdb19fa340466b86eb06662d72082c08b014e0dc41b681052a1a33a4118803f019238bc08f805d2a8652dc2fa8297298e351208fc08b014e0dc41b6950d19d2032450d953f1aaa38cc6e281138dd64f92082c0c9011638bc2058d8b1c66371437589631a4903562a4804524d61ef440d88d681930dac1b8861b08e102d64bf86be816304cc84440ab80a24d0a03ed21d00a24d0c97b807d015605c405a8231016102d690d91d124421c3c35186ed157102c6028934300fa446497b80ab02e247447bb808b278e3b2c05893410062004c2a886b3125602d4873915900ae03f4151890330064f4a055c07d00a24d0c04581e3046201f4028934323a21a8c91092f71eee02c49a08031002e004c2a893c7223247cc05585b722b102ae88c81bd23a21a8c76590c721ce015c05592dd01924d2ca1740ab8156483a064d2dd02e6190cb3787e705da386422940ab872603fcaa8407d816201449a08031002e005497b93430aa24f1c03e8cc51c9208c47488ebd011a02ac77880c91df21d942a285b7087e3a8c82186b90ed61a344be95f107ae4e7c77340c980fa01449e39341002e00c497b8e4904623a4475e80ab1de233140f140ab811a1024a6f843f0f1e143c2a2929104423be4198833327d23a8a054c08d087d01f603e80a900a24f1ca589341002e4d0c2a881c101561acc30d9725019249f49ce835f288a15bc1548fb706fe56c2055c05100fa4d0c26d8051046201f405893410062154405581130ada1ab42c440ab820a44d492f83d5015501f606a80a900a24f1ca5880b1268200c400b9343023e08c405a91f924be01f406f861b029627dc0df858f070e37e44c841bf83224d64b55414b8c3601441189341002e004c9a1814b04de4b94abf8133037e09043f3846300ea114a0dfc05125ee4f1ca25414b80a24d0c07c83231745047e0289341002e1ae4089c2310162151406a80a900a24f1ca58838d268200c400a92f72686044c87a912923d606ec02b808d057a10fcaa88c9f088203fc34695f1249d044e2a2864507aa416443c8319057a479c4f881bf1ec503560548051278e52c4058934100624bdc9a18f971b324a1c1188f3901563d2405a8fa30a8a0af482c40b580a24d0400b86b90aa208c405a93e90f5e01746768b5926b216340c8858e815703f4151811501aa1e8c28785110fb902a605880512682004c97b93430aa24f1c33d80a91f2e36647a489091f461acc49540a980a24d0400993ef278e52c40588031002a4bdc9a18551029602a403e8c9f08821dac4d38967125501f61ea811300fa002c00687930155044e3c487870f521e44be08114815301449e3855126864d0400980310162052c20483ff13d219ec2b894b1071a0054054811303e2035408a850f0a2a15143d187672522047c028934100261544118892b0d6644d20f8c0fd01fe461c8b79179037f1a34af8414b8226204440e87ad0f2e180a089ced308ea0f5a058c23100a24d0400980b11f864bdc9a19017278e398c2a88f0f1fa202349f782450cf63f94805821b12561f44359881b206657cc10e40b180a24bdc7879343202e34a49a08031002e00540098551278e052c10e82311fa2023480581130a1e06fc7c387d10f2a02c4204903903c7186c06441bf86620ccc9f48fe4829701449e392f72686405c9a08017002a004c2a8854508d6044e7879017011a085430d83d713922fcc2048c5f2072044c80f40c98aa201440e086b30191044e6948bf30ed6186c2d290332b8e0fdcaf8834f083640b44b389070b0a0a4c7f240c9a73a078c1af8f42816b1ae431c87af21764fa438086fb0e720ca473c405183e20aac08983e3029600d405a823d037e01448ff80c905c20b1c7bb4051850a154402841bf83e6044c1c886ed05560f8c0a58035016a03f40df823d052e0ec41c78059047614ac118845d2aa23e5c04691288a5708ec0a58059071e07c415583e3006a02d407e81bf047a0a5caa8823123e50e46998839088bb00d407e926f01921e8c1998847223a44b4adb845522490e460f882ab022607cc1f180b5047a0a5c118863b223107c6089823d03e20a142a882ab073a0a5c1f180b5029600d44da854501fa046c3d588af29a21a541c8858887af161c1c8c56f1da50aae14b83e3016a0aac08943178dd618ea142c23b05090b860f980b5047a0ccc11b9118858f0f8c0f98113029600d405a80fd037e08f414b85b7259e046c88c82d50f5235dc5a9920921ce0e4404780570ee10b0620286c2850b0a5c1f180b50226) (ReplayFast.packedGroup 6 0x48b43da88472f49002e1f38e07013244f46fa82331b9236343118595008a150c27884ef074e5c1c963881306ae4a4440f8d3500160ef2311c3cf1c49188641b87bf0c0b48b410e43e7808e03cc27884ed09de164c1fe83e7105e1db4b9e87771bea015403183c30ace35fa301c0e729ca147c39b4205a87e08122e2c1b1025e27320cdc19b11a5167618081f3924a02f40f94591846641040b4458f834a00849bb86f289430104a694483833e5d120e5c4e303950b9e02381650631072e0e581a505ce120c0c8858f02d5120e17381a500ba380c24185c102ae128420c949702151286173813b034a0174701850b0e4e109c19d804702e1120e17381a500ba012c27191b70396380c393813b0676120c06c820b084d120e32d82e686770084210806504b50b9e27183b70b3909de7ab848323fa0f4c7644247a69606941db816883cf171421841cb80ba00840d284e3236e5d9c3bd87230e4e05140a18047025604a477e84a127da56c470182470125060656e84e3186905e619d82aa8187202c45088090fd61f1403c874d0bf6520c2ff82130422150c0c080c30e3a16440e582e702f209dc0f345f9833e19821c8c3790721103e010840e8bbf1b34a2045018c2e10d411a850121d117762ee8f54886310c48cf450184d614022eecf21040e3cb22e2c5dd0b8a3c8420590ae8bbb46fc2e6c40b1ea917161038f2d081643ea045c08b0c810bc604582f0816b022c05a4135811604d22e0c08b143916de04592d0824b022c09241c5811607122d8c08b0b81169e04586a0881f022c20745a58116169a2d1c08b143d163e0458eda85ff022c17f447b811611ea2c2c08b12e115c60458fac8793022c1e444fd811613f210fc08b043d15a60458bf8840b022c1024563811624722abc08b152d14d60458a028a57022c94c409d8116027228cc08b17a514560458d388a27022c600450f8116194a27bc08b163d13ce045931c89b7022c93a447981164b02237c08b23c511ae045905c88bb022c8d3444d81162fba220c08b241510fe04591d4884b022c801410b8116042a211c08b09ed0f960458e5a87c7022c6b243df811636521ebc08b0d1d0e460458cdc871b022c23c437f811635721bcc08b13850dc6045894c86df022c4a3436d811613ca1b5c08b0bf10d86045860486bf022c4d1434581162662194c08b1321025604580948647022c31943198116262a172c08b10990b8e045897e85c3022c4b742d781162352168c08b12cd0b3604582e4858f022c4ab42ab81161ce20cec08b03390aa6a33844b16410a66b948b7916d6132c5b942858116287cb63427d96ea4cca12dc08b034a0de2110c75f0c9d086e20c8d7c8417022c02594e515b2262c28f855907f2571c95541f38042425a0f8c40906310626308808b0e0a15340c441e585a2014416641c180a24f52082c9eb020a0f4c1e78eae820b47141ea8eb080af015c7fe90092756402402b8ffd1e0a0414a5a8e54820b40240828fa900ae3ff402d900b00e607040f28f0a838301cc804810500ae3ff40e081e59f06078e30d8f088383015c7fe87b911261ef43ca87b52526016c80581051f5200f42a181c11ffe0f0495c900083831ef43c581051f5200f48609004837b0174bde4105889a015e80480571caa041402e805b2f1e432c2ef410580ae395402d900b0a823eec0e081bd201208ec7338f051ffe00fc08281e5074d041602b8e550382399c0828ffe837b070402d900b081606f20e0d0091f7607047ff81e31f5252e40f2c813103e5614209805d0c3610d20e0c1e31f52011402b8e5500b6402c2a0839d00ca40240e0980d0eee2fc41d341c1903a1efc409929303c63ea47dd80571caa017402d900b2fd215bcb0d80872e7a04bc20980471e0a24841f592d5040e400414b8fe90846109409e81e524fe07020f2c08b068a1ae44be82e283c740240828fff00ae395402e973d008e3c14b0d841300b6402cc06900107d64a4c0e7c81311ad04161e7900480af0f7c02d900b0a82078c782840b00ae400404789c880af016c805854103c63c1420588c3102e224c40e879710264a440e78fa90072015c1188fc92bee4b2ca899805018a176439f929504a1015e02d900b0a82078c782840b1186205c4498813103e4a440e78fa9071a343468881bb2012015c1058fe9128608c49a08fc900261654afb92cb29b6601462f81e50bb21b1c39f8fff0f664a5c33b919080af015c02d900b0a82078c0828f0483c7073c11d8fa8839f40240e48073200a0f5448f820d1f063fa42b8927f0ae20704b8682eb0cf60a5c0ff801f149a099412d8a010d6a4df20e0c1c9215506f611d8f048333153cb6d418d8116183c48e405ba012152c308814b1ffa01ec11f823d1fd21fd47d48549031a03dc4e985250b1653e411c8fff1f761584137805b040e36ba0c6c14b1ffa08f47d48549047e1fd4308807b1fd2152c72a820d24d61ef43c585251caa3ff47dd81cf200906266e683612d860f920a5d4b5028a022c308818912f5047e1568299055e3e9208ece7321450326045804f2659022e0459331011652c4025808b178e04740648e32823b06f40c6811d019207040a58cc1006e0664717926b0f762264064811f1c4e1ba447a8d9d29d6118208fc08b0192115408f8d24838303240458d090376349412788c71176)))) (q (q (ReplayFast.packedGroup 6 0x13b427784eb094e028407d8c5d190e10646ea8dcb28ae0f4c60a8ddb1962154407b81c10876368c1358b8b061230f2050c2c11b9e1f946c2808d07d2165425396d31a2613cc005853f0a0e14241b88d150076028420c84291b96376c22086191b260dec6b64441826601443c0858a814302842208477033913ce1608dcf07d2002c69f8633081a375c31d8dd30fca129c6c286410f6a4a44a6d83310cc2364ca748c9928ae106407d850709e519860058d3f07d20b046e786330c76374c2068dd70c821eec44c84a709da13ac47a85b30ca6324428391b71635194e30d8dda8c8322ec68a463b89da215468a46338c76374cbdd863310a118ee2548dd7099a21cc319c7bf2f8a36d2254c71f09da05ec0c1871709d6129c2348c77189210ac2148a6718f2513c5be42c180160fa42548d15058236d22dcc4ed09de13acbec8c6e895313c41f5883310425eec949889110b620dc3df8797080a164c29f871f02f6060c38b84ef09d618cc25488bb015a4b547858d490b723484325944f091912a699884a88c67101427883eb106621bc2668d2305823702302c4f109de590a2d8c4050816373a047c08f09e213b42d843e980b60fa471045b188065e8c0e943e980b616c46ef83e9198e38c42a7860487d3016c1f48df30c4313c427784eb07a601646cd83bc87d3016c2d88ddf078238141f481bd198d181602d85b129ca377a1f4c08f00b616c46ef800b09e213b431083e91066208443797bb0c0a384a310c05b0066002c2768403266238ac6ad8d2b08aa0afc2de8e128c0b074c22a8e2a8b63016c0058545007e38840b48e311c0a16c46f9980d078e331c70983d5276116c600584ef09d60f3c736892e878f13c4276980d0ade106466383c707aa159e2258c548a97103426644d79aa612a622a8d4a88d313c427684ef2f9631a21c7cd8504535f0c6e74205ab4e0ef20e9c4ed09d6100c26741cf89da13ac65b8cbf08065f3a0b4c3ff138a5e9a054c4230b6212b41c484a90af6081202dc23d00ba08fc00582350152016c0b48cd919ca5f2467086170576135c21a8cf30f6a4a4cb8697c3079e33ac20c8ce682d3002c11f805d0152016c0e981691b6a185c03d8dbf1b3e0ad4b8694c707aa0f3c1ff8caf1b8e36dcc068db882d3002c02e823f0152016c0e9803d0a8e08d415d97c50f7a206c1c78617087601ec16981690452557c6d38d1b0d36073a0b4c5070a120aec2d095c702d213b42778aaf0a662ac21c7c00b015208fc02d81d32f8a1ef440d8dd50a8e557c15d84ed0c2e10ec03d8dfb2562138c1698ab083a734ec30b807b1a9e34dc158869b1a0e073e27784eb09224f8c08b405b89da155494084550062073c02d8d3b1a0e352c15e85bc80b7074c02d88c71b75074e15d97c50f6a1ef442387ab2f76045c68e41cfaf9233846678cef107222ca054c235047e002c23480a90aaa4a0401881d319b25f2467081cf19d5074e1c78d331aa6351c0e997c2871f002c1c7800b09da13ac2a584031b7222cc37685638f7a21c4268454b8016152c6dc8d1b11662d9450a454b89e213b404783e903a720dc3cb8d3c815308d40548d3f19ca00f411440a9846a02a467a8d531bfa0ffc0e94469847e002c2348617086a01ec20c854b1aa62b2c6eb8ded2e1a0f3c70d454b846a02a62a58db519c236042a284090151152e27684eb0dda1344439886f0f7e206426b8cd3262e34fa26bc2bb2f8a35e467244b58f7e21ca234c5552502005431786170876135cbb541d3807a08a40e9838f9bfa36240e78dc0845336146e78db5039f073c45941d3a62e204ca63929305765e9c6dc401d8eb61e02005c00b1c6e0074bcf407f81f6326c28383d6803b007403f8d5e803b00746c6800b046a38da00ec00b1c6e00742a58e34803b02340dc85631c0e11a4665800b1c6e08a46f1801d1bea189c41387bf0c2e074c03d820d1b6100760058e3722c2106400e957f1c6908a62b18e0708d2332c019800b1c6e13c427784eb2f2e0f0400a8019043a37d4317956d071e01642b386051c2e12d42328e250ac208a41e98d9a8c0b5e9407f95828acf0f046fa821d08d2332c27584551c2e1d54712456389da158c6f19331043a357c2b384031c5a115470b8bc11b91159e0058e3708d2332c01997a7106e08d43cb94df1b19158e2348ccb001638dc1ff97a7105e185c3b686271bea273c71a4469801638dc71a83c381ee183c21d8ba30ac65e4a0e7d2b72f8501febd5800b80fe002c6af84691c6901fe71a800b1abe5e646fa807f039e188466541cf9bea002c6af84f109de0124a5a80f7257a378cbc780551afe159c1e1881f039d01fe0058d5f0c0a332c31d881f102638d4a5a8de30c66340c01f807e8c77012427884ef077a015495e463380165eba302c4f109de01641de882510b613ac2478e2480ff1504a76400b80fe378c005860507aa3892302c07f1bc61cec302462789e213bc02c83d10779188e1fe97ac8c0b01fc6f186051b9118861e98e248333186c0cc43e78566531a005cccb0016340c1f38de30816372431097a71c0e38d4c068ba309de37d44f68623188d0f9ea5a8e348017002c6f1807f80fe3724020854309da13ac15c81d70f6a1ef442388712f4a385c22a8e2d0dde1342005c04701e600841ce83e71c0e35a400584071c5a04d46e4821d1c2e) (ReplayFast.packedGroup 6 0x2ee02c8ce50086002c22b8cef19e65e94410881919f6062467f85412cea0ea40b48c9680b70164672804300160dc467f805b19ea062467d405b80b23394021837119fe0fec11a8cd92f864a4c40989c72f91016600584f109de13ac22d84590ab233d46778cf301fe5e94428884910961eb442c883100b233ac24b8cff29ca325c01a811909220a5c34a8cfb081e48949c44059801633cc2ac83c129ca325c3108ce6809b6034675837113a633fa017c59f058d002e02c80bb00b633fc017800b017e33bc22a8cf319ea013467583c119ce188467d94b5192d02fe02c80bb199e002c05f97b919a502fe998802e817700bc05d8455005e4eac02d800b09da13ac7188d271c3a38a4374804d1c020f046f88621198641146ab8563117502ee01793ab00b6002c05d8e311a4e38444308dc6817700bc9d58e11005e4eac00597bb108e22a405d90451a4e231c6ab40bb8016016c6638c9d257632ba017c02f08cd013620097a0805f017400583a31baa345405d802f00b6377c1c981671a7e013411b80bf1b0a36d40448099026a166c37582bd106e20cc6c987d3113234d432683310d3623946d14167805e0e4ca7a800b0746375468a805b1bbe13c427684ef09d60afc45d87b50f7a4a4c3d5885d026a5b1c658926f091e003c1e98ddb1b96317c6e7859307dd04d604c8097071d02ee1d18d1500160e8c6e997bb108e22a402d8ddf257636d2017c3a30016016c6ef853f09da34546da86eb057a00bc6e98395255900be1d1800b072636d468a805b1bbe0af41b28d85062e364c05e80b7017600840b28167026a04446e7802f2f8601ac1b6882f1ada372c3b6860486cb0af437584f109da08dc69f804106ca56f43da87bd0f76374c94987ab11321f9408d91ab1b9e003cab443a38726002c1d183e9197a00e469084a909ae4ec44dc8e0b1026129c40f930d0c4e10646f544d787a237ac26b8e1c899b00e40218c9c896b0f541e78cc3196a10642b7837506dd0fa61d18393096a0fa465b8c9d198613341e78cb509af106462f837501f614241b644cd8016010c66184ef09d626e49d88813103232ec40f885b094e35ac246930d0a3e1a5420c8cb50c0a4e1465243e987d2002a25ac00b07d2016c6638371008a12be11d8ca2840b13c427784eb079e123c42b885b103e206410243a38726011c1d1844109520f3c257824f1bc912be02d84af1a5634641b88e67008a341a257c04700b6010c1b8824f1be512a602d8e211a4237ec0218370888303cc6b485a70396107407d43a380b60e8c710839301e60084023800b1a42010c9d883711c1611046fd43a38952016c69584af1a36188c41683a2895f0e4c0798021008e35a409a84628953002c27784eb1cda26e2220c1351ad10e4e02c805b001633fc6728ccf00860dc46758cf319f6118c25387e52da6344c1f48c97301a0e4c6738cd3079e26ca1f4c4ef09d657cc1ea8e6c8727154402c84ed1cce03dc0e08ce72f1e27fc1e78cd504be302c5b881e117690dc6311882d2c8105a61e7980d19cd02860788d6880b3002c1f4853f00b200fc20597b1259a05a440c886f0a9602846fb8e0d09d6382c708861b06e21354625843b07aa03dc65d437189e213b46248c6b079e10646f340a180b2002c1f4853f081605a405083711a3613b425384691892106468c83cf1a410dc601f853f08164b3440c886f0a96348a050c00b07d2016401f853f08164b3440c886f0a96216c40e87bf1026207c45d837100160fa402c80a10dd614fc2058169095236e2050c03f0a7e102c966881d0f7e22ec40c886f0a96216c409881f09da13ac0508371094e31ec2708c7686e313bc2758d531c360b0465f83d5091d0b0673380f72f1e37b43028d74814314fc20581690c160af46dc4059872602841f4800b2662115402c8d071a46152c43987bf2f8a015a02cc00b07d20b04050933107261154220843d06e2135c45d87b5103e386c1e08ded09e213bc71494b5197e01641e983bc86e30fa402d800b09de1ba4206854b10e621bc3df88951176301c1b88d328883351c6fe8d1b0a9612d445d439381420b0400583931bee5eec42887bf2662346c45d8d46872702841f483c10726110499b846109de13ac26e8b1088830f042208477a4221c94299444180b61c841f4800b09e213bc2208c69190a16cc1108c8288834cc4277842908561e94220847714ca29b42d98a6a88ef1c7c0bd81830e2e13bc23b8c7518e21ba426a944f1c1a354c4118f0a88ef2c5c2d98b12888313640d595e90e46142a1c9c4f109da13bc275839318da321c6408429191216cc6468f37161d0e4e1e0933681430b0400583e90a7e13b427784eb1b9e02846e983930c4a5eec428884910421f4c3b6844101f610646e586051ada11dcab58a0b190e3614a1f85952bee146c122954088ef0b046e7844100160fa40508dd301f61064bdd884b10da152c6eb84af1ba65eec425886d0a96375c27784eb09ba2c446e58dd32f7621243b6943f2f3a18146b683790c6a376a220c00b07d202846e997bb109621b42a58dd709aa0fa400580a11ba65eec1608dcf109621b42a58dd70a1213b427784e3161e4cdc20c852a86f7106499b40a18582373c1f4805b001613bc0508dd70dd21034266886f112a301c6c283718b7255ac390844b18e9028627982c11b9e)) (q (ReplayFast.packedGroup 6 0xdc493408f809a029c38f84f102f6060c38b84eb18963114214842b189a297c98a85fe80b701fc02d8dd507a632c202dc3d1079e32f2001c4f109de15041fe862300064a4c1de88132c610036026823f1c250016026800b293200340028dd4801b001427784eb001a21243b688590c0a01fc6b6805b091d01fe02694990015016e02683d3219632c2006c0052f4a013468a93ab1a4d001627884ed09de016c1e7807f088a110c002800c80ff13c4277884910421db440c83bb077a1434ad3405b80b65e94690405b90921db43138605009a32f48658d72809b013402d808f00fe02a40568d212f4a21244108e1d0eda206430288d71ae612dc71040ad8152023c03f804d00b600fc27884ed09de0f3c05684450886003600685112a5a0ef2056c05b011e01fc1e7804d007e13c4277884910421db440c87cd077502a6047807f001602b422b805b1c160f3c057408f811e02b405485090a0e10641ba8c9b017f0db41eb407f9bd601fc057c0a9015a141c8db81aa80ff02b405484d500b6023c05680a90a1212d403f8df1009a002c0e1840b031237ca056c0af1a42023c02d800b1a4e02b46958541017e081468c40bf815e013402d8d230812023c20c8134815f013402d80af081602a409a8429085602fa09ac05b073a11a422f40bf8152023c21a8419292e013402d80af081602a42778c6d17b22bf2057c0af1c6238a4054800b011e16840b393c300b6013427684ef08122bfc09a8afc815f023c02d800b09da13ac05680af1c563884267886b10de211c40c97a51022384c1e783c71be502b63088021017d023e026816902d6086cbd39293102620bc3b681d300b600fc1d289c707aa023c05682c1039d086e0e9816902d6016c02684ed09d637f468d84cf10de206440889c7079e0f546a38de51cce073a0e9cdfb02d205ac02697a7106621bc02681d31c3505a605484d5009a016c0b481c307fe102c702800b031238020e1c0a900b61c7c27884ed02f6060c38b8c6b09c610a421581ab18f2299c1ea93b282d3013402d803f001637ec1b88e2103123872054c0a9043605a2054c21b09d602a406fc05d146902a6275821b1602037c21d804d00b6102c1ff821b09d6248c2788b0909de2c44171800b15e6070c2f385530c26183c2e180a885c7086c02d804d09d60aa45808409015e183c71442a980ba10ea10dc1710016086c38285af098603ec322871f0e3613b438b84eb09ba324c22b86f1119a228415485f719210aa627584ed09de321c506800b0aa60d842e18337078a11ea10dc0fb09ba086a11bc61d0555086e02d804d09da13ac63b8c5d07fe102c0e1ce05083237cc1e78e2082d7016c02683ff081237f209ac5330e4a04d20b3c5530dfe184c2e740af80b6013420584091c5502b66a9808f1a8d016e026805b015a02bc70e800b08b6059c0b8800b0ab2116ca72845902d623249a8416b89de330c71483d31d0637c410d8e0082cf002c056845b09de13ac0b381711621059e056800b0ab24a0400c801308b6539422c81670e56477c0b597f502d105ae25e84b9031e0fc41e5416989da13ac58c4167815a002c22c935082931564a728144815f002c05694b517461acc0a240ad80b6013400580ad1bae376c2a6861b0a4a35b40578dcf0806059c41b882f0f2e1db43028dcb0ade5cac2c18d3f038a00f4a6f8d84815f02bc6eb40bb8c36002c2a685830d661abc354844d129502be30d800b0a9a14946b6871f02f6060c38b80211b6a02fc6ef840d01761bbc435887310de207c3cb87bf112a181405785bb1b96513c2b78f0b2e5634fa05fc54d0b4202fca7386af02921be417141358e460aa2056c00b015a377c0c48dda815b194c056407f8832019403f40ad80b6013409a80ad0efe32c2056c1691a7e376c0b58dcf0b6202b20b4cddb02d2373c0b5c375193603ec6ea85090a0e0f4c171836f1b9505a630c8d6d09e20fac417876d2e5618142b78dca826b016c02684f1026a037c0b48dcf01ee32c401992a682d310646e58dd507a603dc6584135809a002c278843b026a135422b8d1502d2374cbd2884b10620fac1bd8dce815b13c41f59293112220dc3df87970e3e05ec0c187170a863c2c056944f25a505a627684ef161d04d6271843a80b704d4026800b09e213b427784eb02d205ac6eb8aed15e62bc44878aeb085610a4201840d1b9e377c1f8855329ce1bfc367805a82d705a40b581ab89da1354578416b82d213ac579416989da13ac0b484e309ba31720b4c135009a13c42758dd702d205ac62b84191b9e100c625416b826a375c02684f109da06ac0b5815718aa106462484031b9d05a609a8dd7009a002c27884ed02d21fe40d5816b0322055c62a842918920b742068dde82d313b42758f6d18b904d6005845b02e2002c2ac928108b2006409a416788065e9a09ac00b08b6156427884ed09de13ac5768af315de2bc423b83c50782284a05dc4ed09d61bbc269405b887610d43fc841b08462bba026c04d199d01661e78205091e1434bf98856809b33ec02c8cf31032216c27784eb0099016627784eb00b2216c6798cfb009b0134247405980b633ac02c8ce5008602ec67a8ca919fe168400585530f765f240e485490c2e539c8ee807b038602fc2ee9634817f16842078852809b0164672804307aa0f3c64b804d19cd) (q (ReplayFast.packedGroup 6 0x2c0402e8a2d0436220c407895b00ba28b44f683b1042a2bec48a8685025e1d341b9974d067e09cc3a886d102f21e02139c3730e9a5d3419f84f902062b041848a7c843701745168b010d0a4e34a0b948911c50856063930683ff5e4c0d8979b0d0a04bc8bb916d028226dc22a845715564f1c3db418595d62c0c02e8a2d03fe2a540c28a7c83ff01745168b0312b620143fb88090fd61d6c57e83730be207fc4c48ac128f6077c972821504462b4419f93fb0c9e2bfa0ffc1ff04035dd456041ff81b617c402e8a2d12b620243f5979315fa51ec0ef92e503fe109c256956a83ff1d6c0d888db0c9e088c287417b8d0a2454214875916020aac46f941711c60da4b814159833e031c4b292f1137a1c543cc8b05107a511c4f640d984460b5497281df16a651ec4f68afc81a3061c48c40af8d365822049c9ad087502160d7812d2b6501de062807680d71e746d0406789962e2a005c00b0eb21a5413682cd0c3609943068233047609ac057806700d6485c86b8f6f02b20d7c04284290126034421380d902f618fc224417b84ee169c23340d98042013c301853901cd02161af80fb05c6072c18b8241019e497483d914304e6015a035c067047e186c6de4067815e183430d8265001609b403389a500d603ec042829280d7186c00580af2932183403389a50d560994136802101260a4c009801f00d653d40fd87132b62055c0d2837e80cf5264057861b0cbe09ac3068265059a002c3ac831f00ce03643bb8277076e086a06cc0930d56008406c84270cc605ea033c0930d56008410081ff0cc6019a18fc26504da03ec18f808504010c7e30d800b293209b4171827701f6197c135823b059a0c5e0e58cb2815f09b4057842905c60512057c60d001609b401080fb028a024c02380ae810b01ac04294f485f75efc83c42e381f62b640e596c6859b186c160c66706561af2149c32503f909fe13281fc80cf019c0fd817b084d08a63a4848284071d1c31440dda16a4232005c75904da186c00594990d6e363c0e380dd262253d206bc34503c9002e30d875904da080c06b872b0d0a1aac0e380dd1ed6002c23340d78c1a186c06b826d1b1e1d6401086b70cc608a436a91b5076e551c13f83c901f509fe21483c50f3508a630d87590d6e199c135823b01ae11d46c783b704825be4b8e8a7a843708ec65942058c1a0aaa101c671209a05120f5c44d082d074e90e83d51de9073e4d7908c838f1cac34284fc838b3df41e98e468387171c38341ab80be109a0c4cbb703d629820c1cf1d12e612142458c7282f70aac1c4846e82d700dcb7741698082223441487bc82cf29cc2608a7882634b1485f409592da080203fc4e702e23d7c4798639038e0254149828f002e007c03f40958c720b0c04a40eb848a03ac17d41238d0a0b3204ac1a5288a4d9c479943526d202542db80470262018c17e4003800611f207ac003252d02ee0018888816f000c44340b381663bec15c8522811f0de4101407f825a096a02ccb2f225d013605b80ad076d00be60f89c1267d002e27b94f48007000c017856f001615342c3861b005f00bc70e4003805e000c6f5402f80fe00bc021808f07aa13bc275848f10b620641d4854100b2013411d823f1ab5023e02c80f5095e013202cc0f5017600bc03f800b09de13ac2a48059198615340b38cab0c3614940478ca50d2a048c42f849082cf059c02cc07f07aa01620b3c0f50016240466140ad81e6008402380ac826b026489e40f58176363c02640bb800603d46d280bb196a01346f890cb1ade13bc275823b0eee2e8c6a1812b13da081c0a181b1170d03d60018df11202002a05dc00300fe01341ea80590476350a03fc003009a002c03f94991b9502b616f96c703960cec07d407f80fe01340568d8f196102be50b96c6815b01fc017804d001600d46ed856f015a34fc05786b31b460acc106823f038a00846ef8d852dda1ed494980bb045102be005861b011d00be026800b005e526468a402f809a03d409a8c9d07aa000c68c802f087a13c4277816718a6106468d80af188d059e09a8c9d07aa00bc27884ed0ace04d464e83d500063464017843d09da106468d8167189202be1fd80ae82cf112c017413580063464353804c805f00bc69380031a3215bc733980d2fd2341c68d979b008a0dc49c48d2a805f347427784eb099a32741ea8d27005e23bc246408f8a9a15bc2c1405989de13ac73694b8805f13b4277885710b6211c40c84430a220ea2001c0031c3a00bc27884ef09d6016202dc04103ad00be03f80031bb5001620786f9058d000e00580050c6e000c006c61100420c7c00685270ada468c0b386f90555003618f854d263200bc13f40038006388403f8ddf079e013427784eb001a331c8658d7b1b361812006c0030c423882002c003000a0032001c07f000a013402d81351ba6382c1e78003011e37dc20384411c1904d602d804d219600140058457026a15040b48407015e386c6ba8043079e54b430241698016115c07b83b10e3e05ec0c1871709de023c2dc8469292e10a45328c71289e2dea09ac00b08ae01fc27684eb1ada375c302882510de13443778db480b701fc02d8dd50c4232c202dc05b0a8204d4203808e826b016c002800b099a0ea4409881f0c4e32ec22b8cbe815f002c68e84571a4502b611d804c8153) (ReplayFast.packedGroup 6 0xabc10e40598cbe01620f6c76f1d5203dc8d9861b0ee61dbc7548435087646ccbef81b12db6161c2c58ad92eae15b43ad82ab0ed606ce73f842683531d6c2c24199a2d20794107406d80da40ea0c6c045134105ee0218041117905e60d8948e829704bca16401980322cd2091c751035100665d181990d6a1ab435980190296153c940801526624eac30d856b21c2161c168824302464cec0b4c2230769048e8da822f04c6098421d812309aa12cc2304123a1e210d200cc54f2502006400981690ade578ca5781230b1105a6480814b0a9e4a0400c801502f22e8c3a882d102d206a436683f882f3052c4fb4169884a14c40d99423224e10d2033c25716fa019c5c8415980d2498209cc2b905760872089c0c10905040e1bf81570a3103ce06280e9277650da054c113015203cc9988f1481e702a4a5a904529321af408e81ec815352d406c810308b61154a7280a90a7a03ca081c103027252642304139820603640e4811301ee2654a5a85dd1ea205a46b880a8820703640898459015252d408188bb01ee52d43dc889323723d543748233221642fc301806c822703640898459015235340898455022604e4053877b00dd04e6548933120e21154206906c822735c405494b501b246b499888c720dd040e54891be81e7010415f81d7107246b2054c0a90ede3ab454891c301e63dec09c40f38ede3ab407b80a901b24114839804101e6180c8d440f38392286c8de80f32b32470c2368d2e81e746f47ac8171080601ba054d1c101b211548d780a9031a470a054c0ff296a3ab42a7933120e6010430d852521a602a43de87ab022903667fb817b01b23fac26193ab2662153ca5a845b0c363c0c2928fa7128a394c504821d1fe605e47dc86250a8e57ec3da87bd0f72207c9498795112603cc7fc92b91fde0f047f683d311f103ce2d28695143623da06cc0d91ff2040c0ac40d9828a05ec06c8f0301e63fdc22090cb0c3608cc5d1843504722aec63f40d98816029c7f480d91f4e1dbc7298ff70c36162c11c81131fda3fcc49283cf2e0e286c32f928a82276034b6d8fef0a9a164c7d3821d1436044a06cc0d91ca63fdc0d3c0f70092154430d85252cf2162c04382391e9d036601f8ff70aa2186c2c3856f1fda0f4406c417b82f63fdc3b78e53034e2e8a0f4d7d10485069e07b8185af2610ea0bdc61b1fed05e62a78525296a4b220acc76f1ca504e60b8806e82070f0c7fb40d9847a08ec1188ff91e063f1c2a0862c8153150c05440c383c2234c38e82e8807300fc01c80451c7501be09c80c315ba01bc58080d92dcd030e135810280df04e4081826d145a29f4061806f15fa19cc57580790bf22b741338a9502b22bec1d983d882b310a4081413980de2bf409c80c2820701bc57e80c3020604e62448aea8207030c58180d900de2bf43398e75117e203c08182cd15b9040e06c895b0a05036608180d91581040e061830d14f9036606c808515b903660ff80c280df036456e821b01862bac0378b0101b250c456e406f818603640378adc81b30c5c061827315d6030c06c8b01034209f41498b0281b306d406c8ac10d2204e4061832128aa0b3498482671efd036657580c300ba28b406c810315ba29f413381e900f20c3454a8b0103c210a41088afb0f864c2cbbd410395d6030c037830b28622c0206cc0c30cea2bac1668add00de0c2cb118b008187040c18081791606056427d8b0500ba0c94195832d14fa2b045558add1146030c4048afd0fd600a4b428201152a0364568410382b205e4581805d145a29f40c28add02062b04184817a82072c140ac818515ba29f402e8a2d025a069c1878aab02060cfc9ad84c32b7e5f8c3338910834f05e45818159030a2b7402e8a2d02f705ec0d3420182f22c0c57d85d702b228b40d08338830b08e4582417984d62bac0bc8add04da28b40ac826514fa2a5403c881482f32b740bc817b95d605645828485042a2bf20bcc17915f6179c56e8159160a0c04575848502f62bf20bcc26d145a056456e8a7d15d6031c3a780792b26261c242821b15f905665828b0102b22c0c0bc831f15b905e60ac8a7d02f20d4457d820103090d460ac805d21090ce6184897482b329f402e8a2d08522bac57d807906722a541338add02b61e6409b883d10160564100c3090401056602e8a2d033e031c1c181590e2a4f2c57e433988522bec5758a7d067209ac56e43398bc20174516807906a223144738ac0866f1c64b6e431f84722c142fa82cc862f09a451642cd84e62bac581805d04c228b454a80c52e9e5d2c44f81df117206dc57e906115821f5453e427395d60c0499c8b0100ba28b4149827316050a4e0d0826714fa403c54a42738e8e0174516848b28fa21f445092f904c22a5210dc30106e62bac10a8b0500de0c2c1888b0115822aac245869119c60cfcb71421586e6008409786852f3605e43ac86bb0ce218dc19c8e190b02178c16b89532ece0aac19f81b107122c04471941883ff0c5453e406f80ba28b40ff842915f62bac037815900f229f2037c301061601bc56041ff93962c0c3a4805d145a244c48b830112b6202440588b911425d1c38e85d50ba617ec34f853f11b62c1c32586eb0c8e2aac3d897710f5a045c8044179960607fc061c05d145a245c575817906020cac192895b14fa2aac0618ac082f3))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc33c875304dd070e26191bb0e1e5cd403f94451e6e500c152823b169603645f0827d0546101c89c41218186019c3fc905b1681019e06181cb018617f403340c380ba048454584c91506048459284c3151651445108a79033e125406197930362088409f8a870b66070ca558f132dd2202445c81b714f5070e53c8a731f7e0cdc36941218242236c54241219e62130c02e8a210342070c09f83710b5e0e045438a7b0242592c43e88a106d50e062e5837189863cc43678ff514f62a1c2618f3100ba28840e1813f02421a74387436b8bf62a1a0e1c65f08c2113c02e80210d9e1d4432f812306d61a0c0e194f921ee1af2090c12109162a140908695171204bc02e848b147e130c98881a5029601cc0a1806706020dfc072813710160d4c1b8804c86ff029c152412189865e4c46d81cb027e122406180e109922a2a070c1cb00dd030e54085c5150501360e58b6305ee18340e58265175e048405e837f014e017452c81a5185e03ec03c80c30bfa091c026945705ce4af404381ab0c0656c2061c0c5180a2b140f082110f921f0c3cf930b0fd203840bb80c286ff01740e5843b001604820c0d45b0efa14ea090cab702a608bc55b934b03960dfc5eb831d180a0144180817109ce43140d294ad1882597c6218181272e306c55b8157187a1b2404e812103ca20ac29094e500e9048633a84c30c8a116c34f88b5116e1fa445681210de216bc2da961109422fc21bfc1cb034a4e5c0b884e7184a2adc0ab8c3d1836130c4928301185e2d8c1bf8c43052e1b246208d912cbe3e7446588cf1172200c34f94952cca19bc61c843d26a10dfe55b934b04c624940d2917701ee00c45a98ba486f724a40f2427988aa4cda0a5c1570295048613c81212bd90dc60cf8d5086a709ac17bc1cb05510bc607b858a850b0144adf40f181e20a120c7c18f05e102d634180b4837706ec22341ff83fe3e42158c7f5056100e636c80388247197c091416ba37601fa022c04502d5029609d80a4838b07147ca428397ca49720e7c1cf2145068e14182f682df05bc8e040239672008c539416f9e4a42c20b6c23f23e905568a896dc827f2a2409f81cb172904fe544816d173a04fc5cc815504d209845208b31034217642968b8082ab05b45ce8b6702aa083c1ac87a11701055609f805d04de2d9c5cc816d173a2e0426585b30f42258470f8b8502aa088caf5837126ae4fac55b413f84da29040d0816d173a2e041bd887d026e09ac5b3838112a20994598813f10cd05b60b781a503462e3c0ab84df02d9068e5fb8b5b029e1b2427d826504c22d9c0d1874b17020dfc5cf88df168a2e1418083dd0e220134492416f80ba06940b78b6704de185c1b48b8116b60dfca0c83532e4e083a0b7cb31148206841358757173205bc5c08b8f266a222a1bfc4c506fe2a221c0c301170209ac5b388df098a0dfe2fe8b8e86f71d04a39437182aa0a0c46e436fa3765cca1b4d46d00fe3f6a1b2c65b00c24dca0a4c26b02920514054904529ca30dc2ac82d2829300640a486bc86c32a440a2435f8c2e0aa20e3c1c70d6d02fe20c80fb06ea326c2848507017d0d4615b82b51f650d2e37b8f94813b0274ab58242868f067c511430396762d841818b4e850f0a1c2724339acb20e2a0aec4652b6103de30d80f702ba1d6c21d422b848206ce111824282bb03dc0ae861b21c22b64327843507f208ac33186b32cf25b6c0d9422b82ba03dc327861b21c22b641fc84350456388c35d8e7f1d1d08ae07b80870c3624f40ae979309c25dd432790e115b20fe421a94b5065a42644f6802b08420b442e0822b0db9057630d815c84570d1c63f403984560d2a019c0391a2e39c40198f18863f099c137403dac5217a42f684a4807749643fa82b1296a00f47d8803b1e4100f6020803d1e190c5e5258a45090a2922158cf071e3200ec7d542738c2e10d20f8c743070227920e0c53716d500c607b82b104c62b640e086a7227a399cb9e8f65017247848e7865d23ea00c49668813103a205c94987972b01070602b813b027a03dc1588263174a07048e7865d23b2010c1d48813103e07c41718413270d07c602183a9102e224c40e879710264a4c8fa82431eca07c495c91ef23c24a7c2d68512838304ec09e80f715b2021c13180492b46070485380510632147c290805f183a118c8f889ed28ae1204197827304d610d2158c263047a2fac7c242af881a01ba131c05d04c603ec158813d04c60abc701430d9ae21af2158d4b500964cc4940855902f9098ea728559296a4cc40be82b10096098c174c13d059b017410542afa9ca1564a5a933108aa0aba158d4e5083e1c9c398804b0a4215642ae854f257a03dc00f887b28aa193c22982af80ae41fc8f288c723ed05f61698bc50d7a05f214ec05d2f1d0a4e30b81e684fb015c89b82b3053a4152139c73108e6109a133d3390ec20aa2131d2bd035701940d5425784ae01740a280d10631095e0248144845f05140108925008e285a106c3d513a1078e0e48e7d06023e2c10681e284370acc02b420d8c36153429241e3841a072473e83011f16078c75f82b51d7e3abc0228057096e3af430d8ba321c21a54b1994cb2efa102c1fe86251d7238fc7598d6b1d6908560d780851cfe47ea049c05d042a1bf43828092842b1bf4382937484031fcc57141ff8562) (ReplayFast.packedGroup 6 0x41fa08acd6123c100d608a80351d76098c5f641158a8a4cc48e7403586ce085c01a91cf00e603fc204840b07fe47bc8fa91e100b246540c58782806b03fc8e792b5103a1eb401a8114842f19140559195178a1f6a105d4a120fd081e118911083ef0b2c5e281f68323098c28b418b817e25220c3c367136641fa0aed37b052e3824bd9413182620eaa073c05d01cd05360a680e281e7186c18680f301361d649aa80b50d7a085c13680fb00420344043866302b903ce04d80fb0ce21af4826845703e64d543ac80b50d7a008407986d7094903ce4b584e881370d940d8825704da10a4171897904da06c421480f300c6026c12981fd01a2276a079c26d08524a7c0d8818b05c6186c079826b030e06443e78667031e3b8c64583030862081c87583cf13dd064630b819107e230da0c8c18f2956304a0c7c61707e1061e1368429253e0b8c079826b0c2e061c1698433186d03ce0d8825706ca062c30d917504ca09b41e181cb15b210a4171826b0ebe185c039818f0322082c62780f314bd082e7a681e707ea12b490940f382aa082c6138c2917563d341ee80f284171d244de8965018a2eca0c8c13f16da2d7c4af8a3c831f0d940c5917504da10a4171826b0c2e01cc3e796ad14be31146138bb118121784462418b836210a4bb3884e830f186c35e41858dca45d20b4c7e728de13a204fc18f013e067209bc05d01d205a421d40e981d20c040c29767034a04da0c2c26d01d22ddc0b4842d030e0c540c28a7b034a0e841b78b56830f303c09683010286069457b4169981e04b41809372826f29ec18a8af681d3303c096830126e609b45298c2f034218f461881692d2a141443e8137181e2ddc56d89d700e603a4062818682d3303c1808168830f09945d5418596de3b820b4d62b08ea515a0aac19f15b5048e25684e8823f5a2477740398c2e016409196b300ba047c16780190876142428384e325fe00e2091c05d2b32016408f80192d6610eca2882cf02e200e601c817c823f047c01080590592181c30a85cb14320f7a08fc11f0cb21be422c805d0042116c2aa9797087610d400a9423066a061c0c584bd0c5e1454213411f80ba155402c976b046a5acc21d84350a5e4c4c164866d2eea31fa071c27d023e036415c82a320a5033e02c8360819b0a446d992da807701740c28025804a062c0c84025802e10ac195803b00320c9401080251e2e47ec297852113c20aa2012c02508b610ac00b81870032435c0b4834e804b009400b842b065600ec00c80ab064a0cb402c830109860a3414794e10a6a007c29480e3027a06c4ab182412df211041fd916a804b10ac195803b064a06941cf81910a69005e0aa801f0252196c9888155002e1d6400f865b0252009439a845b0032435c01d842b065658a421f865b27ea0c940b9979b01560cb402c8301098603ec27e9281084e147c1fc8123019e008c7c680cd1565033e4708cb30506033c15d8aac82ab1d6401d842b064a0cac938403b8856116c00c80591b7a00ea03dc265178500ee02e842b0656116c0aa87590032435c02c803b0362072c0558325065a18fc011807b26960d341c8887480f71a54a72820b04c60a9427c403b80ba10ac195843d08b6055400c800b015600ec3ac976d08aa0cb418084c301f618fc011899b062e01e403d81a52896196c10581aa80f713a424a97eb0482106c03d8ebf0b7a3ad218cc3b701cd07fe2a381fe82ab10ac05582a90c7e05520c8c05d03224fd4025831882ab1d6c0d881cb098610ac180805906560cb400c90d708860c94055839d1692055427c826326960e44b7c4155839601742228aa7156a0c041a387430706203441d80590b6610440aa80a7045609ba222c1cb1571110e22081cb14e5110649c8b40887b006422d9628844b009400a822488572cd45f3442588ba1642211c6ab0d625b4c22684da8837090402b42ed85da47ea1f9c3f307ea147c5ff440f817e09da200d3df0bf50feeb9183710b664abc46f8b6887e301a4b1c43ef955a428a083c1070c610fae2a181d681db0bac1c2838701d90a9603482a52076436494d43e984822e921f1c59920e10a6e159829b1fc90f66043831915b2058a1ebc04503ad0d1632a834487ab155c12142bd87aa0af410e82bb1c990af615c82bd1cf50f5602b89e7057e39ba1e8c5b309962d52112c22501a500e601c82408797019cb9443c980ba10d21e3c901078b0a7c0a243c38ebe4daa1decf3519a235421ddc19f146d05ee0bd8faa85af511416b43b396a621044c440d781ae0cba0cad2dd107d022e0d8808a80f70904131405986be236c30b807b2ed617241af81b100ba468cb61928115222d449fa8013079a4e6a002c75100b253e4b248683000a1aea02cc021032a01621d8c1f32e6a43dc32f8f2a874b088c97243a391be2a121cac25913b6023a1c9c1912865080e5a08a3b04062cb21c7cd63268a0f8a1c5c2c3137508de21d887b046d0e06111934c86e30dc4154436f8cd60dba1b8c1cb150d0dae1308bb884070314101433789165a62152d265053f186c17841ff8a8649920c9c1931f3d07de35e820e838713244f2412183fe0a7a061c90b216102ce18a895507061c74bf3406781860d4c0618067098617f479b91bb2e3e1c3ca2297350042048402e807f038620fc19781a5054a08eca2488850166)) (q (ReplayFast.packedGroup 6 0x99409a81310986029c0a5806b95ce29e45718a29091601e4035414b91be2a1454d8a35164601e46e84147826a09b4a7a87770c2e1d4c09a826d015a002caa3887b04d605144fe8ec50cd6035a09ac4e7026304c40f9826d29ea04c43bb81448263185c387866b0c2e33b4387861b04da04c413595470476002c1808ff50d9e19143688753064651144fe832911a211d446d9457082a0d0c10791ef15a62f2c3f993808263185c387800b05ae5114010816b26ce23cc05e826b026227f441f825b03f61142098c6172e3d044e30b86d11fe902b608980ad04d603d60e58ada815b01f4180826b029501f6089861700ba04c41358a53185e02b40f98325063a18f45e880f518661d4c1b48f3725f609943068c19184e30b45d5814f0d9213140628b4524620f741ff80a7080a2fcc55b80b900fa574c15c908681eb04c4135811303e60c745e883251862017452980ad185e192c9c08c2b03e60c7419281a504d61a24a2b8d8f272e03d2098c26b15b6044e089805d145604c446d811302620dcc0a3831d267e0c9457b80cb1552192c0cf875f26d6088426181f115e104c6089813515e5044e0e58135028e312c0898c65064a0c0402e8a6106e618f4098837f090504c60e5813500ba04c4530411383960c94631830100ba29840cf8d51100e22b418e8be306e618f40d283590c96070c62e842f02ae029c08989da82630314098414783e604d40a3842915e5051e09680fb0362026c0a3413582aa237c26181350c2e0174010815d02da0be43a982ab0d9e124c575416d8ea6185c1b4860d05561b2c0969311010e2344865817082bb055446f84c3026a185ca22415586e60c040a5c0e90c3641a209ac14b0b3a032c27d888f2dce04d40c1814b025a4c4406588df098e130c44794571b1e3db4624414b8296032c1b980e915ee237cb73848713e62fec577414b86e629ec065813502960c3c4f98aa928322614432414b826a0c04010859d02aa1a1c0a5415594f60c2455f414b8eb21afc27a85810afe18241c482c6826b002c06588df111e130c09a8f6d15d504d646f84c7111e3122098c265176d03d6132909c8197032c5bc80f506020c3c07997e317d103d662880cb0016045463280f511be318421785f2822b072c57c40cb86e603a457c80cb18c22f3407acc5129fa3192065caf918ce0dcc07481cb18ca5b9c46f88f10986052a058c61709ce3fd2056c1a102aa072c61740a3878e26aa048c63904d20c84b50808703dd01fe15481cb15e9010e02e80430c2e016418f404380ba0984021807e811b185c16e407f80ba09ca021c61700b2010c388807f29ce17bc169407f80b201fa021c059004215ec5a98339050e010a03fc55305a5010e30b843b006a45cc827403f80b201742804037803200d6046807f006e029c056919500b247d402191ef006a473c205803f00ba235c40e8797022a016412180a304a655ac3b582f309aa08da046c08d006e02b48ca805923ea01fc01a91cf08165be4b8e820a811b02b48ca805923ea00dc01a91cf0816062c8fb807f20fe531c20a80d500ba021c1be803080ff02b48ca805923ea00dc01a91cf08160234ad1807e811b00d4b8e8037006a473c056919500b247d4103808d081615044e4407f831647da021c4c3008500d60218057006a116c8fb4043806e029c056919500b247d48f78171055d00d622a91e5006a231c83f403780ba3d9401b809123d23d9402180ad232a015c02c91f5239e150420391ef016247dc22b91e500fe21e475d407f80ba02b48ca8f65006e015c02c91f50086473c20391ef016247dc22b91e501fe581c04c876b071a08ec2a096c7008e11fc0ae807f0fc102c67b291cf00ba015c058804708fe061a058c057239e47a4b4f8186808700dc04c80430ed602b48ca823b20fe015c020960700b247d405891cf046644441d581312c66531c36f91f7052e422c1c685732b5e4c0420b8a4d082647645d290cf21b902c602e8091006d010e02e8037008602461318318808702b48ca8037008608ec83f91cf08be08cca638941052e422c1c580b1026a5be2021c03700ba47dc0c5831908cd00de02b8043239e08ec83f803708b647dc46381d4806f010c8e78263015a465402c91f51d7608ec83f803723c247bc04881bf23ed02460219499239d010e119823b20fe02b48ca805923ea01a402b80cb0086478488880912c6647dc1d594c702621de44098457054e1cfc948929323ca34d446083ed093e127419e87fb25f1032e8f79111015a465402c91f500d247846e180430756204c40b92931126541c1f6849b09324a4404885410b261de46828d351182175c37380cb250a03d4452889b108a4c2c3fb940d04a2520431581ba815b05b4056827d239e015c18081450316399c8fb8ba5058a360c8a3416d80ae41fc15980ad04fa531c8e740ad80ae09f48e7816d08163d940348099047641fc159840723de150418091e902fa083422b8ebb23ca02b45d2939e82db09f48e7830123ea185c152816d1eca0a8c1ff91e10b42373411e817c854b09f48e7805723ea08f41f3907e854747bc13e91cf1eca05c4204806e84fb098c2164217827a17041a084788317015c13191cf0316085c8ca805704c6473c024803500a247941278191046202c47ae421780ae098c8e792b5103a0adc666418bac66) (q (ReplayFast.packedGroup 6 0x130c13583010486099404e810d20823c9c0f2978508b619749a5803106de130c1af808f17e23c8c08b92a9247d023eb918c2111be2eb2018c30106be02e4018972280cb01dc0d2808f00ca01ac0b2836d016204a409783cd0a3a14a491283af20f102c604780652622072c07d813b008e0cea032c08f04d6072c1af81a5272e092c862944b009201944fe9155016207a40ca40b1834a3ca42bc83cd0a520bfa047c1cb01f6179c04780b1156e0e4c28f94e5269502c60478077034a013c137858e811f09ac19781cb01f6179c0d2808f156e481412581530726109c2d480b11c12515c900408f80ee04b40d2826f262101de0b8917d02a209cc03b8063048d01de8be81cb02e203ec0a885e704e601dc0d583b680ef45f4479807703960a3c192817100d602f407d815102a610648d080210a3e14bc70494e5026101de0b8800b22fa055c0a8817100d6029c047826b0602072c1af832f052e01441328273048e03ec13680731b1e432c0d582e907265e1406f863d053200c406780cb175649e403b81f08197032c4478596819f072c067804c81bf2e940908c8b022e21fc90e804125520faa067c63d0311024e30e8204811f0694a1a404380160a72019c23f047a010a017c7f301be080200dc2cb001b0d7c00d800d0c2e016401794870d0653e2017c01b0c2e162a00dc05904ce0424006808f00b2006c0249269046a003402c86bd00360d7c0da8617005e01fc5e88b77040e067c03996e9101220343e2879f25e22f7c97281df04222ce2017c05906be033c0179175139606b2017c00d00b21af41af81b528561b9200dc23d001a033c08080590d7a023c1308235047e00cc93481f7041e04740eb87bd103607b40178b77012641f400d41ed8d7a3f7c13b81ad257e1b940f6919f2be63aaa006c05904ce00345d0835e801b185c8eb85530c2e01641af8c9529ce524c00689ab02121ff41e441098c2e11c2047c35f051a0ad408482910a5201640d8808e851b0ad4084828d06be185c0da8471074a0f22047d363268a023a0dac1b5056d0426084805926e60d7a15ac35f03620ad215bc0590ec64bfa15ac03f05ea01640a14043808600fa157cf55221e3e52153d1b924c61a6c92b42a5806e41d2145c28b17ea42da147c31d03e50636146828f003e55c206fc19f01bd05ee18d826103f901160c6804502f50a8e1508fd8853b02b44fe413580d2496a02ec05d0269027e02e809e831301740c4429b80ba0eea143c05d07b10a1602e93dc80e301741d84021804201c201ec021007909f602e843684e70084442426f80ba0b9a12dc02104b509b602e887a81930174064426980ba23ea129c0211d19021e02e8086814b0084052425180ba31fa11dc05d268d08de02e8a26845f0084379420d80ba5a1a105c02105bd081e02e8a468407017451041fb80ba29420f8c05d14a507be02e8a6283d7017451e41e380ba28ca0eec05d1485076e02e8a2283ab017453741c380ba293a0dfc05d145106ee02e8a368373017451241a780ba28aa0d0c05d14a9062e02e8a5a830f0174518418580ba28ba0bec05d147105b602e8a5c82d70174534414f80ba295a0a5cca1211d028ebf88864803b028c00e414797c20a6c1f14121a06240541e7901c81af098c5d2404980920a7402e8e59257a2b64043806100be051ca59934303ba08c429080d70b82052c0e5814f02422aec0b54121a68604820a7c14b0396012495e805f01ae17040a381dd0a4208c49a194b300c201740438ad91cb20c840b5414b80924af402f80d70b82051c0ee852104624d0ca59806100ba021c56c8e59053a053c0a5832106a605ae231846723e212ac24081630e5658020a7c049257a017c06b85c1028e077429093432966018402e80871cb204c4baf91f0826309ac95e805f0b8201740438121865e515c8f840d78092051c0ee8521268652cc9e392bd00c201740438ad91cb208f414e855b04ae099c11781b1029e048409880d705b60bf2090c26701a202b41488121133e3b5a0a7c29d00ba052a0a3c05d053a014412b82670362051c0a5c1350871051e02880d104ce017456c822f028e0a740a582c5270608c41a4814f034e014402e8e590cd60574789917482bb219401a414f80a23c4c054414b80a2095c0d880d1208a183430e81e500924af4030805d010e39640ed814b28ae5e241a2414b80924af402e808715b248040d580fa828f069c1424131a78e017472c93430309035e35e805d08fe45d40e68c0d20ee3f741898bfd09162f6c375925c81ab00d409880d71c7e0f1c75f839d1746186c0a38e6f00ba035475381e3056a052c47483ff029d035671f83c7028e39bc11c805d00b2531475e80d50816090ca6382530579035e1e38ebf028e39bc5d1861b047e3af40ae8ea70d6a1ab406b839d298e5c341fe810503d63aca0aec39d00ba078c15a814b11d20ff40a7c43508323aca0a5ceaf020a25720a3c61b0b1608e402e8619086a04d611890e88263006475740d7857e015a003c59503721ecc3d887b50fa6001c1f5409f84a60bcc137831b070a0e1c8648575013d01ae09884e100d619ac99081350cd61bd4136875304d6002c43d9547063a035a035c26d04d6002c0a38265026a029c0a5814f00d605561878311027d053e1078aa7062a2d042458202829709b4135800b028e) (ReplayFast.packedGroup 6 0x4c005861704ca18740a8807d053a014c12190d10bb642941448f6f28ea0082040c05100964cc430d8013083209dc14e406b8016185c84940678912277202ac067074629e2025c00b253e25e407d802d00a208841f9402d828a004e30b810d00aa012c035811700260f14049401384d6045c035810d00aa012c0098049179e00b4132861d0c3629e40058617052602541f8800b0c2e1dac124402d80e6043403580f3022e03a40408bcf00920154009804b02aa00b418a848b04ca080c40a8a70805b083c09f809b0016026401682650c3652a41494099827e002c04c875301be0a4c13282d300ee025204cd6d516565062040c06b013603cc0868b23062a2a12035c1170016043402a804b0c2e01ac036c61b07e101ae03580fb0102107404c85c080d7099408b861b021a015402586170ebe4dac214800b041a17041ba83f080ab186c13580a301e64af403680fb00d6179c127805500c6012400580810bb655ac05780c701d230dc645812105260acc53940c78c3a021c8ba80ad14025faa057d2bd00aa01b407d824f00d602042ed80a301e6185c024865d00c62f3c105829703463c4c0c9917511fa0362040c0490101028e03680fb257a017c03580490b82020404cc1330bb50206005897880db026c95e805f0b8210a43af936b06ea002c02a861707e201ba02ac26500a9016e60b81e480ab2f1c95e80630092016c03680fb00d60154174816f01e602a40578af680db2f1c95e805f0092002c30b875f01364dac0d8864f0b82009414392770539016e5e392bd00be0124005861700b601ac07d875f013609ac9b581b111b6193c18085c1004a0a1c502806d0092466c039819103ca2a3411d8dd1021101b60cc826280d7179c0d5405ba9ca147c5e392bd00c62f3c105824f00920fdc1fc84290ed20ba407980a900aa05bc4f780af066e2c8a02ad4e50a3e2f3c1fb824f257a0ba40a48049015203cc10583f90ed210a429e8bc700c60154005813f16de428c03382af054e1a4cafd84550f6a09ac5ea87c114f20c2c0fa400b8016011c5e7810d2a29002e30d800a808711d4b8a400b828a0c0403580a70c2e09ac005829700a20cac18e8035002e2434aa28043009e2f1c94080e7050a08cc0f2851d0a7a148404495630bca0a54198805b00da10a427488e302b229f202dc5f5010208642ca8d3525221f4c44b87b52f2242c402d821c80db04fc1018a7f018e08a453c4043828a005c01a826b00da010c20780990ed601ac4328233014605a4214930c808701b40218145002e00d4005831d00a209ac180890d00d608cc13281fd01ba1f9c051904f00f208da06ec06b261a10a420c88e32d125bfc14c40439d9201ac0a2826b0016014418e8035002e243403680dd0132047c0218aeb10ca101c0b0876b04664d2c1a7416184fe5c52021c06d028a002c0288017063a01bc203840f0085047e01a806b028a002c028831d002e243403680dd15161bbc53d840f1ddd037630b808114f6074c775406d8c2e051400580510cba005c01a829704d601ac0368161209e037419883d70f6a4a4408f8edf269208cc7484161828a002c0288017121a0c7408f80818c2e09fcb90406d828a005c03781450016005c0288081052e185c32e83d70f7a047c40d806d243a59d492d411f80d201ba040c145002e2434005831d00a2185c13f80dd01025c8206ec145002e002c02881cf14f5020606e806e800300040404043a76e047a005c00b028a09ac0358689274a010c01a82412fe213a2021c14504d64e94344934b008601ac233803701ce4d0c0e682410c02238cb8a82332b4a0d22021c00b028a09ac9d2868900d60514ad58043293209dcb8e8475039a41dc1d68c0c82670584ab54111836205e4ba140d38c2e0f4c1e0923281433bbc1e9925681275ab48df80a100d10196b1b80a1026900ae31f8a1b011e0a5c015846108c604ec5e7865b00be019427b92e280cb012c12182170a424a02015c63f143605cc177808f052e4b74049813317f601940de964f0056363c06981b308e1034e047875f07a9024e96e8c990db6024c0da40658c7e044414b92dd0c86286c0b982eb011e04cc14f81bd0abe0194238822301d6090c02380d280cb286c14b863f026606f40b992dd064a1bd403282d882e7286c14b8173065e07b40f496d683db286c14b832f02e60a4403a81e9804a11820dad5eb08e106765e781cb25c5064e0a2829f032506560f98862832702a48cf418993960d7a054c0a90289060615f80d882cb186c30c415780d2064c0ac84032489054e0d887230b524dacae385132fee06720a8cba304ed04c61d28470823b0e3c2b785770d7d0386070811c825f077c1d2411d8552045e037810d802e07ca084caa7020300c40f940df8c360aa2067c71d12e9001632f800516921b2c36680cf04a60aa2067c65f260a001602c86170009032e1ab81808117072c04540bd8c2e3fd205cc26b2c5902c630b8dcc813b185c8d1408f852e003203bc6f90bbd01c600b89010b1600ec49e82f126225fd4094907880630bdc00bc03100164314988803100162adc30d815704960694902839f0eb201dc00b8071039618341f280fb05f61aac2118457071a4d44213933b1ac500c603b81a5006209bc1234031956e055c0e5835f00ca014486281a5272e03ec18e829700ee)))) (q (q (ReplayFast.packedGroup 6 0x3bd414b8e7701fa0324244970c81fb00f45d1800b1d9203f4998845b1dee39dc73084551dc903f6049800b007a2e8c77780f51dd2236c0e58ae1022a12240648ef500b206c49848ade8193038446d85b302f230ea01ec03b001600f4764406180b208d43e7935700a500f6005875b0126236c8db80e1015e3b2c2d98ae8803b36a404d400b8126021c00e977511b6002c01d875b0092014c070829f0b660b0401e8023001a28040a5401d979e2e8c07e865b037a0ee402f809b003a018426a83f90e22014a030c65b00c22a440d881cb059a03240ab80e081fb058c5d18049211a40540208059243a06c4043809b048a05a401183eb29561ed43de92910f56046400780fd2bea455c939911682d32e8c80a804906ba42320b1c1b1039601340c98143025a2af2049c1cb0125044602c8188809b04440268a7882c324c404d41598cce008a0aac1d324b5054e16592690045005600a90710302470a0a4c2c901c6008a084c1e50045037611c8ba28133286c1698023804a02640118109004a02140e58123041e054c0a482611519008e01180dd004a02660e5809881bb054c01288db001a067c1b98155041e2e8c7ee8d512122202406e87c500f22a3c10981cb014e072404d822b006905560a9815512b6202c450802511b6072c0058dab00dd0556012830903965dd455141538202076a0a4ca730faa2a8a09ad355078e5cda099c40b2e0d04c6bbb81b682470cb499c412180d242ba08ec19705d904562fe8ae681ef072c57340178d2a00141208239002d007611389d88017045400e80f700a604ec195832d00761d6cbba81cb053e002c1f48043074a1c440a9896880172f3c043832d2f261d6cbba81cb083e2d4c826842105561704258800b02c503de00e832b065a01640d8803b2f265dd40e5811502f2014c0a093f50256010c2f880f70d8252bc069805d04565c7207bc5f104ee1c4431a82d1044a1daa00ec1450eb606c400e811d0092048c01d81cb022a03dc8ba8c8b02420acc55c4123828a03dcadf411fa67e00d208ac111022a319208bc2450135044e03f8b7904ce0cb46338321182207bc3ea836a822313ec012400b801604c204fc00b013d01fe005807e80bb002c02e403b801600ea086c00b053503ce005837081d3002c0e040df801609f206ec00b13f1034e0058268818f002c12840bd801624f2057c00b22b902b60058b02814b002c56a40a380165cb2050c00b1c29026e00584708133002c55a4095801606ea049c00b15c902060058bbc80fb002c54e407b80162c2a03bc00b158d01b60058b1280d7002c594405580162c9a029c00b0791012e37580348087002c1da402d85d60632012c00b0551008600588db0551005e56b820e8027004cb9040159ec20d4485940138dd6030a005c02d0026005c00a831d0c3600840058617022e0fc403d8024802f00b400a832b027e014c00980430912122c00b8b7f02f22dea00bc02d002e09ac180804b08520152025c01500a6004c021802d065604fc244801701f605e45404043805a005c53d4025805a0054028861b0042185c0349720803f05c422d81e4802b01ac005801f004a09940218bc708b6005405e811300ed010e0098025003e09ac30d80210016185c123845b006a055c27c40258042002c30b806d0026099400f802d04d601ac010800b00de4c4434481a5084a029200fc013003e186c010800b0c2e5914021802d004a27f416a801f002601ac30d80210016185c034928d24ca5c84175918b2bfa40ea021c02d04d6004c01286890086007c1808054804b007c30d80210016185c025802502ad012e30d80210016063a021c01f002600b4135861b0042002c30b875f26d64e9401283f0803f004c016826b00d6014c30d800b003e13ec3af842926d604440d8860d24b24fd49d2802504ee087c34a8bdd07360dda00fc0fb0c1a004c016826b00d6014c010801727ea4d2c213801f009627f40c18f2908aa1a4430680431736163423a92ec808701ac30d802d0602010cb91404b805a005c30e861b0042185c01290d707661c1c25f8080803f0084306801327ea109c01680170c3a09ac035861b060201f4192804b0d6e071c340801f0522119c2618ecf1d0e097203ec02d0c1a09ac029861b053a01f4b4f408191c6076203ec02d00fa27f4018804a80fb10a4029802d00620c9427c833f1ee2060a035c0e1001600b405580210c2e01b2029c1170c36008430b81348097001427c4021805a00841958021064a014c132800b0c2e012c05582432ad625dc868404b8096186c135801700a6008400284190026002c30b827715d64cfc99e40538042001402585e70852005c0128123071a3782010c04b0c3609ac010808108520c0400986170832005c04989fd00a62bac1e5807d00d609945e18f8c80d72bdc1e5801304ca2bcc5e188df00d609e4b4a407d89865c7c2f9405381c2012c01084190102186c009800b0c2e014c0e283ef1da23bd4730840d0142116c22a8ee50505014e010861b00fa014a049c04b015a0c7420c861b0042020421480130016185c0e2945700a624ec0c1807d0126103477a40939da2028422d84ba80fb002c1e9824d01a5014e040804b0832004c30d83ef00160714010861724b60384206925708b61154141924d118e40c2010c04b0852106420e80810602) (q (ReplayFast.packedGroup 6 0x1aa00ac079002900f604080a8802b00f4011803f00e600540538081032a017401381eb00b603cc547800a80bb432c119804325ca014a00ac03f002a017403ec027006229ea035c1c91639017600a8087039200f40068023064a010c196805d078e42ec32f803100bf08ac933405d802a0a7c01e8023039202148cd4015839200f40068023007e034473f829f00be017401288db036226fc4ed80152d42051c01380e8802b00f401181c91ec200542e6819280bb017402fc29f007a008c0e486bd0fc600940d8875b0f9e26fc191829101c5017601e803f004e52840c98b4d00ba2dda01ec03d065600c401f805e807b00940e5829f007e072401e805f804e29ea01ec1b105a61d6cbba866501a226fc09a87e3007a02d432a403f853e01f404d808300be072401288db039600fc006822b012100fe14b808300d6064c01281b100f2017c06894c72e1a0b8401396ad035200fa048c9311f0901ae03e800b061e008c160806a8107016402f81c90486020c1958027052e017c0e480790562016404881e5078e1974b86923f202a3dd490e87bd09420efc507409180fa026c1118083063a01e41619082811b072c07d4083804601f40e4802b00fa020c043809b00be072402c81b327d1021604383252d4203e2041c02301060f1c845408380fa0724015407d839206bc03e8297010602e4042808b81221052042c083064201f403c81c90f6d020e03e808301b20ae406e8034810701f4040c2ad043501f6011832704cd01ee013970c80f301e400c808d04cd01e61318a9100be072404d8243044600ec0138077804a236c0e5886480db01b415c857c80db0a8c02b405f80b6026c865877700be034c2f8805280d7009c09b405b86a6218a02ac0f300de2a2c541817f14fd000e001805b00d601b402a808107a20772036c09b0472000c5dd81cb153d01ae001809b00d65cc41968353153d01ae001809b04722efa001c6950136000c1a98a9280cf3ec4032cfc10412398202ec12d035e050a02dc06500dd015611c809a8053028c118816504bd004e00996f8804f00940138179005202540138003004a072c46d8ba300b63032014c025004e022c02480030396236c72f809b00160254b6a82230222090a013c0270016026c00180250396236c0148059012a5b54606822300a2090c07880270052009446d81cb00060254606805100b2026c00596d50446090c0d6838102a2039c06380528053009c005809b000604fc01281b103962e8c9b9814501a239fc12b812b0eee196c0148f850d82035a014c8db2daa0264af5822317ea042c0588242804f009404280271cbe008a013c003027e00940e588db04c22c5402a8ac9153e176418281270052078433f87ed0336228494281d4800700940e588db1746000c01380f304c2016c042806b00fa01dc036873d00cd009e01280031746009c130805b0396397c011831311b6017403c8a990912020a03cc1cb1cbe008c325874500f2061c24489dd114e06e203cc1cb0faa043c0428ac280bb2a8458b85d90261016e4e5808d02f1009e00180250396236c1018a8b1cbe09840118a712e9e192c062889f021e5d2c45c8a8103be418453a8675060e411a001c0250396236c5d1809b001601e403d800304062a2c0cf80271f7e413c1c08f1300ba024a013c19f080216cc03740039746009403c803500160c5404d807b0e920d8c0e588db00b60d541ac8023013a08dc11183812bd606e40f186750d8a02940bb8175004e1a7c00188b50bae1fa40c2812f191d009e36286750c8a1924376864703ca09c4af687ef0fda1fac40187c701764ebc25182130baa231c0138fce814b19d400583150e920d8c4fd96e903be20141d280b70bae061204ec3150e92067c059805d8dd6424202dc00b062a1d2404d81b10396236c0be819f2ee62e9c4fd80b3151e26f48488b0d0912077c32280a7018216bc972805d162e08ac2e2805b05c902565d1803480f7002c3a481cb11b603cc0868315070627ec40681df0f3e02540ad807b00160e940528034812b072c04a4079804a072c04e80f300f2025204ec0250ede0c0404e80730396236c0bc80af02fa061c041c06f0ce6020a057c489030d0276039800b0362072c03c8ba70912523c5404093819e0ef2046c035009206bc1938023082a024409c938e807b00f404c406586a6026a030c5ab233d0136111809a8017002c012403dae820522005c1b10396002c039809311b6013407a807902da00f4bba97e300761dd40e18023001a08ec0a780e1019622742d993f5269607ec2e881550ae2007201ec8db0016013407a807902da024c0d880731746062c07081450b660164a47925b09120682005c00b007a521456d403d801600f4a4281be807b002c01e809311b6018414f80af290a03841ce88db15d216cc2fd8ed3114a014c3cf841920860392030c00b007a01840ce81cb00ca0b040064061801600f40708093073a236c04d8053290a2ba42d982771dea1064030400b81ee072c56d80c90016072c5d1808d1396022c02c8065873a0384032824907e20f3c05f923308163df2046cba3009a03841ce8053033a072c0438bcf0092236c04d85f101b602346b186c1013a079c00e8249233a1702046c0db0be20e741a5842708164804046839900c903265d18ee90126051402c93a500a2) (ReplayFast.packedGroup 6 0x2e0008007052e02ac01b934b27ea002c01383ef00860c942f5801716a60072005c037000e4a2c4cb804d26b1001e0118007005d002600090af009642c2003c023064e008c003832b004e0144004865d0002423447e8fb08013026c004832b004e00dc005822300ed002e028809b04864b9404680f080130c7402880632952096449880470b4604ec12d9514800f008c19380090046001c04d8223013e199c02896f90602091c335864500165b540508237033e024a004c023064e008c0288007013e5c8404d82230046014404f80c303ca08ccb7c800100a2496418e94e91f62559485040078002008c006831b070e0e14130837300a2001c16180090cba073c007866b00262704081908d2e42086483183330b2a00441ad8801112a0f8422b971480270004003802300a2090c335800d0586002432e81cf001e0114486817b211a5c8410c906306660044009806921360a041d34013ae4203bc22b940509fe5c52008c001211a01140e783a910261f7c08390a0801b008c00382c3001219ac006400f80020a9402b939320a900360008051039e091c9a5834902b900260118327000e008c02882c3000200dc12182472696039c1a48121067d001e00383270045001e0118007013601442af807503c9001e0118007048a0202003c00304c20144121804f06020c741238565018e03ec00182610486013c1238565001600dc46d8001215e42c4828812121361bac05688351cd205aa000c00700b200040e4800d00120f1c00d400d811e001a004c023000e01640068001039200cc02e806d02a5001e030802d00460cac0088233001200b40038027001e004c4808001002a0724b86807920ae01ec5d487f1072d004eb86806a801f00541238011005a008c486817b001e0c7431a400f805a008c0088035001e19ac0138233000200549a58a76802300240168023000e0cac01181c90486027c0138013002a0724b9088ff026601aa004c02d000e008c0008009009e2f1c0f240098392090c011809f0012000400f4009802a072400c972111fe150c00c80350002019403783db0021001e0008007120200e408440078012001c011802f865601f2003c1c90002016c003891f209100260008015269600240118327013600f446e8023002a0c9c123802f11b6413c01b402f80461914193800b065604fc0798301005e024a01ec009001f003c011403980022b32016c001159a240484540139202003e00081e4801b0d7c46d8001039200e2004c0012115001e000801501aa0ae41508e50800300b40008023007a001c1c28015001200b4027800106424d2c9fa822f08d6025c32b4007805a0004011803d005a00040048007013618e42ac80eb0466003400a930f05d6582c123873501ce037a006c01512b100260008009000e085400a80010012001c1c2811d028100260008023005a00640e48007001a026c12189310446116c0b8809102ce00d2003c001005a00640428022800301c40168013047e013c14b8019002a026c122823300c20b0c0ff831d048e4d2c9fa80e7018e000401a800f01f606c40bc846b045e0e541bc80890a521584092822d0662057c9b5827b0082087481d86eb007e4ca40eb8e4f1cba00243128006807f08740ff87b50f764a4444c803f2df63f32020c1ff0082075c3da87bd25221eac01f959b01fe448a000c0130466018418e802d002a091c07380c727ea4d2c04d800101f6236c0d8846b072a14a42f2805480030a5c0168013047e006403082c303fe07443de878b0f560cac013801527ea4d2c123823301a61cb44fb834f00ce0104000400f802a072406180652e42086402088bb0f6a1ef494887ab2bea003c08d4013802601c6193806080270a5c0168019002a072404d806100b20b0c0b0824303fe496412a822303ae1ef43dd87ab0f162264195831d048e009c01288db0362019c2db861f0002030c00986508003413c00080d480cf015c032904e807f34d49a49244805b00fc033802d00e201cc01681c9078e0262038c067005a008c1e38015039204e402b82bf13cd00fe033802d00e20f1c013803e80e7293468f4071800a00b411c806700e601c40e68325078e005405e80cd020a00fa039c023078e072450d4067805a0f1c03380150392018402c8327063a4d2c9fa90832bd6088ca3482430e561cb4069930f0b7e12041bd402d8106008c0308067002a09840058073261e00b4ad2839f000a00d41ac827715f101ce04180730046024600a81c92df20ae4032c01500c901ce03382610106018400a824700e60cbc00281cd006901ce04181c900c2016432e82eb064a009c0118e6b012201ca041c06700c201640e482c30abe005403ac31d27ea4d2c13096d708c601d4a7480eb2bd60a2c00e84530af607e413a406b80d60824872406b802a3b22033c061013603b40418023002a072403383c7008604e4035802700ae39ac4d989e680cf018404d80ed0106008c02c80150392197404a8073057202740338e6a813b00547de891b1cad01ce00a81c901aa5be47358072812b020c0118061013602141c280150392009c7f8875d00a610848fd409185724052042c1390069020e0308081864e026a03dc0151d9608248734079802a3a72039c91b21a901b614b866700f5018600a814480bb0054030405b839201b201fc0231cd6))) (q (ReplayFast.packedGroup 3 0xf1c05c800900060124015400380b2001405c8117001a4fd4001400d80b200145d183c70012006419287b6800700a4001400b852e0532004c9430045001ea3480028003000483740058002001c14b800b0092021c004802700760c941968043191600c46c7802b000a5a8402f400980620084005800d027a012400382970226022c00580490011002e007800b065a009a007c00b06a60094005812300fe0c8457b81a714f62afc13087d50005002e080800f0462002c0038297004a4fd49a5809b11b605e40d893a50282276c2f580530eb61dd40948d97018e15a446e8422801f000400581cf001b00840038297023d) (q (ReplayFast.packedGroup 1 0x22000c009000a000411c8117010e000c09a80d1000e002a004c00302890016001809902b200060018267000602641e38027026e0002001c059000a) (ReplayFast.packedGroup 0 0x10092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35162 : (runProg 6 (evenMask 217) (s35162,get4 s35162 0) p35162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h52 h74 h76 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R (R Z7120 u74 74) u94 94),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),Z4674,Z7742,(R Z966 u84 84)⟩,⟨Z1932,(R Z5598 u100 100),Z1932,Z1932⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6619 u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R Z165 u12 12),Z3763,(R Z7246 u94 94),(R Z165 u12 12)⟩,⟨Z1260,(R (R Z5067 u14 14) u84 84),Z1260,Z1260⟩,⟨(R Z2240 u108 108),Z5823,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),(R Z6776 u52 52),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4134 u14 14),Z7413,(R u1 Z420 1)⟩,⟨Z1394,(R (R Z5161 u14 14) u102 102),Z1394,Z1394⟩,⟨Z2477,Z6098,Z2477,Z2477⟩,⟨Z3215,(R Z6888 u74 74),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z735 15),Z4408,(R Z7625 u108 108),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R (R Z5283 u84 84) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2684,(R Z6307 u94 94),Z2684,Z2684⟩,⟨Z3345,Z7008,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7144 u74 74),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),(R (R Z4751 u14 14) u84 84),Z7768,(R Z1048 u22 22)⟩,⟨(R u104 Z2010 104),(R Z5676 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2914 49),(R Z6683 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R Z7280 u52 52),(R u65 Z238 65)⟩,⟨Z1293,(R Z5101 u14 14),Z1293,Z1293⟩,⟨Z2318,Z5962,Z2318,Z2318⟩,⟨Z3094,(R Z6815 u52 52),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z524 15),(R Z4170 u14 14),Z7467,(R u15 Z524 15)⟩,⟨(R u76 Z1426 76),(R Z5187 u14 14),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2527 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3247 63),(R Z6914 u52 52),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4466,Z7650,(R u15 Z767 15)⟩,⟨Z1725,Z5429,Z1725,Z1725⟩,⟨(R u113 Z2732 113),Z6454,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3399,(R Z7035 u52 52),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,Z7173,(R u1 Z43 1)⟩,⟨(R u86 Z1121 86),(R Z4782 u84 84),(R Z7812 u52 52),(R u86 Z1121 86)⟩,⟨Z2096,Z5748,Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z6721,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z3866,(R Z7321 u94 94),Z300⟩,⟨Z1316,(R (R Z5118 u14 14) u102 102),Z1316,Z1316⟩,⟨Z2347,(R Z6018 u52 52),Z2347,Z2347⟩,⟨(R Z3123 u108 108),Z6840,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R Z4216 u84 84) u100 100),(R Z7578 u94 94),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1490,(R Z5231 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2547 49),Z6198,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),Z6962,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4516 u100 100),(R Z7686 u52 52),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1789,Z5509,Z1789,Z1789⟩,⟨Z2781,(R Z6519 u94 94),Z2781,Z2781⟩,⟨Z3498,(R (R Z7065 u52 52) u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z7223,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4864 u100 100),(R Z7849 u52 52),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z5782 u100 100),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3004,(R (R Z6745 u52 52) u74 74),Z3004,Z3004⟩⟩,⟨⟨(R Z374 u24 24),(R Z3934 u100 100),(R Z7352 u94 94),(R Z374 u24 24)⟩,⟨Z1357,(R Z5143 u14 14),Z1357,Z1357⟩,⟨(R u106 Z2386 106),(R Z6059 u94 94),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3182,Z6862,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z4346,Z7601,(R u79 Z660 79)⟩,⟨Z1553,(R (R Z5259 u84 84) u102 102),Z1553,Z1553⟩,⟨Z2594,Z6234,Z2594,Z2594⟩,⟨(R u127 Z3299 127),(R Z6986 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z922,Z4552,(R (R Z7709 u52 52) u94 94),Z922⟩,⟨Z1879,(R Z5545 u100 100),Z1879,Z1879⟩,⟨(R u63 Z2826 63),Z6566,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3557,(R (R Z7102 u74 74) u108 108),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R (R (R Z7125 u52 52) u74 74) u94 94),(R u1 Z7 1)⟩,⟨Z973,Z4692,Z7746,Z973⟩,⟨Z1942,(R (R Z5608 u100 100) u102 102),Z1942,Z1942⟩,⟨(R u104 Z2891 104),(R Z6654 u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z194,Z3771,(R Z7252 u108 108),Z194⟩,⟨Z1267,(R (R Z5071 u14 14) u84 84),Z1267,Z1267⟩,⟨Z2250,Z5854,Z2250,Z2250⟩,⟨(R u127 Z3056 127),Z6783,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4142 u14 14),(R Z7423 u94 94),(R u65 Z446 65)⟩,⟨Z1399,(R Z5168 u14 14),Z1399,Z1399⟩,⟨(R u104 Z2495 104),(R Z6106 u74 74),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3225 u94 94),(R Z6893 u74 74),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4422,Z7629,(R u79 Z743 79)⟩,⟨(R Z1655 u94 94),(R Z5301 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6335,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3355,(R Z7013 u52 52),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R Z7151 u74 74),(R u65 Z30 65)⟩,⟨(R u86 Z1057 86),(R Z4757 u14 14),(R (R Z7788 u52 52) u108 108),(R u86 Z1057 86)⟩,⟨(R u104 Z2064 104),(R Z5709 u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2926 49),(R Z6691 u52 52),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z251,Z3842,(R Z7287 u52 52),Z251⟩,⟨Z1297,(R (R Z5105 u14 14) u100 100),Z1297,Z1297⟩,⟨Z2327,Z5982,Z2327,Z2327⟩,⟨Z3099,(R Z6824 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4182 u14 14),(R Z7481 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1433,(R Z5191 u14 14),Z1433,Z1433⟩,⟨(R u113 Z2531 113),(R Z6162 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3252 127),(R Z6921 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4476 u100 100),Z7666,(R u79 Z787 79)⟩,⟨(R Z1736 u42 42),Z5453,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),(R Z6474 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3417,(R (R Z7042 u74 74) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,Z7180,(R u65 Z64 65)⟩,⟨Z1142,Z4820,Z7817,Z1142⟩,⟨(R Z2108 u42 42),(R (R Z5756 u100 100) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2976,Z6729,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z317 15),Z3875,(R Z7329 u52 52),(R u15 Z317 15)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5125 u14 14),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2356,Z6026,Z2356,Z2356⟩,⟨(R u63 Z3140 63),(R Z6845 u52 52),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4232 u84 84),(R Z7586 u94 94),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R Z1494 u94 94),(R Z5235 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2551 49),Z6210,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3271 63),Z6969,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z864,Z4524,(R Z7691 u94 94),Z864⟩,⟨(R Z1813 u100 100),(R Z5522 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u86 Z2792 86),(R Z6531 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3514,(R (R Z7071 u74 74) u94 94),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7227 u94 94),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4875 u102 102),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2189,(R Z5790 u102 102),Z2189,Z2189⟩,⟨(R u106 Z3008 106),Z6749,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3990,Z7361,(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,(R Z5147 u14 14),Z1366,Z1366⟩,⟨(R Z2398 u102 102),Z6070,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3194,(R (R Z6875 u52 52) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4362,Z7606,(R (R Z718 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5267 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2619 u52 52),(R Z6250 u94 94),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3318,(R Z6991 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z926,(R Z4572 u100 100),(R (R (R Z7724 u52 52) u94 94) u108 108),Z926⟩,⟨Z1893,(R Z5550 u100 100),Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R Z6582 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3572,(R (R Z7107 u74 74) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R Z7132 u74 74) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z995 u24 24) u52 52),Z4698,(R Z7759 u108 108),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z1950 u40 40),(R Z5616 u100 100),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u88 Z2898 88),(R Z6663 u52 52),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,Z7256,(R u1 Z213 1)⟩,⟨Z1285,(R Z5091 u14 14),Z1285,Z1285⟩,⟨(R (R Z2265 u12 12) u42 42),Z5863,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u127 Z3063 127),Z6791,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4152 u14 14) u100 100),(R (R Z7441 u52 52) u94 94),(R u65 Z452 65)⟩,⟨Z1407,(R Z5179 u14 14),Z1407,Z1407⟩,⟨(R u49 Z2511 49),(R (R Z6127 u74 74) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3229 u94 94),(R Z6900 u74 74),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4434 u102 102),(R (R Z7638 u94 94) u108 108),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z6410,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3375,Z7025,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R (R (R Z7164 u52 52) u74 74) u108 108),Z35⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4762 u14 14),Z7792,(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5715 u100 100),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u49 Z2932 49),(R Z6703 u52 52),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3849,(R Z7291 u52 52),(R (R Z272 u14 14) u22 22)⟩,⟨Z1301,(R Z5110 u14 14),Z1301,Z1301⟩,⟨Z2331,Z5991,Z2331,Z2331⟩,⟨Z3110,(R Z6830 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),(R Z4194 u84 84),(R Z7486 u52 52),(R u79 Z550 79)⟩,⟨Z1447,(R Z5220 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6174,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),(R Z6935 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4492,(R Z7678 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1765,(R (R Z5464 u100 100) u102 102),Z1765,Z1765⟩,⟨Z2761,Z6491,Z2761,Z2761⟩,⟨Z3465,(R (R Z7050 u52 52) u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,(R Z7199 u52 52),(R u65 Z71 65)⟩,⟨(R Z1154 u24 24),Z4838,(R Z7837 u52 52),(R Z1154 u24 24)⟩,⟨(R u106 Z2116 106),(R (R Z5760 u100 100) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2990 u42 42),(R Z6735 u74 74),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R Z7340 u52 52),(R u79 Z335 79)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5129 u14 14) u102 102),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R Z2371 u14 14) u42 42),Z6034,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u127 Z3154 127),(R Z6853 u52 52),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4246 u84 84),Z7591,(R u79 Z645 79)⟩,⟨Z1499,(R Z5243 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2571 113),Z6218,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3291 127),Z6976,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z886 u22 22),Z4536,(R Z7695 u94 94),(R Z886 u22 22)⟩,⟨Z1822,(R Z5532 u100 100),Z1822,Z1822⟩,⟨Z2806,Z6546,Z2806,Z2806⟩,⟨Z3524,(R Z7080 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3747,Z7236,Z139⟩,⟨Z1235,(R (R Z5058 u14 14) u84 84),Z1235,Z1235⟩,⟨Z2214,(R Z5804 u102 102),Z2214,Z2214⟩,⟨(R u63 Z3023 63),Z6754,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4006,(R Z7383 u108 108),(R u88 Z391 88)⟩,⟨Z1375,(R (R Z5152 u14 14) u100 100),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6082 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z6879,Z3198,Z3198⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4376,Z7611,(R (R Z722 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5272 u84 84) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z6270,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3323,(R Z6996 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z937,(R Z4602 u102 102),(R Z7728 u94 94),Z937⟩,⟨Z1911,Z5573,Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R Z6591 u52 52),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3579,(R Z7112 u74 74),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R Z7136 u74 74),(R u65 Z22 65)⟩,⟨Z1038,Z4718,(R Z7763 u52 52),Z1038⟩,⟨(R u104 Z2004 104),(R Z5653 u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),(R Z6674 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7268,(R u65 Z227 65)⟩,⟨Z1289,(R Z5096 u14 14),Z1289,Z1289⟩,⟨Z2303,(R Z5957 u74 74),Z2303,Z2303⟩,⟨Z3083,Z6810,Z3083,Z3083⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4156 u14 14) u102 102),Z7451,(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1418 u12 12),(R Z5183 u14 14),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2518 49),(R Z6135 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),Z6907,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4454,(R Z7642 u94 94),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2718 49),Z6428,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3392,(R Z7030 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z7168 u74 74),(R u1 Z39 1)⟩,⟨(R u86 Z1109 86),(R Z4767 u14 14),(R Z7805 u52 52),(R u86 Z1109 86)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5739,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2947 113),(R Z6713 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3860,Z7297,(R u86 Z285 86)⟩,⟨Z1305,(R Z5114 u14 14),Z1305,Z1305⟩,⟨Z2342,Z6006,Z2342,Z2342⟩,⟨Z3119,(R Z6835 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z557 79),(R Z4202 u84 84),Z7568,(R u79 Z557 79)⟩,⟨Z1464,(R (R Z5225 u84 84) u100 100),Z1464,Z1464⟩,⟨(R u113 Z2539 113),(R Z6190 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3263 127),Z6944,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4502,(R Z7682 u52 52),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1785,(R Z5472 u100 100),Z1785,Z1785⟩,⟨(R Z2776 u22 22),(R Z6503 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3491,(R Z7056 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,Z7218,(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),Z4855,(R Z7844 u108 108),(R u88 Z1161 88)⟩,⟨(R u106 Z2170 106),(R Z5776 u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2997 106),(R Z6739 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R Z7347 u94 94),(R u79 Z344 79)⟩,⟨Z1344,(R Z5137 u14 14),Z1344,Z1344⟩,⟨Z2378,Z6043,Z2378,Z2378⟩,⟨(R u127 Z3165 127),(R Z6858 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4322,Z7595,(R u79 Z656 79)⟩,⟨Z1513,(R Z5255 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2575 113),Z6226,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),Z6981,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u86 Z907 86),Z4544,(R (R Z7702 u52 52) u94 94),(R u86 Z907 86)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5540,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u63 Z2815 63),(R Z6558 u52 52),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3540,(R Z7097 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z160,Z3759,(R Z7240 u94 94),Z160⟩,⟨Z1247,(R (R Z5062 u14 14) u84 84),Z1247,Z1247⟩,⟨Z2235,(R Z5808 u102 102),Z2235,Z2235⟩,⟨(R u63 Z3031 63),Z6762,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4034,(R Z7392 u52 52),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1389,(R (R Z5156 u14 14) u100 100),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6090 u52 52),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,Z6883,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R Z4388 u102 102),Z7621,(R u15 Z728 15)⟩,⟨Z1622,(R (R Z5276 u84 84) u100 100),Z1622,Z1622⟩,⟨(R u113 Z2635 113),Z6286,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,Z7000,Z3327,Z3327⟩⟩,⟨⟨Z962,(R Z4616 u102 102),(R Z7732 u94 94),Z962⟩,⟨(R Z1922 u102 102),Z5584,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6610 u108 108),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3591,(R Z7116 u74 74),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R (R Z7122 u74 74) u94 94),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z4676,(R Z7743 u108 108),(R Z967 u84 84)⟩,⟨Z1933,(R Z5599 u102 102),Z1933,Z1933⟩,⟨Z2886,Z6622,Z2886,Z2886⟩⟩,⟨⟨(R u76 Z172 76),Z3764,(R Z7247 u94 94),(R u76 Z172 76)⟩,⟨Z1262,(R (R Z5068 u14 14) u84 84),Z1262,Z1262⟩,⟨Z2241,Z5825,Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z6778,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4135 u14 14),Z7415,(R u1 Z423 1)⟩,⟨Z1395,(R (R Z5162 u14 14) u102 102),Z1395,Z1395⟩,⟨(R Z2478 u40 40),Z6099,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3217,(R Z6889 u74 74),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z739 15),Z4410,(R Z7626 u108 108),(R u15 Z739 15)⟩,⟨(R Z1631 u24 24),(R (R Z5284 u84 84) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2694 u100 100),Z6310,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3351,Z7010,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7148 u74 74),(R u65 Z27 65)⟩,⟨(R u86 Z1051 86),(R Z4754 u14 14),(R Z7773 u52 52),(R u86 Z1051 86)⟩,⟨Z2015,(R Z5679 u102 102),Z2015,Z2015⟩,⟨(R u49 Z2917 49),(R Z6686 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R (R Z7284 u52 52) u108 108),(R u65 Z239 65)⟩,⟨Z1294,(R Z5102 u14 14),Z1294,Z1294⟩,⟨Z2319,Z5963,Z2319,Z2319⟩,⟨(R Z3095 u52 52),Z6816,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4174 u14 14),(R Z7476 u52 52),(R u15 Z529 15)⟩,⟨Z1427,(R Z5188 u14 14),Z1427,Z1427⟩,⟨(R u113 Z2528 113),(R Z6155 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3248 127),Z6915,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4470,(R Z7657 u52 52),(R u15 Z768 15)⟩,⟨(R Z1733 u42 42),Z5430,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2733 113),Z6455,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3412,Z7036,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7175,(R u1 Z44 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4811,Z7813,(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2104 u42 42),Z5749,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),Z6723,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3868,Z7322,(R u15 Z302 15)⟩,⟨Z1318,(R Z5121 u14 14),Z1318,Z1318⟩,⟨Z2348,(R Z6019 u52 52),Z2348,Z2348⟩,⟨Z3124,Z6842,Z3124,Z3124⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R Z4218 u84 84) u102 102),(R (R Z7583 u94 94) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1491,(R Z5232 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2548 49),Z6199,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3268 63),Z6963,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4518 u102 102),Z7687,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,Z5510,Z1791,Z1791⟩,⟨(R u86 Z2783 86),(R (R Z6521 u52 52) u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3508,(R Z7066 u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7224 u52 52),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4867 u100 100),(R Z7850 u52 52),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z5784 u100 100),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u106 Z3005 106),(R Z6746 u74 74),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3939 u102 102),(R Z7357 u108 108),(R Z375 u40 40)⟩,⟨Z1362,(R Z5144 u14 14),Z1362,Z1362⟩,⟨(R u106 Z2387 106),Z6062,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3188,(R Z6869 u108 108),Z3188,Z3188⟩⟩,⟨⟨Z669,Z4350,(R Z7602 u52 52),Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5264 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2607 49),Z6242,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3300 127),(R Z6988 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z923,(R (R Z4554 u100 100) u102 102),(R Z7710 u94 94),Z923⟩,⟨Z1880,(R Z5547 u100 100),Z1880,Z1880⟩,⟨(R u127 Z2834 127),Z6567,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3559,(R (R Z7104 u52 52) u74 74),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R (R Z7126 u74 74) u94 94),(R u1 Z8 1)⟩,⟨Z978,Z4693,Z7747,Z978⟩,⟨Z1943,(R Z5612 u100 100),Z1943,Z1943⟩,⟨(R u88 Z2892 88),(R Z6655 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z199 1),Z3773,Z7253,(R u1 Z199 1)⟩,⟨Z1268,(R (R Z5072 u14 14) u84 84),Z1268,Z1268⟩,⟨Z2259,Z5855,Z2259,Z2259⟩,⟨(R u127 Z3057 127),Z6784,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4146 u14 14),(R Z7431 u52 52),(R u65 Z447 65)⟩,⟨Z1401,(R Z5169 u14 14),Z1401,Z1401⟩,⟨(R Z2503 u108 108),(R Z6118 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3226 u94 94),(R (R Z6896 u74 74) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4426,(R Z7630 u52 52),(R u79 Z744 79)⟩,⟨Z1659,(R Z5303 u84 84),Z1659,Z1659⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6338 u52 52),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3357,Z7014,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R (R Z7160 u52 52) u74 74),(R u65 Z31 65)⟩,⟨(R u86 Z1058 86),(R (R Z4758 u14 14) u100 100),(R Z7789 u108 108),(R u86 Z1058 86)⟩,⟨(R u104 Z2065 104),(R Z5711 u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2927 49),Z6695,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3845,Z7288,(R (R Z268 u14 14) u22 22)⟩,⟨Z1298,(R (R Z5106 u14 14) u102 102),Z1298,Z1298⟩,⟨Z2328,Z5983,Z2328,Z2328⟩,⟨Z3101,(R Z6826 u52 52),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4184 u14 14),(R Z7483 u52 52),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1436 76),(R Z5192 u14 14),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2532 113),(R Z6163 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3253 127),Z6924,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4478 u102 102),(R Z7673 u108 108),(R u79 Z788 79)⟩,⟨(R Z1737 u42 42),(R Z5454 u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2744 113),(R Z6476 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3418,(R Z7043 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R Z7185 u52 52),(R u65 Z65 65)⟩,⟨Z1145,Z4822,(R Z7833 u108 108),Z1145⟩,⟨(R u106 Z2110 106),(R (R Z5757 u100 100) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2978,Z6730,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),Z3876,Z7330,(R u15 Z320 15)⟩,⟨(R Z1336 u94 94),(R Z5126 u14 14),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2362,Z6027,Z2362,Z2362⟩,⟨(R u127 Z3151 127),Z6846,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R Z4234 u84 84),(R Z7587 u94 94),Z618⟩,⟨(R Z1495 u94 94),(R Z5236 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2568 113),Z6211,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3272 63),Z6970,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z878,Z4530,(R (R Z7692 u94 94) u108 108),Z878⟩,⟨(R Z1814 u100 100),Z5526,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2794 86),Z6535,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3517,(R Z7072 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,(R Z7233 u108 108),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4891,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2191,(R Z5791 u102 102),Z2191,Z2191⟩,⟨(R u106 Z3010 106),Z6751,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3994,(R Z7367 u52 52),(R (R Z379 u24 24) u40 40)⟩,⟨Z1369,(R (R (R Z5148 u14 14) u100 100) u102 102),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6071,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,(R Z6876 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z719 u74 74),Z4366,Z7608,(R Z719 u74 74)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5268 u84 84) u100 100) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z6254,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3319,Z6992,Z3319,Z3319⟩⟩,⟨⟨Z934,(R Z4576 u100 100),(R (R Z7725 u94 94) u108 108),Z934⟩,⟨Z1894,(R Z5555 u102 102),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z6583 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3575,(R Z7108 u74 74),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7133 u74 74),(R u65 Z19 65)⟩,⟨(R (R Z996 u24 24) u52 52),Z4706,(R (R Z7760 u52 52) u108 108),(R (R Z996 u24 24) u52 52)⟩,⟨Z1977,(R Z5623 u102 102),Z1977,Z1977⟩,⟨(R u104 Z2899 104),Z6667,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7260 u108 108),(R u65 Z221 65)⟩,⟨Z1286,(R (R Z5092 u14 14) u100 100),Z1286,Z1286⟩,⟨(R (R Z2268 u12 12) u42 42),Z5865,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3068,(R Z6807 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4153 u14 14) u102 102),(R Z7443 u94 94),(R (R Z480 u12 12) u14 14)⟩,⟨Z1409,(R Z5180 u14 14),Z1409,Z1409⟩,⟨(R u49 Z2512 49),(R Z6130 u74 74),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3233 63),Z6901,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4436 u102 102),(R Z7639 u94 94),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6411,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3376,(R Z7027 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R (R Z7165 u74 74) u108 108),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4763 u14 14),(R Z7794 u52 52),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5716 u100 100),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6706 u52 52),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3854,Z7292,(R (R Z273 u14 14) u22 22)⟩,⟨Z1302,(R Z5111 u14 14),Z1302,Z1302⟩,⟨Z2338,Z5994,Z2338,Z2338⟩,⟨Z3112,(R Z6831 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),(R Z4197 u84 84),(R Z7487 u52 52),(R u79 Z551 79)⟩,⟨Z1452,(R Z5222 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2536 113),Z6175,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3259 127),Z6936,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4494,(R (R Z7679 u52 52) u108 108),(R u79 Z793 79)⟩,⟨Z1770,(R Z5465 u100 100),Z1770,Z1770⟩,⟨Z2767,(R Z6494 u94 94),Z2767,Z2767⟩,⟨Z3467,(R Z7051 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3718,Z7215,(R Z87 u74 74)⟩,⟨(R u88 Z1156 88),(R Z4849 u100 100),(R Z7840 u52 52),(R u88 Z1156 88)⟩,⟨Z2135,(R Z5762 u100 100),Z2135,Z2135⟩,⟨(R Z2991 u42 42),(R Z6736 u74 74),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7342,(R u79 Z340 79)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5134 u14 14),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R Z2372 u14 14),Z6035,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R u127 Z3162 127),Z6854,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4250 u84 84),(R Z7592 u108 108),(R u79 Z646 79)⟩,⟨Z1501,(R Z5245 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2572 113),Z6219,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),(R Z6977 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4538,(R Z7696 u94 94),(R Z887 u22 22)⟩,⟨Z1827,(R Z5533 u102 102),Z1827,Z1827⟩,⟨(R u63 Z2808 63),Z6547,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3525,(R Z7081 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3749,Z7237,Z141⟩,⟨Z1236,(R (R Z5059 u14 14) u84 84),Z1236,Z1236⟩,⟨Z2229,(R Z5805 u102 102),Z2229,Z2229⟩,⟨(R u63 Z3024 63),Z6755,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4008,(R (R Z7389 u52 52) u108 108),(R u104 Z392 104)⟩,⟨Z1376,(R (R Z5153 u14 14) u100 100),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3199,Z6880,Z3199,Z3199⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4378,(R Z7618 u108 108),(R (R Z723 u74 74) u94 94)⟩,⟨Z1606,(R (R Z5273 u84 84) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R Z6275 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,Z6997,Z3324,Z3324⟩⟩,⟨⟨Z940,(R Z4604 u102 102),(R Z7729 u94 94),Z940⟩,⟨(R Z1918 u102 102),Z5575,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2855,Z6595,Z2855,Z2855⟩,⟨Z3582,(R (R Z7113 u74 74) u108 108),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R (R Z7140 u74 74) u108 108),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),Z4720,Z7764,(R Z1044 u22 22)⟩,⟨(R u104 Z2006 104),Z5659,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6675 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R Z7269 u52 52),(R u65 Z232 65)⟩,⟨Z1290,(R Z5098 u14 14),Z1290,Z1290⟩,⟨Z2304,(R Z5958 u74 74),Z2304,Z2304⟩,⟨Z3087,Z6812,Z3087,Z3087⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4158 u14 14),Z7452,(R (R Z484 u14 14) u42 42)⟩,⟨Z1421,(R Z5184 u14 14),Z1421,Z1421⟩,⟨(R u49 Z2524 49),(R Z6139 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3239 63),Z6909,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4456,Z7644,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6430 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3394,(R Z7031 u52 52),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R (R Z7170 u52 52) u74 74),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4770 u84 84),Z7806,(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5742,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u113 Z2952 113),Z6714,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3861,Z7299,(R u86 Z287 86)⟩,⟨Z1306,(R Z5115 u14 14),Z1306,Z1306⟩,⟨Z2343,Z6007,Z2343,Z2343⟩,⟨(R Z3120 u108 108),(R (R Z6836 u52 52) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4206 u84 84),Z7572,(R u76 Z599 76)⟩,⟨Z1465,(R (R Z5226 u84 84) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R Z6191 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,Z6945,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4506,Z7683,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1786,Z5504,Z1786,Z1786⟩,⟨(R Z2777 u22 22),(R Z6511 u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3493,(R (R Z7057 u74 74) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,Z7219,(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),Z4857,(R (R Z7846 u52 52) u108 108),(R u88 Z1162 88)⟩,⟨(R u106 Z2179 106),(R Z5778 u100 100),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2998,(R Z6740 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z346 79),Z3884,(R (R Z7348 u94 94) u108 108),(R u79 Z346 79)⟩,⟨Z1349,(R (R Z5138 u14 14) u100 100),Z1349,Z1349⟩,⟨(R u106 Z2380 106),Z6050,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3166 127),Z6859,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4326,Z7596,(R u79 Z657 79)⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z5256 u84 84),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R u113 Z2576 113),Z6227,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3296 127),(R Z6982 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u86 Z908 86),Z4546,(R Z7703 u94 94),(R u86 Z908 86)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5541,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u63 Z2821 63),(R Z6559 u52 52),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3542,(R Z7098 u74 74),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3760,(R (R Z7243 u94 94) u108 108),(R Z162 u12 12)⟩,⟨Z1256,(R (R (R Z5063 u14 14) u84 84) u100 100),Z1256,Z1256⟩,⟨(R Z2236 u108 108),(R Z5810 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3035 63),Z6763,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z406,Z4046,(R Z7395 u52 52),Z406⟩,⟨Z1390,(R (R Z5157 u14 14) u102 102),Z1390,Z1390⟩,⟨Z2454,(R Z6091 u52 52),Z2454,Z2454⟩,⟨Z3209,(R Z6884 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),Z4400,Z7622,(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),(R (R Z5279 u84 84) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z6287,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3335,Z7001,Z3335,Z3335⟩⟩,⟨⟨Z963,(R Z4618 u102 102),Z7733,Z963⟩,⟨Z1929,Z5586,Z1929,Z1929⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6611 u108 108),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3594,(R Z7117 u74 74),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R (R (R Z7123 u74 74) u94 94) u108 108),(R u1 Z5 1)⟩,⟨Z969,Z4680,Z7744,Z969⟩,⟨Z1934,Z5604,Z1934,Z1934⟩,⟨(R u104 Z2888 104),Z6623,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u76 Z178 76),Z3765,Z7248,(R u76 Z178 76)⟩,⟨Z1264,(R (R Z5069 u14 14) u84 84),Z1264,Z1264⟩,⟨Z2247,Z5827,Z2247,Z2247⟩,⟨(R u127 Z3050 127),Z6780,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4136 u14 14),Z7421,(R u1 Z424 1)⟩,⟨Z1396,(R (R Z5163 u14 14) u102 102),Z1396,Z1396⟩,⟨(R Z2479 u40 40),(R Z6102 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3220,(R (R Z6890 u74 74) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z741 15),Z4419,(R Z7627 u52 52),(R u15 Z741 15)⟩,⟨(R u88 Z1649 88),(R Z5290 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2695 u84 84),Z6311,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3352,(R Z7011 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R (R Z7149 u52 52) u74 74),(R u65 Z28 65)⟩,⟨(R u86 Z1052 86),(R Z4755 u14 14),Z7774,(R u86 Z1052 86)⟩,⟨Z2016,Z5704,Z2016,Z2016⟩,⟨(R u49 Z2920 49),(R Z6687 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,Z3831,(R Z7285 u108 108),Z244⟩,⟨Z1295,(R Z5103 u14 14),Z1295,Z1295⟩,⟨Z2321,Z5967,Z2321,Z2321⟩,⟨(R Z3096 u52 52),Z6817,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4176 u14 14),Z7477,(R u15 Z530 15)⟩,⟨(R u76 Z1430 76),(R Z5189 u14 14),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2529 113),(R (R Z6158 u52 52) u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3249 127),Z6917,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4472,(R Z7662 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1734 u42 42),Z5431,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2738 113),Z6459,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3413,(R Z7040 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R Z7177 u94 94),(R u1 Z45 1)⟩,⟨Z1129,Z4815,(R Z7815 u52 52),Z1129⟩,⟨(R Z2105 u42 42),(R (R Z5753 u100 100) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2965,Z6725,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z3873,Z7324,(R u15 Z308 15)⟩,⟨Z1323,(R Z5123 u14 14),Z1323,Z1323⟩,⟨Z2350,Z6022,Z2350,Z2350⟩,⟨(R u63 Z3127 63),(R Z6843 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4222 u84 84),(R Z7584 u94 94),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1492,(R Z5233 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2549 49),Z6202,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),(R Z6966 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4520 u102 102),(R Z7688 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5519,Z1808,Z1808⟩,⟨(R u86 Z2788 86),(R (R Z6522 u52 52) u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3510,(R Z7067 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,Z7225,(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4870 u102 102),(R Z7852 u52 52),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5785 u100 100),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3006,(R Z6747 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3978 u14 14),(R Z7359 u52 52),(R (R Z376 u24 24) u40 40)⟩,⟨Z1363,(R Z5145 u14 14),Z1363,Z1363⟩,⟨Z2390,Z6063,Z2390,Z2390⟩,⟨Z3190,(R Z6871 u52 52),Z3190,Z3190⟩⟩,⟨⟨Z706,Z4354,Z7603,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5265 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),Z6243,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3316,(R (R Z6989 u52 52) u94 94),Z3316,Z3316⟩⟩,⟨⟨Z924,(R (R Z4556 u100 100) u102 102),(R (R Z7720 u52 52) u94 94),Z924⟩,⟨Z1886,(R Z5548 u100 100),Z1886,Z1886⟩,⟨(R u127 Z2837 127),Z6571,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3560,(R Z7105 u74 74),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R (R Z7127 u74 74) u94 94),(R u1 Z9 1)⟩,⟨Z984,Z4694,(R Z7756 u52 52),Z984⟩,⟨Z1944,(R Z5613 u100 100),Z1944,Z1944⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6659,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R Z7254 u52 52),(R u1 Z200 1)⟩,⟨Z1282,(R Z5088 u14 14),Z1282,Z1282⟩,⟨(R Z2263 u42 42),Z5856,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6788 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4148 u14 14),(R Z7434 u94 94),(R u65 Z449 65)⟩,⟨Z1403,(R Z5171 u14 14),Z1403,Z1403⟩,⟨(R u49 Z2509 49),(R (R Z6125 u74 74) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3227 u94 94),(R (R Z6898 u52 52) u74 74),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4430 u100 100),(R Z7631 u52 52),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6347,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3359,Z7015,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7161 u74 74),(R u65 Z32 65)⟩,⟨Z1063,(R (R Z4759 u14 14) u102 102),(R Z7790 u108 108),Z1063⟩,⟨(R u104 Z2066 104),(R Z5712 u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2929 49),Z6699,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3847,Z7289,(R Z270 u22 22)⟩,⟨Z1299,(R Z5107 u14 14),Z1299,Z1299⟩,⟨Z2329,(R Z5986 u94 94),Z2329,Z2329⟩,⟨Z3106,Z6828,Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4186 u14 14),Z7484,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5208 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2533 113),(R Z6166 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3254 127),(R Z6929 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4480 u102 102),(R Z7675 u52 52),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u106 Z1758 106),(R Z5455 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2745 113),(R Z6482 u52 52),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3420,(R Z7045 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3703,Z7189,(R u65 Z67 65)⟩,⟨(R Z1151 u24 24),Z4824,(R (R Z7834 u52 52) u108 108),(R Z1151 u24 24)⟩,⟨(R u106 Z2112 106),(R (R Z5758 u100 100) u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2988 u42 42),(R Z6731 u74 74),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z3877,Z7331,(R u79 Z328 79)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5127 u14 14),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2369 u42 42),(R Z6030 u74 74),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3152 127),Z6847,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4238 u84 84),Z7588,(R u15 Z633 15)⟩,⟨(R Z1496 u94 94),(R (R Z5237 u84 84) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2569 113),(R Z6214 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),Z6972,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z879,Z4532,(R Z7693 u94 94),Z879⟩,⟨(R Z1815 u100 100),Z5530,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2797 86),Z6538,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3521,(R Z7076 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,Z7234,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4893,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2204,(R Z5802 u102 102),Z2204,Z2204⟩,⟨Z3013,Z6752,Z3013,Z3013⟩⟩,⟨⟨(R u88 Z385 88),Z3998,Z7371,(R u88 Z385 88)⟩,⟨Z1370,(R (R Z5149 u14 14) u100 100),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6078,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,(R Z6877 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4370,(R Z7609 u52 52),(R (R Z720 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5269 u84 84) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6255,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,Z6993,Z3320,Z3320⟩⟩,⟨⟨Z935,(R Z4584 u100 100),(R (R Z7726 u94 94) u108 108),Z935⟩,⟨Z1896,(R Z5557 u102 102),Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z6587,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3577,(R Z7109 u74 74),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z7134 u52 52) u74 74),(R u65 Z20 65)⟩,⟨Z1023,Z4710,(R Z7761 u108 108),Z1023⟩,⟨(R Z2001 u40 40),Z5643,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2900 88),Z6670,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z225 65),Z3814,(R Z7262 u52 52),(R u65 Z225 65)⟩,⟨Z1287,(R (R Z5093 u14 14) u102 102),Z1287,Z1287⟩,⟨Z2295,Z5915,Z2295,Z2295⟩,⟨Z3071,Z6808,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z481 u12 12) u14 14) u42 42),(R (R Z4154 u14 14) u102 102),Z7445,(R (R (R Z481 u12 12) u14 14) u42 42)⟩,⟨Z1412,(R Z5181 u14 14),Z1412,Z1412⟩,⟨(R u49 Z2513 49),(R Z6131 u74 74),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3234 63),Z6905,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4448,(R (R Z7640 u52 52) u94 94),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6412,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3378,(R (R Z7028 u52 52) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R (R Z7166 u74 74) u108 108),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4764 u14 14),(R Z7795 u52 52),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5721 u102 102),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6707 u52 52),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3858,Z7294,(R u86 Z276 86)⟩,⟨Z1303,(R Z5112 u14 14),Z1303,Z1303⟩,⟨Z2339,Z5995,Z2339,Z2339⟩,⟨Z3115,(R Z6833 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z555 79),(R Z4198 u84 84),Z7488,(R u79 Z555 79)⟩,⟨Z1455,(R Z5223 u84 84),Z1455,Z1455⟩,⟨(R u113 Z2537 113),Z6182,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),Z6938,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4498,(R Z7680 u108 108),(R u79 Z794 79)⟩,⟨Z1773,(R Z5468 u100 100),Z1773,Z1773⟩,⟨Z2770,(R Z6495 u94 94),Z2770,Z2770⟩,⟨Z3488,(R Z7052 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7216 u94 94),Z88⟩,⟨(R u88 Z1158 88),Z4853,(R Z7841 u52 52),(R u88 Z1158 88)⟩,⟨(R u106 Z2167 106),(R Z5763 u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2992,(R (R Z6737 u74 74) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R Z7343 u94 94),(R u79 Z341 79)⟩,⟨Z1341,(R Z5135 u14 14),Z1341,Z1341⟩,⟨(R u106 Z2375 106),Z6039,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3163 127),Z6855,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4314,Z7593,(R u79 Z647 79)⟩,⟨Z1504,(R Z5247 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2573 113),(R Z6222 u52 52),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3293 127),(R Z6979 u52 52),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z888,Z4540,(R Z7697 u94 94),Z888⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨(R u63 Z2811 63),(R Z6551 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3536,(R Z7095 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z147,Z3756,(R Z7238 u94 94),Z147⟩,⟨Z1238,(R (R Z5060 u14 14) u84 84),Z1238,Z1238⟩,⟨Z2230,(R Z5806 u102 102),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R Z6759 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4014 u102 102),(R Z7390 u108 108),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1381,(R (R Z5154 u14 14) u100 100),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6087,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3200,(R Z6881 u52 52),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),(R Z4384 u100 100),Z7619,(R u15 Z726 15)⟩,⟨Z1618,(R (R Z5274 u84 84) u100 100),Z1618,Z1618⟩,⟨(R u113 Z2633 113),Z6279,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,(R Z6998 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z941,(R Z4608 u102 102),(R (R Z7730 u52 52) u94 94),Z941⟩,⟨(R Z1919 u102 102),Z5579,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,Z6599,Z2859,Z2859⟩,⟨Z3585,(R Z7114 u74 74),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z7142 u52 52) u74 74),(R u65 Z24 65)⟩,⟨(R Z1045 u22 22),Z4722,(R Z7766 u52 52),(R Z1045 u22 22)⟩,⟨(R u104 Z2007 104),(R (R Z5663 u100 100) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6679 u52 52) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,Z7270,(R u65 Z233 65)⟩,⟨Z1291,(R Z5099 u14 14),Z1291,Z1291⟩,⟨Z2312,(R Z5959 u74 74),Z2312,Z2312⟩,⟨(R Z3092 u52 52),(R Z6813 u108 108),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u42 42),(R Z4166 u14 14),Z7459,(R (R (R Z485 u12 12) u14 14) u42 42)⟩,⟨(R u76 Z1423 76),(R Z5185 u14 14),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2525 113),(R Z6147 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),(R Z6912 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4458,(R Z7647 u108 108),(R u79 Z757 79)⟩,⟨Z1712,(R Z5312 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z6438 u52 52),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3395,Z7032,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R (R Z7171 u52 52) u74 74),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z4774 u84 84) u100 100),(R (R Z7809 u52 52) u108 108),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6718,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3862,(R Z7304 u52 52),(R u86 Z290 86)⟩,⟨Z1307,(R Z5116 u14 14),Z1307,Z1307⟩,⟨Z2344,(R Z6011 u108 108),Z2344,Z2344⟩,⟨(R Z3121 u108 108),(R Z6837 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4210 u84 84),Z7576,(R u76 Z608 76)⟩,⟨Z1470,(R Z5229 u84 84),Z1470,Z1470⟩,⟨Z2541,Z6194,Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R Z6960 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4508,Z7684,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1787,Z5506,Z1787,Z1787⟩,⟨(R Z2778 u22 22),(R (R Z6514 u94 94) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3495,(R Z7058 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z113,Z3730,Z7221,Z113⟩,⟨Z1167,Z4858,(R (R Z7847 u52 52) u108 108),Z1167⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5779 u100 100),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3002,(R Z6742 u74 74),Z3002,Z3002⟩⟩,⟨⟨Z349,Z3885,(R (R Z7350 u52 52) u94 94),Z349⟩,⟨Z1350,(R (R Z5139 u14 14) u102 102),Z1350,Z1350⟩,⟨(R u106 Z2381 106),Z6054,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3175,(R Z6860 u52 52),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4328,Z7599,(R u79 Z658 79)⟩,⟨(R Z1522 u22 22),(R Z5257 u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2577 113),Z6230,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3297 127),(R Z6983 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z914 u84 84),Z4548,(R Z7706 u94 94),(R Z914 u84 84)⟩,⟨Z1871,(R (R Z5542 u100 100) u102 102),Z1871,Z1871⟩,⟨(R u63 Z2823 63),Z6562,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3543,(R Z7099 u74 74),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3761,(R Z7244 u94 94),(R Z163 u12 12)⟩,⟨Z1257,(R (R (R Z5064 u14 14) u84 84) u102 102),Z1257,Z1257⟩,⟨(R Z2237 u108 108),(R Z5812 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3036 63),(R Z6768 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4122 u14 14) u84 84),(R Z7396 u52 52),(R u1 Z414 1)⟩,⟨Z1392,(R (R Z5159 u14 14) u102 102),Z1392,Z1392⟩,⟨(R Z2475 u40 40),Z6094,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3211,(R Z6885 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),Z4402,(R Z7623 u108 108),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),(R (R Z5280 u84 84) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,Z6290,Z2645,Z2645⟩,⟨Z3341,(R Z7006 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z964 u84 84),(R Z4620 u102 102),(R Z7738 u52 52),(R Z964 u84 84)⟩,⟨Z1930,Z5587,Z1930,Z1930⟩,⟨(R (R Z2883 u24 24) u40 40),Z6615,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3595,(R (R Z7118 u74 74) u94 94),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R (R Z7124 u74 74) u94 94),(R u1 Z6 1)⟩,⟨Z972,Z4688,(R Z7745 u52 52),Z972⟩,⟨Z1941,Z5606,Z1941,Z1941⟩,⟨(R u88 Z2889 88),Z6627,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3769,Z7249,(R (R Z190 u84 84) u100 100)⟩,⟨Z1265,(R (R Z5070 u14 14) u84 84),Z1265,Z1265⟩,⟨Z2248,Z5853,Z2248,Z2248⟩,⟨(R u127 Z3051 127),(R Z6782 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4138 u14 14),Z7422,(R u1 Z426 1)⟩,⟨Z1398,(R (R Z5164 u14 14) u102 102),Z1398,Z1398⟩,⟨(R u104 Z2494 104),(R Z6103 u74 74),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3224,(R Z6891 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z742 79),Z4420,Z7628,(R u79 Z742 79)⟩,⟨(R u88 Z1650 88),(R Z5299 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6330 u108 108),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3353,Z7012,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7150 u74 74),(R u65 Z29 65)⟩,⟨(R u86 Z1053 86),(R Z4756 u14 14),(R Z7784 u52 52),(R u86 Z1053 86)⟩,⟨Z2029,(R (R Z5708 u100 100) u102 102),Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6690 u52 52),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z3832,(R Z7286 u108 108),Z247⟩,⟨Z1296,(R Z5104 u14 14),Z1296,Z1296⟩,⟨Z2326,Z5978,Z2326,Z2326⟩,⟨(R Z3097 u52 52),(R Z6818 u94 94),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4178 u14 14),(R (R Z7480 u52 52) u108 108),(R u15 Z531 15)⟩,⟨(R u76 Z1432 76),(R Z5190 u14 14),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2530 113),(R (R Z6159 u52 52) u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z6919,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4474 u100 100),Z7665,(R u79 Z786 79)⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨(R u113 Z2739 113),Z6463,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3415,(R Z7041 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,Z7178,(R u65 Z62 65)⟩,⟨Z1141,(R Z4816 u100 100),(R Z7816 u52 52),Z1141⟩,⟨(R Z2107 u42 42),(R (R Z5755 u100 100) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2966,(R Z6728 u52 52),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R Z7327 u108 108),(R u15 Z309 15)⟩,⟨Z1329,(R Z5124 u14 14),Z1329,Z1329⟩,⟨Z2351,Z6023,Z2351,Z2351⟩,⟨(R u63 Z3128 63),Z6844,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4230 u84 84),(R (R Z7585 u52 52) u94 94),(R (R u76 Z616 76) u108 108)⟩,⟨Z1493,(R Z5234 u84 84),Z1493,Z1493⟩,⟨(R u49 Z2550 49),Z6203,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3270 63),(R Z6968 u52 52),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4522,(R Z7689 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u100 100),Z5520,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2790,(R (R Z6523 u52 52) u94 94),Z2790,Z2790⟩,⟨Z3512,(R Z7070 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7226,(R u65 Z126 65)⟩,⟨(R u88 Z1217 88),(R Z4871 u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z5788 u100 100),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u106 Z3007 106),Z6748,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3982 u84 84),Z7360,(R (R Z377 u24 24) u40 40)⟩,⟨Z1364,(R Z5146 u14 14),Z1364,Z1364⟩,⟨(R u106 Z2393 106),Z6067,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3191,Z6872,Z3191,Z3191⟩⟩,⟨⟨Z712,Z4358,Z7604,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5266 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6246,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,(R Z6990 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z925,(R Z4568 u100 100),(R Z7721 u94 94),Z925⟩,⟨Z1892,(R Z5549 u100 100),Z1892,Z1892⟩,⟨(R u127 Z2840 127),Z6579,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3561,(R Z7106 u74 74),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7129 u74 74),(R u1 Z12 1)⟩,⟨(R (R Z993 u24 24) u52 52),Z4696,Z7757,(R (R Z993 u24 24) u52 52)⟩,⟨(R Z1945 u40 40),(R Z5615 u100 100),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2897 104),(R Z6662 u52 52),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3789,Z7255,(R u1 Z201 1)⟩,⟨Z1283,(R Z5090 u14 14),Z1283,Z1283⟩,⟨(R (R Z2264 u12 12) u42 42),Z5862,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3062 127),(R Z6790 u52 52),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4150 u14 14) u100 100),(R Z7436 u94 94),(R u65 Z450 65)⟩,⟨Z1405,(R Z5178 u14 14),Z1405,Z1405⟩,⟨(R u49 Z2510 49),(R (R Z6126 u74 74) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3228 u94 94),(R Z6899 u74 74),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4432 u100 100),Z7632,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5305 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R Z6406 u94 94),Z2700,Z2700⟩,⟨Z3372,(R Z7024 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R (R Z7163 u74 74) u108 108),(R u65 Z34 65)⟩,⟨Z1075,(R Z4760 u14 14),(R Z7791 u52 52),Z1075⟩,⟨(R u104 Z2076 104),(R Z5713 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2930 49),(R Z6702 u52 52),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3848,(R Z7290 u52 52),(R (R Z271 u14 14) u22 22)⟩,⟨Z1300,(R Z5109 u14 14),Z1300,Z1300⟩,⟨Z2330,(R Z5987 u94 94),Z2330,Z2330⟩,⟨Z3108,(R Z6829 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4188 u14 14),Z7485,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1442 u84 84),(R Z5210 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),Z6170,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),Z6933,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4482,Z7677,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5460,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2753,Z6490,Z2753,Z2753⟩,⟨Z3464,(R (R Z7048 u74 74) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R Z7191 u94 94),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),Z4827,(R Z7835 u108 108),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z5759 u100 100) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2989 u42 42),(R Z6733 u74 74),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,(R Z7332 u94 94),(R u79 Z334 79)⟩,⟨(R Z1338 u74 74),(R (R Z5128 u14 14) u100 100),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6031 u74 74),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u127 Z3153 127),(R Z6851 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4242 u84 84),Z7589,(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),(R (R Z5238 u84 84) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2570 113),(R Z6215 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3274 63),Z6974,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z885 u22 22),Z4534,(R (R Z7694 u52 52) u94 94),(R Z885 u22 22)⟩,⟨Z1820,Z5531,Z1820,Z1820⟩,⟨(R Z2800 u102 102),Z6539,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3522,(R (R Z7079 u52 52) u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R Z7235 u52 52),(R u65 Z130 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4903,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2212,(R Z5803 u102 102),Z2212,Z2212⟩,⟨Z3018,(R Z6753 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4002,(R Z7374 u52 52),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1371,(R (R Z5151 u14 14) u100 100),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6079,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,(R Z6878 u52 52),Z3197,Z3197⟩⟩,⟨⟨(R Z721 u94 94),Z4374,Z7610,(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5271 u84 84) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z6259,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,Z6995,Z3321,Z3321⟩⟩,⟨⟨Z936,(R Z4586 u100 100),(R (R Z7727 u52 52) u94 94),Z936⟩,⟨Z1897,Z5564,Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R Z6590 u52 52),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3578,(R Z7110 u74 74),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7135 u74 74),(R u65 Z21 65)⟩,⟨Z1037,Z4716,(R Z7762 u108 108),Z1037⟩,⟨(R Z2002 u40 40),Z5648,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6671,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R Z7267 u108 108),(R u65 Z226 65)⟩,⟨Z1288,(R Z5094 u14 14),Z1288,Z1288⟩,⟨Z2300,Z5955,Z2300,Z2300⟩,⟨Z3074,Z6809,Z3074,Z3074⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u42 42),(R (R Z4155 u14 14) u102 102),(R Z7450 u52 52),(R (R (R Z482 u12 12) u14 14) u42 42)⟩,⟨(R Z1415 u12 12),(R Z5182 u14 14),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u49 Z2515 49),(R Z6134 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),(R Z6906 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4450,(R Z7641 u94 94),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),Z6426,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3380,(R Z7029 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R (R Z7167 u52 52) u74 74),(R u1 Z38 1)⟩,⟨(R u86 Z1108 86),(R Z4765 u14 14),Z7796,(R u86 Z1108 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5723 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2946 113),Z6711,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3859,(R Z7296 u94 94),(R u86 Z281 86)⟩,⟨Z1304,(R Z5113 u14 14),Z1304,Z1304⟩,⟨Z2340,Z5999,Z2340,Z2340⟩,⟨(R Z3118 u108 108),(R (R Z6834 u94 94) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4199 u84 84),(R Z7567 u94 94),(R u79 Z556 79)⟩,⟨Z1456,(R Z5224 u84 84),Z1456,Z1456⟩,⟨(R u113 Z2538 113),Z6187,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3261 127),(R Z6943 u52 52),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z811,Z4500,(R Z7681 u108 108),Z811⟩,⟨Z1774,(R Z5469 u100 100),Z1774,Z1774⟩,⟨(R Z2775 u22 22),(R Z6499 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3489,(R Z7055 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,Z7217,(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),Z4854,(R (R Z7843 u52 52) u108 108),(R u88 Z1159 88)⟩,⟨(R u106 Z2168 106),(R Z5764 u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2994 106),(R Z6738 u74 74),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R Z7345 u94 94),(R u79 Z343 79)⟩,⟨Z1343,(R Z5136 u14 14),Z1343,Z1343⟩,⟨Z2377,Z6042,Z2377,Z2377⟩,⟨(R u127 Z3164 127),Z6857,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4318,(R Z7594 u52 52),(R u79 Z648 79)⟩,⟨Z1507,(R (R Z5248 u84 84) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2574 113),(R Z6223 u52 52),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3294 127),Z6980,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z889 u22 22),Z4542,(R (R Z7700 u94 94) u108 108),(R Z889 u22 22)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5538,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u63 Z2814 63),Z6555,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3539,(R (R Z7096 u74 74) u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z153,Z3758,(R Z7239 u94 94),Z153⟩,⟨Z1239,(R (R Z5061 u14 14) u84 84),Z1239,Z1239⟩,⟨Z2231,(R Z5807 u102 102),Z2231,Z2231⟩,⟨(R u63 Z3030 63),(R Z6761 u52 52),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4030,(R Z7391 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1388,(R (R Z5155 u14 14) u100 100),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6089 u52 52),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3201,(R Z6882 u52 52),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),(R Z4386 u102 102),(R Z7620 u52 52),(R u15 Z727 15)⟩,⟨Z1619,(R (R Z5275 u84 84) u100 100),Z1619,Z1619⟩,⟨(R u113 Z2634 113),(R Z6282 u52 52),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,Z6999,Z3326,Z3326⟩⟩,⟨⟨Z960,(R Z4610 u102 102),(R (R Z7731 u52 52) u94 94),Z960⟩,⟨(R Z1920 u102 102),Z5582,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2880 u40 40) u52 52),Z6607,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3589,(R (R Z7115 u52 52) u74 74),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7143 u74 74),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),Z4732,(R Z7767 u52 52),(R Z1046 u22 22)⟩,⟨(R u104 Z2009 104),(R Z5671 u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,(R Z6682 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z3828,Z7271,(R u65 Z237 65)⟩,⟨Z1292,(R Z5100 u14 14),Z1292,Z1292⟩,⟨Z2313,(R Z5960 u74 74),Z2313,Z2313⟩,⟨(R Z3093 u52 52),Z6814,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z512,(R Z4168 u14 14),Z7466,Z512⟩,⟨Z1424,(R Z5186 u14 14),Z1424,Z1424⟩,⟨(R u113 Z2526 113),(R (R Z6150 u74 74) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),Z6913,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4462,(R Z7649 u52 52),(R u15 Z766 15)⟩,⟨Z1724,Z5419,Z1724,Z1724⟩,⟨(R u113 Z2731 113),(R Z6451 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3397,(R Z7034 u52 52),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R Z7172 u74 74),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4780 u84 84),(R Z7810 u108 108),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2095,Z5747,Z2095,Z2095⟩,⟨(R u113 Z2955 113),(R Z6720 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3864,Z7305,(R Z295 u102 102)⟩,⟨Z1308,(R (R Z5117 u14 14) u100 100),Z1308,Z1308⟩,⟨Z2345,Z6015,Z2345,Z2345⟩,⟨(R Z3122 u108 108),(R Z6838 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4212 u84 84),Z7577,(R u76 (R Z612 u74 74) 76)⟩,⟨Z1471,(R Z5230 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z6195,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z6961,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4510,(R Z7685 u52 52),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1788,Z5508,Z1788,Z1788⟩,⟨(R Z2779 u22 22),(R (R Z6515 u94 94) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3496,(R (R Z7063 u74 74) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3732,(R Z7222 u108 108),(R u65 Z115 65)⟩,⟨Z1181,(R (R Z4859 u100 100) u102 102),(R Z7848 u108 108),Z1181⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z5781 u100 100),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u106 Z3003 106),(R (R Z6743 u74 74) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z353,Z3886,(R Z7351 u94 94),Z353⟩,⟨Z1356,(R Z5142 u14 14),Z1356,Z1356⟩,⟨Z2384,(R Z6058 u94 94),Z2384,Z2384⟩,⟨Z3177,Z6861,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z4334 u102 102),(R Z7600 u108 108),(R u79 Z659 79)⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z5258 u84 84) u100 100),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2593,Z6231,Z2593,Z2593⟩,⟨(R u127 Z3298 127),(R Z6984 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z917,Z4550,(R Z7708 u94 94),Z917⟩,⟨Z1873,(R Z5543 u100 100),Z1873,Z1873⟩,⟨(R u63 Z2824 63),Z6563,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3553,(R Z7101 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z164,Z3762,(R (R Z7245 u52 52) u94 94),Z164⟩,⟨Z1259,(R (R Z5065 u14 14) u84 84),Z1259,Z1259⟩,⟨(R Z2238 u108 108),(R Z5813 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6774 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4130 u14 14),(R Z7412 u94 94),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z5160 u14 14) u102 102),Z1393,Z1393⟩,⟨(R Z2476 u40 40),Z6095,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3214,(R Z6886 u74 74),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z732 15),Z4406,(R (R Z7624 u52 52) u108 108),(R u15 Z732 15)⟩,⟨Z1629,(R (R Z5281 u84 84) u102 102),Z1629,Z1629⟩,⟨Z2678,Z6291,Z2678,Z2678⟩,⟨Z3342,Z7007,Z3342,Z3342⟩⟩,⟨⟨(R Z965 u84 84),Z4646,Z7739,(R Z965 u84 84)⟩,⟨Z1931,Z5597,Z1931,Z1931⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6618 u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3598,(R (R Z7119 u74 74) u94 94),Z3598,Z3598⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35162 ok35162)
