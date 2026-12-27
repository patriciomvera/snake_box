import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 134150351650836) (lf 57349)) (node (lf 1564823) (lf 918813494458548240) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 100061195911222) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 1099000916973879352) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3506553) (lf 9002893904764476096550) (lf 2885787659)) (node (lf 837765199679471754) (lf 1116994970222805016) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302231057) (lf 9150503904843137646664) (lf 5302231057) (lf 5302231057)) (node (lf 8121147447) (lf 972854491231649800) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 10939383852) (lf 8117459206319666413624) (lf 10805715085)) (node (lf 16443220133) (lf 9150422815860589019164) (lf 16443220133) (lf 16443220133)) (node (lf 118211661586583) (lf 105014366601224) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 990910671452045320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361547) (lf 79169132363792) (lf 134153572876356) (lf 10537361547)) (node (lf 68723839311931) (lf 109956800512044) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369885) (lf 1004423673115541524) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 115458116829196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3195211) (lf 7748461263454904713252) (lf 1335431)) (node (lf 10805813393) (lf 8855419019271705673744) (lf 10805813393) (lf 10805813393)) (node (lf 119310502125765) (lf 1080966172667019322) (lf 119310502125765) (lf 119310502125765)) (node (lf 1126030764498567338) (lf 909835989198389318) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1155085) (lf 89620667195420) (lf 97867943788586) (lf 1155085)) (node (lf 11142112669538808283150) (lf 1080973869248479256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438002440724053245970) (lf 9298140907827865796680) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077785) (lf 828752495148040200) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 120958627840056) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 9298059818845317169180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 122610042732552) (lf 8120901717) (lf 8120901717)) (node (lf 2105567) (lf 7969660049559096819724) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 8855139796094808195088) (lf 990907373722501202) (lf 51129237020685)) (node (lf 532543) (lf 119852807913516) (lf 532543) (lf 532543)) (node (lf 761945) (lf 105014367158308) (lf 761945) (lf 761945)) (node (lf 3490077) (lf 7748371182666264117268) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 7969903257133114802212) (lf 2483200005)) (node (lf 1315106069256880132) (lf 102258474057752) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410282221707) (lf 9150666026733141884986) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679219) (lf 1099000918181838922) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 89620666875928) (lf 9002983978956046925866) (lf 86321394720901)) (node (lf 1466419) (lf 119852807913496) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 8855419052257054507084) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854497302812229816) (lf 97863514603528) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312389) (lf 112161125400640) (lf 9002902924058358759484) (lf 10537312389)) (node (lf 66524279136281) (lf 9298140883638609985564) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278171) (lf 860288693293219852) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658067521) (lf 7969741114352389636108) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 783705505234534416) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 918829986595995694) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 909832139498405930) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 6936804515414115024916) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 93469628776486) (lf 4764917767)) (node (lf 12416508069) (lf 1116988373152940056) (lf 12416508069) (lf 12416508069)) (node (lf 6241755149) (lf 119852807864384) (lf 6241755149) (lf 6241755149)) (node (lf 68727329300565) (lf 14967079004) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9731956875) (lf 837759151358033948) (lf 134152364916786) (lf 9731956875)) (node (lf 12685090995) (lf 981870486713892892) (lf 12685090995) (lf 12685090995)) (node (lf 102762974708232082422267924) (lf 1080983764853276756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846315707) (lf 891820483057057800) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301641) (lf 10939433038) (lf 108864805060676) (lf 31337759301641)) (node (lf 103916399648939) (lf 918836583665713196) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 1099000914021089292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 7969840193544191967244) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 900799095143661584) (lf 270359) (lf 270359)) (node (lf 1026930679425286276) (lf 9150422830154240180278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 1099000916571226162) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 9002893894868871446548) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 7969741127546529169444) (lf 155655)) (node (lf 8191210140627507527822) (lf 9150503874056812068880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933166964745) (lf 981884780365381686) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757368004680) (lf 14966816828) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033517067) (lf 3375485) (lf 7969903258232626429990) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 5235015704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948817) (lf 1080973869248528456) (lf 7583948817) (lf 7583948817)) (node (lf 16712130775) (lf 738671705165299720) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 131952334995500) (lf 8117477220718175928376) (lf 1812111379)) (node (lf 1098981675520901284) (lf 85767141982236) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 9076798001593970114710) (lf 105015306240008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975708) (lf 14764703752) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 79170474541072) (lf 118760544075846) (lf 14698111123)) (node (lf 35738221912093) (lf 1117002666804314156) (lf 35738221912093) (lf 35738221912093)) (node (lf 105181121517887267174711324) (lf 1098983322371915796) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3178773) (lf 118756651761676) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3342667) (lf 7453331372673524531236) (lf 1597579)) (node (lf 319523) (lf 85764859985944) (lf 319523) (lf 319523)) (node (lf 118760746303684) (lf 900822185290563642) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449731119) (lf 972886383981690950) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 734172510832263184) (lf 101166478721066) (lf 42333143965709)) (node (lf 11745452199) (lf 112155823800344) (lf 11745452199) (lf 11745452199)) (node (lf 133605092909203) (lf 112155823816780) (lf 133605092909203) (lf 133605092909203)) (node (lf 66527500640313) (lf 11006148616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944596496403) (lf 1135007172595253302) (lf 7305793462074738245692) (lf 15944596496403)) (node (lf 100617327796375) (lf 8855355975473992138780) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 1564680) (lf 8120901705) (lf 8120901705)) (node (lf 2056415) (lf 6125057699778824273932) (lf 2056415) (lf 2056415))) (node (node (lf 85837127537679366701088780) (lf 837748699420786704) (lf 134154512400466) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 1080981565829988396) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 1098983323445657636) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 9002749779680795328532) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 8117513238520078680100) (lf 11074117765)) (node (lf 30239724199943) (lf 5234851864) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053954476615417994) (lf 109956800512064) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16846332147) (lf 14966997074) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 102265520603160) (lf 6936804531906789441586) (lf 702640716170477700)) (node (lf 11289920815357227327522) (lf 1080981565829988376) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133264076869) (lf 119852807913550) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 972878680487821320) (lf 2056315) (lf 2056315))) (node (node (lf 1677910023) (lf 119857706909760) (lf 115461338054716) (lf 1677910023)) (node (lf 16711622839) (lf 837769590141796396) (lf 16711622839) (lf 16711622839)) (node (lf 12765696388745191374874) (lf 891817738975625228) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056881) (lf 93467883945996) (lf 1056881) (lf 1056881))) (node (node (lf 121508719763613) (lf 6863008529720864587792) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 9150485876150976970798) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 12819185706) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 101165002326036) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 8117396146029278461990) (lf 11208417415)) (node (lf 1400875) (lf 918834384642424856) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 119852807913536) (lf 121509793849485) (lf 121509793849485)) (node (lf 13724936101522781798484) (lf 1564776) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222791) (lf 89620667334684) (lf 7969840217733447778360) (lf 11745222791)) (node (lf 12685041829) (lf 7379481341585722294300) (lf 12685041829) (lf 12685041829)) (node (lf 47834326425623) (lf 1135039055815114836) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 107759119400968) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846101) (lf 138549404860494) (lf 945863680867319876) (lf 48932092846101)) (node (lf 138001394393259) (lf 1116994970222805036) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869909) (lf 860285395295158292) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 7748515293456293724172) (lf 3326211) (lf 3326211))) (node (node (lf 516111) (lf 981863889644290064) (lf 516111) (lf 516111)) (node (lf 98531217785703672605851654) (lf 100061195796534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1004411580903374904) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8117513229723985657876) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 6936741473815424745508) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1080943082922950672) (lf 4362346525) (lf 4362346525)) (node (lf 4899512329) (lf 9150666024534118629430) (lf 4899512329) (lf 4899512329)) (node (lf 7449960523) (lf 1004413780731969604) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476770955) (lf 3506557) (lf 972868785957175334) (lf 11476770955)) (node (lf 33538124849165) (lf 131948912050200) (lf 33538124849165) (lf 33538124849165)) (node (lf 630801) (lf 981894675970031688) (lf 630801) (lf 630801)) (node (lf 16577781975) (lf 882786895388639240) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 837765199141748782) (lf 8117513249515194957880) (lf 5570453523)) (node (lf 1098981675520786580) (lf 1116978477548437532) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 66526426882133) (lf 105015977410568) (lf 66526426882133) (lf 66526426882133)) (node (lf 1139548161054572732) (lf 16375513096) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8043618171440365453450) (lf 1134986279256260624) (lf 972888577166475338) (lf 8043618171440365453450)) (node (lf 11658900734477227884572) (lf 1080976068271767596) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 139103053652125) (lf 882810541331480612) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326229) (lf 1098955282677825548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3277139) (lf 7969876235535350530084) (lf 1089541)) (node (lf 1368227) (lf 918820090991050776) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 9298077849736501100602) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 1099000917913403462) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000833945388945089052676) (lf 89619861864464) (lf 846770195413827626) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1117004865827602456) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970752647314) (lf 1117004865827618892) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554745) (lf 11140382728) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46731190542357) (lf 102265520767034) (lf 8117450201319434911804) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 981870486714171420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 860268902083624972) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023615) (lf 6936714439023520940044) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 79170072051728) (lf 14496366680) (lf 85837127663781805736230924)) (node (lf 11806492703664705601592) (lf 1135039055815114796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876579) (lf 1004413778718703654) (lf 876579) (lf 876579)) (node (lf 3195173) (lf 747678908983590932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 972867686445547556) (lf 13221798021)) (node (lf 12282355879) (lf 131948911886360) (lf 12282355879) (lf 12282355879)) (node (lf 5167996997) (lf 1117002666804314176) (lf 5167996997) (lf 5167996997)) (node (lf 16577880243) (lf 118760074444888) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095354028164) (lf 13086916632) (lf 8117414167024857743410) (lf 918820095354028164)) (node (lf 12282388627) (lf 1117024657037197336) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1080983764853276750) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255266907) (lf 882808885621522440) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838659603) (lf 109964249645128) (lf 118759872987196) (lf 5838659603)) (node (lf 33539064487979) (lf 100060793061420) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 945860934504169484) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050865) (lf 6936804511016068513804) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730829) (lf 819734302656217104) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115941660810297348) (lf 963865983540953134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 909832140035276850) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 8117414150532183326740) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271623) (lf 3178869) (lf 7748479278952925855782) (lf 13745036271623)) (node (lf 32438747488267) (lf 1080963973643681816) (lf 32438747488267) (lf 32438747488267)) (node (lf 112713499443340) (lf 1080983764853276736) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549875) (lf 16376389748) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973581) (lf 1134996726765027356) (lf 7305793459875714990136) (lf 1140973581)) (node (lf 16443138213) (lf 8855256896282189807644) (lf 16443138213) (lf 16443138213)) (node (lf 12618104419557713690646) (lf 122605479125012) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727329235005) (lf 108858631045128) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054252196339615170568) (lf 136352529055828) (lf 972885278631592004) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 5235015724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605909) (lf 1004410478975811604) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227913) (lf 891789699013197836) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 7527172381168909221904) (lf 1319055) (lf 1319055)) (node (lf 127007083520135) (lf 8043681236124437119030) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 972882535221231672) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 8117540251321749930004) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 7305712384087305895972) (lf 1335429)) (node (lf 270361) (lf 1080943082922999824) (lf 270361) (lf 270361)) (node (lf 7047159881) (lf 918836583665762362) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 13154902084) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3408255) (lf 1098969576328986662) (lf 11476885643)) (node (lf 1351112876580175884) (lf 109956397858840) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 925713) (lf 8855401035659521736776) (lf 925713) (lf 925713)) (node (lf 2039929) (lf 9932275720) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 95668451049518) (lf 972878681561825336) (lf 14161191059)) (node (lf 65424633258023) (lf 900805693018800156) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 111063492804616) (lf 5973401625) (lf 5973401625)) (node (lf 14093889000144529899582) (lf 6567707499954620760076) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 51129237069837) (lf 7526974222785304559632) (lf 134153975529546) (lf 51129237069837)) (node (lf 139100906021021) (lf 131948912164908) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763637916) (lf 1004418176631062564) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522841) (lf 6789140490831622602772) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 7453376408669798318116) (lf 4630585349)) (node (lf 55528357404677) (lf 1080949679992307736) (lf 55528357404677) (lf 55528357404677)) (node (lf 99739700883462732043010058) (lf 963872580610719802) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723048) (lf 1004423676739420234) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000834017453136398098436) (lf 89619861979152) (lf 108863060230186) (lf 81000834017453136398098436)) (node (lf 1433745) (lf 131948912164888) (lf 1433745) (lf 1433745)) (node (lf 64327403610195) (lf 1117004865827668044) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641107641) (lf 11408850952) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981044251920580612) (lf 1080966176089964602) (lf 7453376421863937851452) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 1080949679992766492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221000) (lf 1004393985764278284) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105473) (lf 738667311682322444) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186381) (lf 1116971880478507024) (lf 1098999263142936668) (lf 103914386186381)) (node (lf 565315) (lf 7527091332868290822190) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 12819152934) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 7231889370199221420052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1098968476817358884) (lf 1543577607)) (node (lf 15503646887) (lf 95661806960664) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 1080976068271767616) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056519836713138) (lf 1098997069152944216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239499) (lf 136352529055768) (lf 108863597101106) (lf 3154239499)) (node (lf 16308920467) (lf 900805692213264412) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045589) (lf 1135043453861691470) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 990895278289027080) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 1080973872671359048) (lf 12617318460) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 1116992771199516716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 120410684874907) (lf 105012756545548) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 8117396131735627300876) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 837748699823554576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907571875973) (lf 7379535399074901999670) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 105015306682418) (lf 7047258149) (lf 7047258149)) (node (lf 3195187) (lf 7969876226739257507860) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 7748515307749944885286) (lf 9740205143286557491204)) (node (lf 102816082649227) (lf 900822184887795736) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 1135043453861691456) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549861) (lf 801717702841434120) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214731789) (lf 10939269164) (lf 882806689014251576) (lf 2214731789)) (node (lf 12416491669) (lf 7379535384781250838556) (lf 12416491669) (lf 12416491669)) (node (lf 135804250415303) (lf 122610042732607) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025498824769596) (lf 13556596744) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3959660571) (lf 1135043456478969976) (lf 120959433146436) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 136347495432236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369941) (lf 945860935041040404) (lf 8389369941) (lf 8389369941)) (node (lf 3457291) (lf 909804097522712588) (lf 3457291) (lf 3457291))) (node (node (lf 1269903) (lf 8855337954478412857360) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 918834384776822838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 105015709335608) (lf 16577781959) (lf 16577781959)) (node (lf 3277117) (lf 120956211920916) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 6936723459416915230756) (lf 90117)) (node (lf 1826967) (lf 7896125277042280857616) (lf 1826967) (lf 1826967)) (node (lf 7047028807) (lf 1080963973643878454) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 882810542942093372) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3539321) (lf 7969885243834116915238) (lf 5033271307)) (node (lf 1053944579064422562) (lf 1135009369000722456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 647241) (lf 109956800561224) (lf 647241) (lf 647241)) (node (lf 7986667575) (lf 76972793364488) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970662170764) (lf 10939433004) (lf 891813888269008952) (lf 87970662170764)) (node (lf 16443220117) (lf 9297996768450533867548) (lf 16443220117) (lf 16443220117)) (node (lf 9076798002144061571270) (lf 122606552645640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719037) (lf 118754235842568) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550643867) (lf 900799095143333904) (lf 7969903275824812474438) (lf 12550643867)) (node (lf 33539064438813) (lf 963880277192015916) (lf 33539064438813) (lf 33539064438813)) (node (lf 51132995575837) (lf 105013293416468) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326221) (lf 9002956940865608237068) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3244363) (lf 7969822192339821985828) (lf 1597575)) (node (lf 10805805200) (lf 9298140877041540218896) (lf 10805805200) (lf 10805805200)) (node (lf 118760746303684) (lf 1116994970222854202) (lf 118760746303684) (lf 118760746303684)) (node (lf 1957999) (lf 1004413780866187334) (lf 1957999) (lf 1957999))) (node (node (lf 24740152582155) (lf 10939293740) (lf 6936804527508742930474) (lf 24740152582155)) (node (lf 11142328850567594852390) (lf 1117002666804314136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020455122562727954) (lf 9150666034429723279432) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077753) (lf 882795691481792520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 100066497396790) (lf 9003002001051137835064) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 918820091125661724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 120959097602056) (lf 5973385241) (lf 5973385241)) (node (lf 2105535) (lf 666609717644263436) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 9150287701274697891856) (lf 9003002015344788996178) (lf 51131384569877)) (node (lf 516155) (lf 131948912214060) (lf 516155) (lf 516155)) (node (lf 761889) (lf 11006369828) (lf 761889) (lf 761889)) (node (lf 3522845) (lf 7969732111551181389844) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 909817291662245924) (lf 4630683653)) (node (lf 1351813) (lf 4295327768) (lf 1351813) (lf 1351813)) (node (lf 129206375243915) (lf 9298239979323086733370) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255332435) (lf 1004421478253002834) (lf 8255332435) (lf 8255332435))) (node (node (lf 112709673787525) (lf 10939105304) (lf 120957688315946) (lf 112709673787525)) (node (lf 32439284424723) (lf 131948912214040) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 9298140910026889052236) (lf 64327135158341) (lf 64327135158341)) (node (lf 1121531563521802424) (lf 11945787400) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85771907383428) (lf 10939383872) (lf 8117477222917199183932) (lf 85771907383428)) (node (lf 66524816023577) (lf 9150666010240467468316) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978123) (lf 1004403881369075724) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034801) (lf 747674510937079820) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 783705505637187600) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 95662746632238) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 945860936517435434) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 7231952420594004721684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 7231925408891845099558) (lf 4765048839)) (node (lf 1515687) (lf 1135002771930857496) (lf 1515687) (lf 1515687)) (node (lf 51132458639373) (lf 131948912164928) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434676557187077582389332) (lf 1098999268176199772) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 89620667170844) (lf 7231970454783723536440) (lf 9731956871)) (node (lf 12416606373) (lf 1080949679992438812) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726248130400518164) (lf 1117012562409111636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846250203) (lf 945863679390810120) (lf 16846250203) (lf 16846250203))) (node (node (lf 31338296188949) (lf 119857706909774) (lf 111063828348996) (lf 31338296188949)) (node (lf 103916399648923) (lf 102259816349740) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 860277698713649172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 8117414146134136815628) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 918813493921579024) (lf 270351) (lf 270351)) (node (lf 1026932878448541828) (lf 900819985864589366) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 1004406083345154104) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 891794097059708948) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286727) (lf 3178821) (lf 91270471270436) (lf 286727)) (node (lf 1318945) (lf 79170474983440) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 1080963973643927606) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 1098983325056270396) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 80396297311661228071944203) (lf 3391869) (lf 111061815083046) (lf 80396297311661228071944203)) (node (lf 33538124898341) (lf 5637668888) (lf 33538124898341) (lf 33538124898341)) (node (lf 630857) (lf 1117002666804363336) (lf 630857) (lf 630857)) (node (lf 16712130743) (lf 765693303332175880) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 136350381572140) (lf 909828286778523704) (lf 3422724115)) (node (lf 1098981675520901268) (lf 85767544635420) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1777753) (lf 122607492284424) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975676) (lf 1098999263142838280) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627467) (lf 963849490866044944) (lf 120959567364166) (lf 12550627467)) (node (lf 68723839311917) (lf 1135017065582231596) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766861) (lf 1099000914557960212) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195157) (lf 9002983962463372509196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3490127) (lf 8117414159328276348964) (lf 1335443)) (node (lf 352291) (lf 819740897712504856) (lf 352291) (lf 352291)) (node (lf 14497161414) (lf 8855337977568157040698) (lf 14497161414) (lf 14497161414)) (node (lf 16175194347) (lf 1004421477447696454) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217707533) (lf 89619861700624) (lf 7231970447087142141994) (lf 42334217707533)) (node (lf 11745452175) (lf 963882476215304216) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113218) (lf 963882476215320652) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950812216) (lf 846767993437601800) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46730922074131) (lf 102265520652346) (lf 7453367414664683094076) (lf 46730922074131)) (node (lf 135801968418983) (lf 9298077833243826683932) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 1826824) (lf 5973286937) (lf 5973286937)) (node (lf 2056383) (lf 6272631652368769122316) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 79169132527632) (lf 990910672257384536) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 1080983764853276716) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 1099000915631702052) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 7231871355800711905300) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 115459727441956) (lf 13221601413)) (node (lf 56628540203047) (lf 5637505048) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 963880277192015936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 1098993770618060882) (lf 16443662547) (lf 16443662547))) (node (node (lf 7526974222789667537028) (lf 10939269144) (lf 101167015591986) (lf 7526974222789667537028)) (node (lf 11289920813158002606098) (lf 1117010363385823256) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672078421) (lf 131948912214094) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615707) (lf 990893079265738760) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 131952334995520) (lf 9002956967253887303740) (lf 3691192343)) (node (lf 16711622839) (lf 100059853537324) (lf 16711622839) (lf 16711622839)) (node (lf 12765696388745191309338) (lf 1004411577950584844) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8657969217) (lf 6789203536828359393292) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 819734301314039824) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943860034904130) (lf 918829986730311726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 14966669354) (lf 1925283) (lf 1925283)) (node (lf 3506477) (lf 9002839851673342902292) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 101166210285606) (lf 13355901063)) (node (lf 32438747504683) (lf 100060793061400) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 131948912214080) (lf 121509793800333) (lf 121509793800333)) (node (lf 13724936103172250566740) (lf 1826920) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 783705509597364358) (lf 981874339434151964) (lf 8117414170323392626744) (lf 783705509597364358)) (node (lf 12685041813) (lf 819740898383806492) (lf 12685041813) (lf 12685041813)) (node (lf 12618104419557713788998) (lf 1135043453861691476) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 13153894408) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846089) (lf 117660831105108) (lf 115461874925636) (lf 48932092846089)) (node (lf 102816351084699) (lf 1135009369000722476) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 1004400583371014164) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 7969876222341210996748) (lf 3350935) (lf 3350935))) (node (node (lf 10551816850932691550222) (lf 1080943082922835984) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 98531217821732469624815622) (lf 1080963973643763766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 1004413779926663224) (lf 7449944167) (lf 7449944167)) (node (lf 3309881) (lf 945837292588253204) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 7305676355290286866468) (lf 1106053)) (node (lf 270365) (lf 1116971880478785552) (lf 270365) (lf 270365)) (node (lf 57730333745221) (lf 9298239977124063477814) (lf 57730333745221) (lf 57730333745221)) (node (lf 8255266891) (lf 1004418178778546244) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 3539325) (lf 118758396592166) (lf 13624254603)) (node (lf 11068316684945203691532) (lf 136347495432216) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7583932433) (lf 1080973869248577608) (lf 7583932433) (lf 7583932433)) (node (lf 16577781943) (lf 945837291111350280) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 95668450885678) (lf 115461069619256) (lf 10134659219)) (node (lf 1499191) (lf 1134992876326354972) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 107764957872136) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609204125884) (lf 6051198665889813790732) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1286173) (lf 702640709660016656) (lf 118760812511306) (lf 1286173)) (node (lf 11658900736126696652828) (lf 1117004865827602476) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 138553297944780) (lf 1004410480049553444) (lf 138553297944780) (lf 138553297944780)) (node (lf 3375385) (lf 134149814779916) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3293523) (lf 8117450188125295378468) (lf 872488965)) (node (lf 1400995) (lf 85767141687320) (lf 1400995) (lf 1400995)) (node (lf 58829040082955) (lf 102260219166778) (lf 58829040082955) (lf 58829040082955)) (node (lf 16040911023) (lf 945866985240674378) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 107212047908880) (lf 103365502009386) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 1135019264605519896) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 963882476215369804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775325369) (lf 846770192460890120) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182728842672787832836) (lf 102265520816186) (lf 882808888037507132) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 1080949679992717340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376776) (lf 1004384090159480844) (lf 14564376776) (lf 14564376776)) (node (lf 1958111) (lf 7231862344203410636812) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 79170474704912) (lf 1098997064119681112) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 1135043453861691436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 1004418176765280294) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 91269397528596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 882795696851353733) (lf 3514795) (lf 118758262374436) (lf 882795696851353733)) (node (lf 11745419399) (lf 136347495268376) (lf 11745419399) (lf 11745419399)) (node (lf 6241755211) (lf 1135017065582231616) (lf 6241755211) (lf 6241755211)) (node (lf 16846315731) (lf 122610042863704) (lf 16846315731) (lf 16846315731))) (node (node (lf 918820095555379332) (lf 117658683621400) (lf 103366038880306) (lf 918820095555379332)) (node (lf 16308953267) (lf 1135039055815114776) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1135026961187029070) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255266875) (lf 891816085010481160) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838921751) (lf 109962102210632) (lf 990895279094595644) (lf 5838921751)) (node (lf 33539064422427) (lf 100061195714604) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003542139083) (lf 1004418175020449804) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018097) (lf 7231952416195958210572) (lf 17249018097) (lf 17249018097))) (node (node (lf 6936696433977169445004) (lf 8855256889685120040976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115943859833552900) (lf 1080959575597416494) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1004413779524010034) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 103364025614356) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133852274697) (lf 3195253) (lf 8117414160427787976742) (lf 40133852274697)) (node (lf 90068884532267570048622626) (lf 1116992771199516696) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120960038027404) (lf 1135026961187029056) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104933028069) (lf 666609712007053320) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973577) (lf 95668450738220) (lf 7748515317645549535288) (lf 1140973577)) (node (lf 16443138197) (lf 9150404801462079504412) (lf 16443138197) (lf 16443138197)) (node (lf 119311441748167) (lf 122608700391487) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227619388) (lf 13288128520) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 84628054252200188107210760) (lf 138549404860500) (lf 118760409858116) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 5637668908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 1004411578487455764) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260681) (lf 108861046964236) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 900799095546380304) (lf 1564833) (lf 1564833)) (node (lf 1035945575462789314) (lf 8855337975369133785142) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 1004421476508172344) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 118757188632596) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 97867541135396) (lf 1597573)) (node (lf 4362346513) (lf 1116971880478834704) (lf 4362346513) (lf 4362346513)) (node (lf 5973286921) (lf 102259816398906) (lf 5973286921) (lf 5973286921)) (node (lf 16846250187) (lf 14966882372) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3441023) (lf 134151559610406) (lf 13624369291)) (node (lf 1433647) (lf 109956800512024) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9150548940839411433544) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 1098959680723648520) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 981880387217866798) (lf 118759604551736) (lf 12013723795)) (node (lf 65424633159703) (lf 8043681221830785957916) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 122609103093768) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105595) (lf 6789068428839538032652) (lf 2105595) (lf 2105595))) (node (node (lf 33537319477269) (lf 702640711941718032) (lf 8117540285406610391122) (lf 33537319477269)) (node (lf 16980091037) (lf 136347495546924) (lf 16980091037) (lf 16980091037)) (node (lf 138553297830044) (lf 972882533879054372) (lf 138553297830044) (lf 138553297830044)) (node (lf 3391773) (lf 6936714443421567451156) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 7969885242734605287460) (lf 1409392645)) (node (lf 1315075282931302404) (lf 1116978477548142616) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 99740291179273090748661770) (lf 1080966172667183162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17181843694) (lf 13557555274) (lf 17181843694) (lf 17181843694))) (node (node (lf 86321394720907) (lf 981874338628845584) (lf 111062083518506) (lf 86321394720907)) (node (lf 1974447) (lf 136347495546904) (lf 1974447) (lf 1974447)) (node (lf 48933972369429) (lf 1135019264605585484) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956054201) (lf 846774590507466760) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981046450943836164) (lf 1116994973108994106) (lf 8117459208518689669180) (lf 10182981046450943836164)) (node (lf 1515577) (lf 1116978477548601372) (lf 1515577) (lf 1515577)) (node (lf 16644776136) (lf 860280996711710732) (lf 16644776136) (lf 16644776136)) (node (lf 8658067577) (lf 90169349013516) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 1134986279256424464) (lf 134155183489116) (lf 121506572230797)) (node (lf 581699) (lf 9150404811357684154414) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 14966636582) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 93468420816916) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 134151425392676) (lf 2617319431)) (node (lf 15503515783) (lf 900815587817930776) (lf 15503515783) (lf 15503515783)) (node (lf 51132458688525) (lf 1117004865827602496) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007157) (lf 1099000919121363032) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 138549404860440) (lf 115460666966066) (lf 5301723147)) (node (lf 133603213631667) (lf 918820090991181852) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 981902372551442516) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 103361072824328) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 1080973874818842696) (lf 134153036005436) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 1135007169977434156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855771) (lf 12818939916) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195139) (lf 828739304229896204) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 7379535378184181071888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878649893058) (lf 7527109351664846848054) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 12819251250) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 8117450179329202356244) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205143287027277830) (lf 3375481) (lf 7969876236634862157862) (lf 9740205143287027277830)) (node (lf 129205167055019) (lf 102259816349720) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920480632667160590) (lf 918844280381472840) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135043461982863588) (lf 828739301008310280) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2214731785) (lf 109962102112300) (lf 107764488110136) (lf 2214731785)) (node (lf 16443187365) (lf 7527109337371195686940) (lf 16443187365) (lf 16443187365)) (node (lf 119311441649815) (lf 105012755791880) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245789) (lf 990907372917112840) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 702640708586242064) (lf 9003002007648207601732) (lf 6107144219)) (node (lf 1548349) (lf 138546787123244) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1004418175557320724) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 111060070252556) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 9150485859658302554128) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 8855355989767643299894) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 12819300408) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 9003001981259928535060) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 7453232293481722200100) (lf 155653)) (node (lf 1564815) (lf 8043699229632225706000) (lf 1564815) (lf 1564815)) (node (lf 4899528713) (lf 1116992771199713334) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860044900) (lf 1004421476776607804) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885804043) (lf 3187075) (lf 108862791794726) (lf 2885804043)) (node (lf 1053937981793255562) (lf 109955995140120) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 925775) (lf 963880277192065096) (lf 925775) (lf 925775)) (node (lf 16712130803) (lf 9395339272) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 117658683621420) (lf 108863999754296) (lf 1204243)) (node (lf 16443023509) (lf 900805692213428252) (lf 16443023509) (lf 16443023509)) (node (lf 9076798002144061571222) (lf 122606686879752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224522429) (lf 14496235528) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698127515) (lf 918813493921251344) (lf 111063962566726) (lf 14698127515)) (node (lf 68723570860077) (lf 981894675969933356) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 12819005460) (lf 68725718556701) (lf 68725718556701)) (node (lf 3457297) (lf 8117540246923703418892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3260747) (lf 101166076067876) (lf 1204363)) (node (lf 1335331) (lf 9150666003643397701648) (lf 1335331) (lf 1335331)) (node (lf 118760746303684) (lf 1135009369000771642) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584210991) (lf 945864786217418822) (lf 7584210991) (lf 7584210991))) (node (node (lf 42332338626571) (lf 138549404860483) (lf 7231952432688632627242) (lf 42332338626571)) (node (lf 11142328850567594852366) (lf 1135017065582231576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 9298239987019668127816) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305946681) (lf 891802890870751240) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 12348883000) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 918820091528314908) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 122610311200776) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056439) (lf 81373255860236) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 9297861653864642740240) (lf 14093713490) (lf 51131384569869)) (node (lf 516151) (lf 136347495596076) (lf 516151) (lf 516151)) (node (lf 1585337443753328672) (lf 12819136548) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3359007) (lf 8117306064141126238228) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 111061680865316) (lf 4630814725)) (node (lf 1876133) (lf 109955994976280) (lf 1876133) (lf 1876133)) (node (lf 1053962173263995074) (lf 918844280247222336) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7718199347) (lf 1004423677276291154) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479126669) (lf 13086588952) (lf 11409358890) (lf 112710479126669)) (node (lf 63225878470707) (lf 136347495596056) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 9150666036628746534988) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315055288) (lf 846777889042399240) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1237015) (lf 13086867520) (lf 111063291478076) (lf 1237015)) (node (lf 1405189058262908952) (lf 9298239962830412316700) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 51133398212635) (lf 882810539720867852) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056889) (lf 91268860657676) (lf 1056889) (lf 1056889))) (node (node (lf 103914654638221) (lf 8043564121643404345360) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 95663149285422) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 990896932791222314) (lf 1892515) (lf 1892515)) (node (lf 3375405) (lf 7748461254658811691028) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 97867675353126) (lf 11208351879)) (node (lf 1515685) (lf 837769590141796376) (lf 1515685) (lf 1515685)) (node (lf 121509793849541) (lf 136347495546944) (lf 121509793849541) (lf 121509793849541)) (node (lf 13724936103172250681444) (lf 1099000919389798492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745239183) (lf 900809546141335580) (lf 7305757431078695960632) (lf 11745239183)) (node (lf 12416606357) (lf 1116978477548273692) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 1135026961187029076) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 972885277557686280) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 131952334995534) (lf 7969939303522319876164) (lf 31337759285257)) (node (lf 138001394393267) (lf 102260219002924) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 1004393986301149204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 846753702739410956) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 79170072215568) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 918834384642506806) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 882810542673657912) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 108861583835156) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 9002758795676143108132) (lf 155659)) (node (lf 2214830105) (lf 963849490866487312) (lf 2214830105) (lf 2214830105)) (node (lf 5973286981) (lf 1116992771199762486) (lf 5973286981) (lf 5973286981)) (node (lf 13282196226605860028488) (lf 1099000917242314812) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9597722763) (lf 3416479) (lf 115459861659686) (lf 9597722763)) (node (lf 24741897609229) (lf 117653516058648) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583932489) (lf 1135017065582280776) (lf 7583932489) (lf 7583932489)) (node (lf 16577880279) (lf 828743699054886920) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 136352529055788) (lf 111063023042616) (lf 5570207763)) (node (lf 1098979476094877844) (lf 981870486714056732) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 5973401685) (lf 105015708942344) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 851976) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111115) (lf 1080943082922508304) (lf 13288407110) (lf 14698111115)) (node (lf 68723839311901) (lf 112155421147180) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733389981) (lf 1004400584444756004) (lf 121510733389981) (lf 121510733389981)) (node (lf 3277077) (lf 120955675049996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3162451) (lf 103365099356196) (lf 1597587)) (node (lf 417827) (lf 85766202163224) (lf 417827) (lf 417827)) (node (lf 14497161412) (lf 9150485882748046737466) (lf 14497161412) (lf 14497161412)) (node (lf 16175194343) (lf 13289119814) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217805837) (lf 783715955024183312) (lf 7748479281151949111338) (lf 42334217805837)) (node (lf 16040452267) (lf 981896874993221656) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 981896874993238092) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445145505848) (lf 972868784883023880) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190509587) (lf 900822184887869498) (lf 7748515319844572790844) (lf 46731190509587)) (node (lf 135801968418967) (lf 85767544750108) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901657) (lf 134153237331976) (lf 8120901657) (lf 8120901657)) (node (lf 2023663) (lf 6567779557548658819084) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 900799095143497744) (lf 120960775323736) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 1135026961187029036) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 1004403883113906214) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 7748380189865518874644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 9002956954059747770404) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 117653515894808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173196812426) (lf 981894675969933376) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 1099000918718709842) (lf 16443662515) (lf 16443662515))) (node (node (lf 918813498284261508) (lf 109962102112280) (lf 7231970451485188653106) (lf 918813498284261508)) (node (lf 11289920815357025861650) (lf 1080983764853276696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133264076821) (lf 136347495596110) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615675) (lf 101162049536008) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 131954482479168) (lf 8117540273311982485564) (lf 5838675991)) (node (lf 2039993) (lf 900819985864507436) (lf 2039993) (lf 2039993)) (node (lf 121510733439179) (lf 909832137485139980) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056833) (lf 6936777489418304241676) (lf 1056833) (lf 1056833))) (node (node (lf 121506572181645) (lf 7379517363785671557136) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 95663149400110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 1098983323848310826) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 7231970434992514236436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 7231970444888118886438) (lf 13356032135)) (node (lf 25841543503883) (lf 100061195714584) (lf 25841543503883) (lf 25841543503883)) (node (lf 120960038027460) (lf 136347495596096) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104933028083) (lf 134153237332072) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 1080953531236483100) (lf 846777891995222072) (lf 1187857)) (node (lf 16443220147) (lf 819740899725983772) (lf 16443220147) (lf 16443220147)) (node (lf 12617969311018801217558) (lf 9298276025712291807322) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 68727732084829) (lf 1098986069003108360) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 84626873552489231146975240) (lf 119857706909780) (lf 9002956971651933814852) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 109955995140140) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369947) (lf 860288693830090772) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 107761535320076) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 1116971880478670864) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 1135007169977516086) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 945860937456959544) (lf 7986815079) (lf 7986815079)) (node (lf 3326265) (lf 115458653700116) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 93469494558756) (lf 1138821)) (node (lf 2214797329) (lf 1134986279256702992) (lf 2214797329) (lf 2214797329)) (node (lf 48933166948361) (lf 9298276005921082507318) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181262891) (lf 1004421477313478724) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3359103) (lf 120957419880486) (lf 11476787339)) (node (lf 1351112876580225060) (lf 138546787123224) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 925769) (lf 1117002666804412488) (lf 925769) (lf 925769)) (node (lf 16577650871) (lf 972858889278226440) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 918829992434565166) (lf 9002956965054864048184) (lf 10403094675)) (node (lf 31339772796967) (lf 7527172387765978988572) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401673) (lf 122608700391432) (lf 5973401673) (lf 5973401673)) (node (lf 1007735) (lf 6124985642184786214924) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025429) (lf 702640711002193936) (lf 120959835799626) (lf 33537051025429)) (node (lf 12685107357) (lf 1135019264605519916) (lf 12685107357) (lf 12685107357)) (node (lf 121510666272924) (lf 909832139095752740) (lf 121510666272924) (lf 121510666272924)) (node (lf 3424537) (lf 6125057704176870785044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 107763145932836) (lf 1409359877)) (node (lf 1466531) (lf 85767544340504) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 1116994970222968890) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913796782) (lf 1004418179181199434) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81000834017453136398098442) (lf 900827137522073616) (lf 882798992432857130) (lf 81000834017453136398098442)) (node (lf 131403384971431) (lf 5637783576) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076883) (lf 981896874993287244) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283609) (lf 882798990016725000) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 83418980732527781374738436) (lf 963872585778118714) (lf 107764756545596) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 1134992876326469660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644776150) (lf 860277698176778252) (lf 16644776150) (lf 16644776150)) (node (lf 1958079) (lf 7305649320498383061004) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186389) (lf 963849490866208784) (lf 134154915053656) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 819750793988456494) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 1004421475300212774) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 9002758786880050085908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3539297) (lf 120957285662756) (lf 1105927)) (node (lf 15503581351) (lf 138546786959384) (lf 15503581351) (lf 15503581351)) (node (lf 5167996941) (lf 112155421147200) (lf 5167996941) (lf 5167996941)) (node (lf 16846315699) (lf 14497079384) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 117660831105048) (lf 882803390479368242) (lf 1171471)) (node (lf 12550824083) (lf 1135043453861691416) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045637) (lf 1117024657037197390) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 945859281344233480) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 109964249694280) (lf 120958896275516) (lf 12282159251)) (node (lf 32439015923739) (lf 963870381587218476) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1004421473555382284) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304157634800) (lf 7748461250260765179916) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 8117288054694580748428) (lf 9150404794865009737744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840344261) (lf 9150666020136072118318) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 990896933328093234) (lf 7852597349) (lf 7852597349)) (node (lf 3522863) (lf 9002857866071852417044) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9739988966106397196292) (lf 3277173) (lf 103365233573926) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 1135007169977434136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960037978252) (lf 1117024657037197376) (lf 120960037978252) (lf 120960037978252)) (node (lf 16980582645) (lf 738667307118723080) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143082815497) (lf 100066497314860) (lf 7969876246530466807864) (lf 18143082815497)) (node (lf 12685090965) (lf 9297978754052024352796) (lf 12685090965) (lf 12685090965)) (node (lf 135804250415315) (lf 122609103093823) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658288700) (lf 945866977925742600) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107194376) (lf 1080983768276009050) (lf 9002983993249698086980) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 117653516058668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 909832138022010900) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293449) (lf 9002902897670079692812) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 900799095949033488) (lf 1826977) (lf 1826977)) (node (lf 963880284776317062) (lf 9150485880549023481910) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 990896933730746424) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 9002983966861419020308) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 6936804524210208047140) (lf 1138823)) (node (lf 270353) (lf 1134986279256752144) (lf 270353) (lf 270353)) (node (lf 7047028745) (lf 102260219052090) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 1098986074036666436) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3506559) (lf 6936777505910978658346) (lf 13624500363)) (node (lf 25841409253391) (lf 963880277192015896) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 8855419050058031251528) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440295481) (lf 747687700647411720) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 9002983986652628320312) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 8855337961075482624028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882073) (lf 115461539381256) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105591) (lf 7231790286609372577804) (lf 2105591) (lf 2105591))) (node (node (lf 51129505521677) (lf 702640712344371216) (lf 118761349382226) (lf 51129505521677)) (node (lf 138551150198940) (lf 138546787237932) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 1004421475165995044) (lf 1827035) (lf 1827035)) (node (lf 3440925) (lf 7231862348601457147924) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 108862657576996) (lf 2483134469)) (node (lf 1315106069726666786) (lf 1134992876326060056) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 99740291233316286277107722) (lf 1116994970223018042) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 14966931530) (lf 1990771) (lf 1990771))) (node (node (lf 112709673787531) (lf 1080953530431176720) (lf 972870984980430890) (lf 112709673787531)) (node (lf 1974417) (lf 138546787237912) (lf 1974417) (lf 1974417)) (node (lf 51132995625029) (lf 8855401037858544992332) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284696) (lf 882803388063301640) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10182981046451145187332) (lf 1135009371618508858) (lf 891816087292264508) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 1134992876326518812) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 860285394758287372) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 6936723446222775697420) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730843) (lf 783705504295010320) (lf 16375513192) (lf 121508719730843)) (node (lf 614467) (lf 837765193840148526) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1099000915765919782) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 801722104512135188) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 6936741474914936373286) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 95662746484760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241755205) (lf 1135019264605519936) (lf 6241755205) (lf 6241755205)) (node (lf 68727597867093) (lf 120959097700444) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154239495) (lf 89620667007004) (lf 118759201898546) (lf 3154239495)) (node (lf 133603213598867) (lf 85767141818396) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632900) (lf 1080981565829988436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980598971) (lf 12616957960) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 1117002671837872200) (lf 7969885260326791331908) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 102258876825644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 14966423564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 101164465455116) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 9150422809263519252496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 918844288368394372) (lf 837769591886659638) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564517) (lf 14966734898) (lf 7852564517) (lf 7852564517)) (node (lf 3309875) (lf 882786897804951572) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205143287027277828) (lf 3424633) (lf 882796793409601574) (lf 9740205143287027277828)) (node (lf 129204361715851) (lf 102260219002904) (lf 129204361715851) (lf 129204361715851)) (node (lf 647245) (lf 918844280784126024) (lf 647245) (lf 647245)) (node (lf 2023543) (lf 846753699786227720) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 109964249595948) (lf 9002893914660080746552) (lf 10035172900632860393480)) (node (lf 16443187349) (lf 837755297832845340) (lf 16443187349) (lf 16443187349)) (node (lf 135804250415255) (lf 105013292728328) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067245757) (lf 14093533192) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389979) (lf 79167790186512) (lf 13154189380) (lf 6107389979)) (node (lf 35738222026797) (lf 918844280247222316) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369933) (lf 1004421474092253204) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 9002920912068589207564) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 9298059812248247402512) (lf 1826971) (lf 1826971)) (node (lf 4899528773) (lf 9150503894947532996662) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 14966784056) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 9932963860) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 7748380198661611896868) (lf 90119)) (node (lf 1826959) (lf 8855355968876922372112) (lf 1826959) (lf 1826959)) (node (lf 57730333745223) (lf 1135007169977630774) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 12819333180) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885902347) (lf 3219847) (lf 9002902911963730853926) (lf 2885902347)) (node (lf 1053944578863022218) (lf 112155286831128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 647185) (lf 981894675969982536) (lf 647185) (lf 647185)) (node (lf 16712130791) (lf 1098955282677071880) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 119857706909740) (lf 7969903268128231079992) (lf 1543675923)) (node (lf 846777896962130068) (lf 918820090991345692) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9076798002144061472918) (lf 105014769303560) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664395965) (lf 1098997064119549960) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627475) (lf 79170071887888) (lf 972886378143219782) (lf 12550627475)) (node (lf 68723570860061) (lf 1080973869248479276) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718491165) (lf 14966489108) (lf 68725718491165) (lf 68725718491165)) (node (lf 3490065) (lf 972854492306014220) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3293515) (lf 7305757420083579682852) (lf 1335435)) (node (lf 303139) (lf 9298239956233342550032) (lf 303139) (lf 303139)) (node (lf 13490503876) (lf 7527172404258653405242) (lf 13490503876) (lf 13490503876)) (node (lf 7449960527) (lf 1004418178912763974) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957921293) (lf 89619861536784) (lf 8117396148228301717546) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 112155421147160) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 9298276015816687157320) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621024313) (lf 972867685371379720) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1220629) (lf 1080971125167358006) (lf 134152767569976) (lf 1220629)) (node (lf 101717107859607) (lf 8043699236229295472668) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 12818645000) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056431) (lf 9002677717688710758412) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 819734300642869264) (lf 1098993765584797778) (lf 85835946946058649289785356)) (node (lf 516143) (lf 138546787287084) (lf 516143) (lf 516143)) (node (lf 843877) (lf 14966620196) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 90169885884436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 9002920925262728740900) (lf 10000375941)) (node (lf 1368103) (lf 112155286667288) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 109956397858880) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16577896691) (lf 14094426194) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093893) (lf 95668450738200) (lf 134151828045866) (lf 112710479093893)) (node (lf 11289668611578869858322) (lf 138546787287064) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327135158293) (lf 117653516222542) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410180837560) (lf 882806686598234120) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1677910035) (lf 10939433024) (lf 945859282820808764) (lf 1677910035)) (node (lf 1515703) (lf 9298275991627431346204) (lf 1515703) (lf 1515703)) (node (lf 50033349713947) (lf 1004410478438940684) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658034753) (lf 9002758782482003574796) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682637) (lf 9150368766067990708240) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 1116988373153087534) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 105014769811498) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 8117396136133673811988) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 6936804525309719674918) (lf 13355835527)) (node (lf 12349391012) (lf 900819985864507416) (lf 12349391012) (lf 12349391012)) (node (lf 112713566560397) (lf 138546787237952) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724918087124272316500) (lf 852031) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222795) (lf 89620667285532) (lf 7453331383668640809016) (lf 11745222795)) (node (lf 16443187379) (lf 1134992876326191132) (lf 16443187379) (lf 16443187379)) (node (lf 48934106587207) (lf 1117024657037197396) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 990899676335603720) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945329673) (lf 136350381572174) (lf 8117513256112264724548) (lf 48929945329673)) (node (lf 103916399583387) (lf 1080966172666970156) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 860280997248581652) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 103363488743436) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 79170474868752) (lf 221199) (lf 221199)) (node (lf 98530627489893313900199942) (lf 100060793143350) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134155788124324) (lf 1004410481391730744) (lf 134155788124324) (lf 134155788124324)) (node (lf 3178809) (lf 7969939277134040809492) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 6789167521225479897124) (lf 286739)) (node (lf 2214830097) (lf 981863889644404752) (lf 2214830097) (lf 2214830097)) (node (lf 7047028805) (lf 1135007169977679926) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 1004411581708681284) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3473789) (lf 9002956955159259398182) (lf 10403029131)) (node (lf 33538124898317) (lf 119852807749656) (lf 33538124898317) (lf 33538124898317)) (node (lf 925773) (lf 963880277192114248) (lf 925773) (lf 925773)) (node (lf 16577880247) (lf 846758097832804360) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 138549404860460) (lf 7969939296925250109496) (lf 5570256915)) (node (lf 1098981675118133396) (lf 1080949679992602652) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 48934106603593) (lf 122607894986760) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153060609606779068) (lf 134148204068872) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698373275) (lf 1116971880478343184) (lf 134153707094086) (lf 14698373275)) (node (lf 68723570745373) (lf 112155823800364) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 1004403882979688484) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293461) (lf 9396092940) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 7748515306650433257508) (lf 7158066364012550996100)) (node (lf 1351843) (lf 900805692213133336) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 9298059835337991585850) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 14966898758) (lf 16175194287) (lf 16175194287))) (node (node (lf 80999653353768227677749252) (lf 837759150552727568) (lf 8117414162626811232298) (lf 80999653353768227677749252)) (node (lf 11745419407) (lf 1080976068271767576) (lf 11745419407) (lf 11745419407)) (node (lf 1089988771729391762) (lf 1080976068271784012) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554777) (lf 91266444738568) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944596496389) (lf 918836589504331834) (lf 7969876248729490063420) (lf 15944596496389)) (node (lf 135801968320663) (lf 963856087936253980) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 134155384815624) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023647) (lf 6789140486433576091660) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663780156267462668) (lf 918813493921415184) (lf 9003002018643323879512) (lf 85837127663780156267462668)) (node (lf 11806208975238779568160) (lf 1117024657037197356) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 1004410480183771174) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 8117315071340380995604) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 8117540260117842952228) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 119852807585816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 1080973869248479296) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 1004423677678944344) (lf 16577880275) (lf 16577880275))) (node (node (lf 918820095555379338) (lf 109964249595928) (lf 7748479285549995622450) (lf 918820095555379338)) (node (lf 12550856883) (lf 1135026961187029016) (lf 12550856883) (lf 12550856883)) (node (lf 64327403610181) (lf 138546787287118) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332411) (lf 12348489736) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691175955) (lf 138549404860480) (lf 972880880585080892) (lf 3691175955)) (node (lf 1531963) (lf 918834384642424876) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 1004413776973873164) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050873) (lf 97865930522636) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730837) (lf 7527091316375616405520) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681079912863791333380) (lf 1116988373153202222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1004410480989077554) (lf 1990819) (lf 1990819)) (node (lf 3408175) (lf 7969840197942238478356) (lf 3408175) (lf 3408175)))) (node (node (node (lf 891803995751956615) (lf 3482023) (lf 7305757421183091310630) (lf 891803995751956615)) (node (lf 58827026571307) (lf 981884780365135896) (lf 58827026571307) (lf 58827026571307)) (node (lf 990904631520952460) (lf 138546787287104) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114419) (lf 16376127604) (lf 16712114419) (lf 16712114419))) (node (node (lf 9346855575561) (lf 1116982328255512604) (lf 103366441533496) (lf 9346855575561)) (node (lf 12013838485) (lf 8043600157037493141532) (lf 12013838485) (lf 12013838485)) (node (lf 12618104419557713788950) (lf 9298276037806919712880) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 70926889558109) (lf 972886377069330440) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 84628054252200188107210772) (lf 131952334995540) (lf 8117540277710028996676) (lf 84628054252200188107210772)) (node (lf 138001260044443) (lf 112155286831148) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869853) (lf 882810540257738772) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 9002893890470824935436) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 1134986279256588304) (lf 1319063) (lf 1319063)) (node (lf 118210990497927) (lf 900819986267308086) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 1004418177973239864) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 9002956945263654748180) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 6936777502612443775012) (lf 1204357)) (node (lf 4362346521) (lf 981863889644453904) (lf 4362346521) (lf 4362346521)) (node (lf 57729259970569) (lf 900822184887844922) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 107764958167108) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3383707) (lf 11140923430) (lf 13624270987)) (node (lf 1351112876580225036) (lf 918844280247222296) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 598033) (lf 1135017065582329928) (lf 598033) (lf 598033)) (node (lf 9150697582724241866934) (lf 990873288056143880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 95668451000366) (lf 8117540271112959230008) (lf 12013707411)) (node (lf 30239992635415) (lf 900805692616146972) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 108864469516296) (lf 8120901719) (lf 8120901719)) (node (lf 1007727) (lf 6272559594774731063308) (lf 1007727) (lf 1007727))) (node (node (lf 51129237069845) (lf 7379400270195359711248) (lf 13556842570) (lf 51129237069845)) (node (lf 16980091067) (lf 5637783596) (lf 16980091067) (lf 16980091067)) (node (lf 138553297944732) (lf 1004413778584485924) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490073) (lf 6272631656766815633428) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 9002893903664964468772) (lf 2483101701)) (node (lf 1351717) (lf 981870486713761816) (lf 1351717) (lf 1351717)) (node (lf 58829174300683) (lf 1135009369000886330) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974385) (lf 1004421477716131914) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136196747268) (lf 79170071978000) (lf 107763548586026) (lf 81000834017453136196747268)) (node (lf 8781505959233624260750) (lf 117653516173336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 1080976068271833164) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956283577) (lf 93465468026888) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981046451145187346) (lf 981886984287633466) (lf 9002893916859104002108) (lf 10182981046451145187346)) (node (lf 9076653869361651826838) (lf 981870486714220572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221000) (lf 1004392886252634124) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445859000902036996286) (lf 7969732107153134878732) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230805) (lf 1080943082922672144) (lf 14764802140) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 7379517380278345973806) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 1004423674323501094) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 6936741465019331723284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 11006705700) (lf 1006706695)) (node (lf 12282290311) (lf 819750793317302296) (lf 12282290311) (lf 12282290311)) (node (lf 51132458688581) (lf 112155823800384) (lf 51132458688581) (lf 51132458688581)) (node (lf 16309182643) (lf 14967046232) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 119857706909720) (lf 107764085456946) (lf 3154255887)) (node (lf 16308986035) (lf 85766202294300) (lf 16308986035) (lf 16308986035)) (node (lf 51132995510293) (lf 1135039055815114830) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 972880879511109640) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 963880284506996808) (lf 9003002003250161090620) (lf 14429642899)) (node (lf 67623924949035) (lf 1080963973643681836) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 1004423672578670604) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 7969822179145682452492) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 9297978747454954586128) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112713432342661) (lf 837769590544482358) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1004423675128807474) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 7748515297854340235284) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205138888510980100) (lf 3309941) (lf 9002857875967457067046) (lf 9740205138888510980100)) (node (lf 90068884532266470469812234) (lf 102258876825624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302214727) (lf 1135039055815114816) (lf 5302214727) (lf 5302214727)) (node (lf 16712114405) (lf 747674506507681800) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140957193) (lf 102265520603180) (lf 8117450199120411656248) (lf 1140957193)) (node (lf 16443220153) (lf 837755296893321244) (lf 16443220153) (lf 16443220153)) (node (lf 119311441748119) (lf 122609640030271) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227422780) (lf 972888576092618760) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1269787) (lf 1117012565295038554) (lf 990899677141106756) (lf 1269787)) (node (lf 9224227824150619963546) (lf 131948912050220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 1004413777510744084) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 7969903243938975268876) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 8043681215233716191248) (lf 1269911) (lf 1269911)) (node (lf 1035937878814244998) (lf 9298059833138968330294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 1004423675531460664) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 990873288862040084) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 7231952429390097743908) (lf 1204359)) (node (lf 532513) (lf 9150548910053085855760) (lf 532513) (lf 532513)) (node (lf 57730333745161) (lf 981886979388473402) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 1099000917779185732) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7969795174040592597034) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 981894675969933336) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 9150566955237920948296) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122665) (lf 765702099425329160) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 1135002774548742190) (lf 990893080071340088) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 9150485866255372320796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 122609640030216) (lf 5973385289) (lf 5973385289)) (node (lf 2105583) (lf 7748299120674179547148) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 8043483056850111528976) (lf 9002984000946279481426) (lf 33537050976269)) (node (lf 1564735) (lf 117653516222508) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1004423674189283364) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 7305649324896429572116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 9002902910864219226148) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 100059182366744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314784459) (lf 9150566947541339553850) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679251) (lf 1098989372571549770) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093899) (lf 1134996725959720976) (lf 118758665027626) (lf 112710479093899)) (node (lf 16107552912) (lf 117653516222488) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045651) (lf 9150548943038434689100) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284664) (lf 972875381952888840) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312403) (lf 109962102112320) (lf 108864268189756) (lf 10537312403)) (node (lf 66524816023607) (lf 8855401011470265925660) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 1004400582834143244) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 7748380185467472363532) (lf 1056893) (lf 1056893))) (node (node (lf 88521223348365) (lf 7527055287578597376016) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 900815587818078254) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 882810541734133802) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 97866467393556) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 7969759143044550311974) (lf 2617368583)) (node (lf 1368229) (lf 1080959575597105176) (lf 1368229) (lf 1368229)) (node (lf 5167947789) (lf 5637783616) (lf 5167947789) (lf 5167947789)) (node (lf 66528306045013) (lf 14765514844) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301985295) (lf 783715955829489692) (lf 11946229810) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 85767544471580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762089264516544363790356) (lf 1117010363385823316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315739) (lf 1098981670956531720) (lf 16846315739) (lf 16846315739))) (node (node (lf 963870385950048390) (lf 112161125417036) (lf 891820485338775620) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 900822184887795756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 1098983321835044876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227907) (lf 9002839847275296391180) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 9297996761853464100880) (lf 270363) (lf 270363)) (node (lf 8412634141899923931268) (lf 8855274924974350483510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1098983324385181746) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 107762072190996) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1138699) (lf 3449251) (lf 107763280150566) (lf 1138699)) (node (lf 129205167022219) (lf 1080966172666970136) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583948877) (lf 8855355999663247949896) (lf 7583948877) (lf 7583948877)) (node (lf 8121147479) (lf 882782497342062600) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 112161125400620) (lf 7969885253729721565240) (lf 9731956877)) (node (lf 12684927125) (lf 8855274910680699322396) (lf 12684927125) (lf 12684927125)) (node (lf 135804116164807) (lf 122605478772744) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067049149) (lf 1098993765584617480) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361555) (lf 819734300642705424) (lf 1098986069003403332) (lf 10537361555)) (node (lf 35738222026781) (lf 109956397858860) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241755165) (lf 990896931314827284) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 7969939272735994298380) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 918813494055895056) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 9298077847537477845046) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 1098983324787834936) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408193) (lf 1098959680724336660) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p35697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d34913525f8c2a497a91fc3c5247d49061e29240a493195c924522b878a48aa904c3b9241148c61e29230a43f0eec90f52078096481a8fcc3c123f1475e2c791d6856f0eb415b428184660a02142c23305090a0e1198282a37f0f148df43df87820f7a2aec59d0ab90f6e1e083da889b0f142264447878a111a222c3c508890cce1d58332866f0eac19b433987560ce2255c3c709550de61d4837886e70ea41b9437187520dc212ec23104b90a1e119828689670f1c25944ad878e12b2284c59f0a11141e2cf85068a0b167c282433187560cc219ac3ab06690b7e11a82de851308cc14443f987860fe21fbc3c307ed0fce1e183f287eb0f0c1fa4449878a1122225c3c5089512c61e384b08a07167c28145658b3a15922b0c59d0ac1157e2ce855e8ac716742b152b987864ae2941c3c7250549be119926ea403167c900520d87564832965c04f1061494e08582cb24a604ea964c16f258f21343cac87f0f291e9e3d381eaa58b010c1e852c382764b0692e83d0907f214c41f47e390fe1f8a95fc66707a2204443b52bd82164a4a7dac19f1e893eb67d68fb4a5771e3c43b52b980da17f41fc52b7846a1b7436b82de81d303a4073802e87a30ee41e852b58e9a169291dc48f24754ace5d7848517354aa63a685230af604c494e923525514ac6950863aa2cb459425c84d3099e3f5a8b2d165098e130c7ec51659fce136c8b252af8db6163c38644af878e12ba7d6d2af1f5a136c83c52af898e130c7d552ad87124aae2bd928ea55308441bf81790355459e2639166a54f136c2639168a54b1d14290857b253a084c42a81ab0f4720243d1528f843e4a3a951c6dd06e540ce13d83729f4b3e948178f9d098240ca950c62d0c56174294fc84d10fb21fc43e529d842615ec2d2529b85520a0a94ccfe122ea12ec8b652979ff645ec26291a2a52b1c743928708a5270ee4021813924ba0f42257c657095d2c065b48b1116020df4572508f8b3e1a441f685069f6b3ed484784c521013f567ea914b098a44da257c123095d4a465498a8106fa294a947c74d0b4a48a41da5281878a187c2e84b69a5022de41bf8b68a51b011c8fa5205809648121bac3a906e90f8e23283e2a51701441f15289823212c2943c59f0a694a1616f802f04f2062c1bb52838b3a167c25545fb8bf617dc39b42cb845a0b2a940c3830712308a93fc3c7023212ba824c6dd06e93e968248fa1097a3e92824c4d7098a41220eec75103b949f61e384aea4f717bc02e860924f301e47bec8650eeb211c3ba4f759eea11dc7be527781ae0a9a93ac22107321644938437787520dda939c3a90dba0dda938c18303b149be30f809d050d49b62eb8608a4d718cc31885d0879b0ee41e6526993e22c540538b7ca2bb49a48b8840b22b949a620b8401230d499e7c68f7b08ae3db2932c4170bae0f42931c7250e361b12930c45b08b245e292fc22b011209da408c84710211e3e423878ea4bb204c3c8c7fb0f213bee77d84d909823bfa77dcefb098e3c2a92dc5bf0b821ba292cc5210b49495e31283a701ae0a9292ac7410765494e3eb8788a4a348cc3a78736a49f0f0c2cf83f8a49b059c269813884eb022413a47d7910a1f5a925c5dd2301492609184b286430e9419052478ede2032913c3a1244d491601c83cea4870f0c03383f8a483024c223523f830a0604223523d8b3e476c017817f041148ee24c848513fd48e63fe87cd912e1f3291bc1f3040a040a91ac84b0f3722343cd52338db21b5c2e840d38c2e18d2067c0cf002a034a918c093089148be36d858f0e1d48b60bd854aa457024c2255229900a21464298850a44f087c1db5225808e47bc017522387521b940eec62b0e6d076e0ed81ed03b9488626d810b027509062ec8240a43f17cc03183eaa43b08fc90dc077110f1ec43b7c8870edd1b1e11387af04811b0e363871d0d8548663a88708a42f089c12052158db61c22909c0c9036606fc104521186ce08223b3c8110ece483e3db823ea41b1a540ae8334a4171ebc11f481f903e221440543e1805200541f052098bb6010c26d83d2a40f17342dc920588d60f8a901c4c7021a04ea900c69502ba14128ffc21303d616943d28897109147f609d91fb8f6a1e36434878ca3f3012c1ef51f78f2e214c44051f5812203228f9c3c50c3e027422451f181220aa414251ef822a044c10451e18fae221443847bb8c121c4e8f087ba87bb0f041ee47118e221c6c38947c180d600ba3b5c76b0f8147b63df881b908e206a8f5c885103d20561e083e28eb31d6440a51e9902a4786442885e90630f048f047c3910a1f0a410c81710411fb63b587ec8fcf1f9c1a247638ec620c28f3c5ef07d12186304875d8eba21823edc7630fb5205e3ae8816a3cb0f041f047bd8f7a221c3ec51e3910e1ef28f0c5e107c5209e3b38826a3bf22143dd51dd8be218223c2c86f0f09476e0ab815b005d47660ac8155005d475e36d81850ac107a60f481e70d9a0d7c37b91d58fde225c44443b587420ed28e9c0a701f9474629185210a1a2b2a8e7c1ef03ee07628e6cab10a3232fa8e5c1f103f2076211fc227047d0b6e11885c105b609728e4c7230e36060c1ba51c780ca01a410451bf809646fa8e2d1c3238a00cc01b8f12a38b470c744803d1ce5470e01a803b008239d28e0cf8908c646b28dfc46707c5) (ReplayFast.packedGroup 6 0x2d560a5814d16a94e3e933926123294e3629691cca717048408e8208a71315f42bf856b168147068e0916e992b14ac2918c94a70f14a42908a9aa70b15f42bf857716794e0e0c1839503a5284e248847d14254e061d4818304114dfe0c18376a6fb088406280e302054dee0c2843f0ac5286e666848714354ace2438c64988315e4291928e986b328c2418cd497ab094415b4bcf8ffe1f1c14b49c797aa271c9bc82212566123c2428cb10b22031493a8103057230d406a91cb179e09ac1bd8c650c4a4dec1524bd5938e4de41108baf19aa11f46628591018a49d415c8c4102062f5413580d523964c541bd8c7526f71f3496bc21f0ffa4b5a9bcd379144a121c66a537989321214509537786fa09ac9795375838247ba9b9c35f26d60ed29b8c21f26df09ac1be86d502fa4b5c9b6c35f26d71fc43ff47c58c4a0df413582970f8a1f243e68803054a078c97049c7857a271a98fd23905494c761cc931e93bb087c96b49c78ea20aec9b589ed1372271c10f8a1301be11f450485910c761c9c387837b07324b5c4ee931d0ff94dae243849105761d445cd8bcf18ca4dac61a86dd07321c3c2c88cb0a6d7035c10e875106fa09ac96b86238ffa1f3415286230c754da62c8863b0e4e4d9e1cd870ea6cb4d94509848313f54d9624b848719154d8e23e8491091627ca9b0c18320914d7e9a7818f26660dda9a3c1790daa15bc1af934703594d760a9868303d61f94190535b80b6093a9acc61d050d4d5e36586f6a6ab055419853518af208649a8535382ba141a9a8c52324ab169492a86f483d309ac0f4534f88824d360c68562a697062410453498f4606b29a3c7a10fed488602d85f124414d1602380c8a6871e0c409475f90461d7a9a0c609267f1d74406533d8a464ad299dd2550b494ce61c4932aa66f1e5440083b6a66b1d44998531b8426148c098931b25394cce14282810c3e4bd2998c70f265f1c9c31d532d826206a2995c3b5035a4ca63d08804a64f152c1e84149818248f20a3c149028e0b2c3edc7db0ec14c960bf8181005d4c8e0a58172a64306140ec531f830649ca98ec26b0f9a4c5298dd2c702e94c6638e87250e1d4c5e34687368ca3194439b53158c520a92989c60926231d743d8530f8dca0dda905c75724154c360bc837f03594bb61c692eca4b30e1c92c530b82f21b341af53098bc24792983c741260b0ed437b88750ffd4c0e135835e90b3216441e84f0a603012c1ee52ffa42e152e3dc881288631b54218854aa5fb476419b52fb8dce159297cc59b0ac54bde341815309e1496636685810e7e4962065c04701950b76370818705ba0de297ac18f0ac51e9e3cd87a68f471e8c44952f382fa1b541af52df8f9a1fbc96f82a4a5e30a0493780bf08e54bbe317863aa5db1d041da52eb830a158a974c1f902054a1643587cd0fde4a1415241e98d9a1bdc0f488890f9a0a92973c18f0dce158a972c13103554b8e10892e18e960ed296fc71706bd1e1e3c38804a5bb0ed496dc29925b31f2440152d78e9a0ed296ad23503594b4e0bd81aca5a305e40d652bf8126034294dc6db0ac54a663cb8804a50b079c1af527b8c520a9a93bc763101d49962d292598dee495643a884aa49b03140ea5245829a05ba910c7650f51484e0f5885aa3e3176c95f51e78e7e474e2c085a4a06708d4942489f8bb61b1a44ec0472425226e205927a913300dc90e4897a2ca4a6244ac035249922363a292589117083c8e94885875a40ca36cc03924c9077636c81dc90ff08c494d43e3878a0f8a43cc3a724ed21be1d0925490a70ee492242758c2a09d2423c3bb23cd090611382409057010c9104809846647c2163c22d058d08ee113823a876f0e841db42a5874e0a92139c22b04e509de115827687d70eec1f54323874a0c8a127c229049d0936114824c854f0e9c15342a1874e0a8221dc3bd08750c7e1d2831e863b0e9418e435b87460d6a151c3a7054508f6113823c859b08b416642c9845a0b221d9c3a107650ec61d083b0875f0e841d743cf87720f3a1e5c3b907950f4e1dc83d289430efc25043e787760f9a1f4c3bb07d1127e1df849e900f202440347d590121f523ccc8090f3107ae42981ea8f43214c3d047fb90a620aa3c3c8530f0d1e5e429879680231fec00847b98ff61ee23c1c7fb0f051dde3fd87768fbf1fec3ef4765908e1d923c0c8470f0120ce4238832811721bc045486d90de21b23e8c86f0fa11f2643787c8907321fc41c483d90fe20f243ac88d111520de44688368fe322343f847c7911a1f1a42bc89710ad1da644b87689087225c421483b912e20ea3f7c8970fdd1f8644b87e090d321a443a47f990d21fe23f4c8690fd1211643c8844904721e4411477f90f21dfa3d6c8850f591d5e4428756905b22144164719913e1c6242ec8990e31216e44e871890b3226c38c4857912a1c622d9c8590b651eb642b85b28f5721742d947a990b616ca0f5c7ad03d51e963d581ea8ef31ea40f547698f4a07aa045c779011500463b480108ecb1d9400847618ec200423afc75f00211d6e3ad80108eaf1d5c00852cf809e20521acc3a306b10d761d1835c86bf0e8c1af4439877a10e221ec3bd0879128e1df84a2a56b087c95a52a387524a8a902c3c124094a2e1e0928aa50308cc94050498752412293ac0c524e94a261e39288a59b)) (q (ReplayFast.packedGroup 6 0x38b668987b10eba1edc3ba8a030be20eb402d8037083a3942714c53f087936e63d787b70f621d643ba875d091310742444d1780ba5142501cd17140636e42338e291a5136e6a2c9453289a39a42ec8db92826356c716921d1a5150163db877528094876205805d01ee4872a2cd44d1b7250cca2c8d5b051a3722a2ccd171a52280c2338e28a8af01dc7be86069c5339a4a268db9282638b47148e3b0bde102c02e84770eb20fa2a2ac6a90c11345ea298e191b72513473485d91406113ca098d17079e204c3dc9453289a09047345453a89a00dc694545188ee0fa2a27c16902714f5639a872327a951366dc825f1b49512e2f786069043208421d448980ba17bc24454498c9649f2a23c33d134d511690b854b8a960f3aa21c1cb01a151065f1834118a150fe2e38288a87b04341d483ab27e60b7c3268e4aa87700e41e8924700ed280e6dc825f140550e601c8813101a1ddc3ae8079068249b2a1bc34106862d2aa1ace6f09aa397aa19c3a907560eb4a07c283281e0a0272cc7752849280e5018e59286350c42ec85d71b2150c670b85df1b41396672c8db8a85f105c9364dbf9b7e0a2c701542d87520eaca15c11705bd47de8fb816ea85321a433354278a9a12aa95ec4db257950860229421242d509602e8078a84701040b293bea8431ec43ae93d6a83f4c9c90b541d80ba059403c4d1787fe105c68b4e599cb239a29c6c0810165396669494131cb238b2988c813239b1ee41204e599b4a17bc205805d006e09043d787b70f621d643ba875d0913211c03b84890c0d394603b860701da18dc15f4e29806e1ebc1204e258c3e02741444d49907e216a501cdb928260eac1d68a030b6a174c2db85b90bca178412e801d003e34a473783a907560b7c6a48dda9a9b35342504d499c5a39a4320822d07520eb41448e251a923722712c7af1b4a366e01b82409a9317bc1dd87ad0c2a112471d4d19a622181a683ca05271a2aaa501ca031b72352469394131a2e0ea41d583ad251620546808013002a00c4025825d048233ec2df87af08920a248f58d191a0e11dc0418d3b8c2a10ea69acab1197f366c5fe4cb3a4fa005c40a4a0589ca145c8e64a039b720eac1d68a03102a004c00a825d0b7e1122501cdb92826280c2728d490e560ea40fd83ab075a4a2c40a8013002a005c018804f0096097491b85bf0b820a2416f927d1a6a159469d8cbf1c4a03dc500849d1409280e6598d491b72504c100872b075207ec1d58731075a4a2c40a83db0026005400b8031009e012c12e92370b7e1704224828905be34d450185090a6212c42b18263061a0c1c383867a9b370cf41a08c5a997f03dc23b89fe940703dc5014cb39b72504c6598e511c52102c2f7805d07d620743dc928b102a366c0188240996735243988db9282608042838aab02ce05ac72c8cb30a4e0d3465f4e598e461cc43628d6d197e4b2c72c4d499a9236e2a0dc10b1ba24aec44a4dd18baa3742989c5d926260902a0cc5dd242d287e50f8519131d505e443823e9c43205c3ad497f92fe0cfc4c04dd18c824ffa6e0c167154536562ee8e6c9a9b20cc3db4d49a8260ea41d583ad251620540098015002e00c4027804b04ba16fc2e0828908920b7c69a84551a7735d47108dc11a3236546e883bb04560a34040805d021650549e24d359ab234c46a48d3d1a9a33ec69a8d3b077608b4085805d01120904a0ac7650f6d504e1d583ad282317f4036825c9cb35044a098e590d463942a09c6a90d4a39b2a08cdf11bf21a846ff53df808205949ef540f8b7e007412e540d808a177c97f83d2a8171bac2cd540982d601e2a03c083016f1edc3c080b6a4571534915540581ee01daa01c1d107525006383839ca7ff1a842698666a7df064c9f753fd85ce099a9fdc5e124094fe61c38b5ca7ef1ed44348664976b2ed41a08a58a7eb192c33d53f387520eac9f8c1230cae0b7a9f7c6eb07394fb60258814a7d70d0454a53e984764f9e3d980b297d731d41a08bea8fab1f5438c53e587520eb49f14b5996f20cf45ac47b38efe1eca9f1c09105014f860d0813aa7bf04e48fd8240a7bb102c2f7805d07d54f6e020813927b347ec90b53d787fe17bc93653d58c764f4e1d682bea7a313cc93f53cf8c8a044425053cd8e461cc435f53cb8c82199a9d7c51d275d4f261d186cd10ad27e63f087fc93e727e424c848513e527e64fc84871911195625485088ca3195432853c78d9a1bda9e2c04104754f0e04b808d08e14f06062822103b14efe03c93bd910e485a41dc05b007201e492383cc8f8308249c587c08f2719fc0a6821902de1e4c41d93bb89e20f9421353b9831e1b9c2b052558e7e49529dbc0e101c600ba3c3c787076d4ed60bc86cd06b94ece3498338a6170e3c135930aa76316040d653af829a19fc27753ad85824eae32d830ea753121452453a7a71600ba9d2d1d9005e0b4419a5225812208cc91253a382ce3f2261acc35092a121464553a1892a120c599539f890a2c7296ad2d50b494d1e1099346a73b0d040a5868106454e6e9cd91250d4a46f29cdc6a10d52449a9c3d387158a147c55153999596326a9cbc52b0a5228ea9cac1a3034a3c82570cae1175a15bc5734ae18ada16045704acb8a562b2a9c9c15d0a114e462b68a3c99374e4464d852d15394e4628b851915452b2e29485151595) (q (ReplayFast.packedGroup 6 0x15bc672548d8b3a522e04e861f089952262329480a90f03dc4ce54858e0e165aa41c01d019152062ce8447088a00542db8814a8ff11f42428aaea8fb2a9c2478ab8946b167451a547b8b3e16741f983f50b7e00742264249808a0922a3cc3050e1151de23183d2a5774aec33454758e1e0bdc3845473866a0cdc169947184b2174251bca370ade16045674a35958215bc51a531581be4c52a37c59f156e1214564531f81be18a498f546d8efe1dc2a0bd41700f951ae2948e539ca610746905469896e519c6a944b3823212caa33c59f0b3a5152a32c6bf250d518e3259282a8c3074c2ca5455823212b2a01c6990a69500634c9286a7ff20343ae88130eee202c3ac8488a7df1cfc37c53d9967a4e862b68b36a73f1b9c0c78376a60b1d043659304a53f15e432e888d253e1aaa9c9c39720914e469d0939f162d28de9c88a36a6571d4c36252e9a67e181a949c4130bae5152907d38b24f947f60f692e8943f14b450f48338baa4ffa09cc78f106604e428e84a0a39b018c1264e298106116c7144e7f851a3ae2321c6430c8a0d726dfc2911b7d39be3c0920e9cbf1d4c35e8e518e5a18ea723c4a100120faa6e3c49b0ace371a6efc6db0ab9371e2ae853f08b632d26e2c5d9047d36fe0cf91fd047d36262968aa89b0b187c2254d7f869a14ea6bcc593030a166a6bac5930b3635a60c285649acf14ec34485329abf17c402d824c9a9b18fc0888d4d1b3535068e688349a7b17bc205805d07d134c68228d178bde102c68b4cfb8be24d6a60ec5ef081618225f4d1e30eb52f163c88138977b1c9438e879d8cf21c2a3b4c69527251d9e21683f2886700f401b8e7e873f478c3d842c78bbe011490b408b9c32022c6d282e3140601142ef82c71a7a34c4085839f086635021cfc39f09b61d9a1cfc39f0ecf0bdc6af439f85c634f408585df008a19041cf92168a5f4bb43b487fc88670c5490b87af23be1f5c16585ad049e016c67d42c787520b1c2978d6909ae136c6ea84331bbd14be163852f0ece1e7426b8d828f3b0b1c29787671b06397426d94031cd91d9e50185f1177a1e746bf81d10ece35b45e282f71b112f162ef80450772280c11486410986485c6bc87af0f5a183c30a922b1ae91d9e50185f10bbe011418a92170f5e477c3eb824f00120b2c32087668f3b13543ce8d88977b135c26d876703a2398c3cec2f728991d9e1d4839d1cde1c1c72f458784224caa297d3e50752359c26b84db1b8a3734219c1d128010b1e2ef8045058e36fc9f28dc6873f0ea43db87b50f1e21a409d93ef0cd10b1e1638355873e3762163c5df008a36fc163843306f639b42ef80451406485c320810b0f5e1edc3da87d70f1e204443482cb059a20ac09c83d107a619a4333831506320d54106852f0b0e1cec0d686ad10fa1e72219cd83073f177c72842c79b0a376c2ef8045242e042c3db878f05ee04e46fd81651a510b1618a8dfa84e74f6409d419b8222066a125c5df008a08fa124c76707a5066e32284a28117381c6ad8da505c6022c70c419582ce01e2045c307061e376c32d808b1b0a01142ef92170f6a1fe43d787d70f86280c08584c509ae06541458351058e497c16685af0c7a09cc13b829d010e09241a6819b0cf509262db8e5f1c7648ac723419b86761bac1c8813103364a4a0cad3e51b91022e2ef804528c2518c90b810b0772280c114839f07560eb43d787b70f1e204409d813907a20f4c0cd819503462ef41bf8be9178a0c5c162824b04921eb43ab843301b2022c3d24bbd940608a41d4839f07560eb45ee8bbd183a0c5c124875701b20d3461e852f0e8e47faa31c10b0676177c0228a0307520eac1458351047e2f7460e87b706321e3c408813b02720f441a6819b187a14bc9f9546187524f946b3828b06a22d92441c807110548ae234922aa87b0b343ef87aaa7e71d1c3558883100e0eda949ca0307520e7c18b81eb100a29dc5408e4b8e8e0eda5b5c38d16d502162a6844680bf08a4042805f002138760238e178232050a701c5b70b8e19ea6f2c3030e1d364629f84a28ed71dac4094d458b5a0b2a5b4c05b28750b8e6a28da505e20bbc70e8d4527e62da46c88d891c9639b4a1e84c505c637fc6968d13881e05949494b6985de38749f983a90e461cc432d8d131b0a391c02184db021a18fc1328dfb05d2381c35f8b691cd135be3518b0096d31a8c5b48667257604ea689c65b07521c8c39882ef05d20b8c6b78e031bca385c35f8d130d4605949484e1d9c3a17542ed8e169c3b35146c885d71cda175c1788da09b2336441788e1c9a8b08dca188d44a8bf005c01280cca8bb0074066545b87a249de93b84a0a87b0414a1e5459802e0094068545386820d0c5f4543580b61044a1d407580b6059403a4d459a8a39a2a16c33f0686295a716c05b00f135462618dec9a8b4fcc6a280451c5a0bcca1681170c7a0b9412087b70f6a20444348d51008e103c1e88143039a50d26a8cd511abe3504261921d8d46199a716cd45046e4fcc7168d79243a130c6c482e7289b280ca09c24704cd487602283b919fa4c4436c4e51808a36fe12087b7102236fa716cd45008a09043db88111c5a136c6df4e2d808a280c12093f31c5a392c1738ded1a3a016c20b94229c5b1edc40884c51b7f103c1e84d459a8a38b4120823d008235bc9f282eb1b7d) (ReplayFast.packedGroup 6 0x10d66c58d811ae213542ea803f28ee202c8f5845b010602840fa81fd03aa142c03084770871018624e84d50baa00fca3b880f10d2202c3ac83bd19e2167c2ce853f0a8635ec1e392491ad608b432093cb0d361a7c3d68611086a216c41f849f09d613bc1ff806107d1127e2cf856f165d12762cf85f10bde359495c8d7288df362c6c08d7109aa39ac390872f0b3a35f435e86a10333066467141519b1639ac390872f02a235f435e86a10996066e33581998ade2cea0a8c1991af614fc050820703ea16740cd8cff020610740a8419b8142081c0fa859d084235cc67f8103292106661e08083077a167c2ce92491ad64a0c256822d0b82041400f924f19fe35cc019847700ba043e3ad88171a79003e6e380a1040e07d42ce8e61001e519c71e810f033211e421081030336389c68f847701ee282c2b48a0e8337371c730800f1c7a043c0cc8479033612fc23744798b3e14ca237c0a1040e07d42108e31020634bc0cec47701ee12720cdce611c7a14fc05094a48333519c390872f0d7a16842ce8e5b1c8612fca51410f9cc2371c71e94672802043a0a8c0f713ed043e2cf859d021e396c72684b52955043e0508e6b0d42390c25f94a681df03bc35186a11be503be72d86a91c01036e23b8cc8801f39846e38e6b0966519c00783b90bae00fc23180db01de38d472084bd0c7e0f4c405810f0f5a089c1168d9705de374a087c59f0be217bc6d892b91c4503be231803f1cd6175c1dc94670b3e020c0cc8cf71c9a043c26a84170db203bc4058813101a1d648ef91eb0eee1e0c3ae843d087603d42a181511c4e4ae46d985f100b633ec126883b0c12181c340862502961a7c2a241518bde017423c81508333118c01f84bd1c52207c1e9410fa8ce347a06dce611b8e12cc0078e6b28ce16ac06d8e351c9a020c30886131a3e519c07b810e82a30fac30480790d361a7c6a493ae821f118c26a80ef007e175c1e988130f0603d420b880d0eba33dc0588199285e50ec34d869f00b2484a077c4170bae015c07740db8b5e16ac7308dc70966003c231803f1cd6175c050859f097a0f4c405882d02a233d47208d1b082e036c0cd849f09460034004810f09d215046d892b908dd03be077943a81eb118c01f819d01ea02c2237c0a1040e07d407b846f0206109c4f84541882e202c8ef8463007e33ec12687612872037c9ae44e98b3a1d8a06dc41719ea118c01f85d7097a0f4c406875d1016477c3ac85ab0b3e1b442a080db1a7a388c95c8db100b633ec126883b0c1250ec30386810c4a052c34f80ef01ea484a06dc41719ea189c2a086d108c600fc2eb84bd07a6203c43488130f06202c41687590b5e15b4331869b0d3e216c3fd80db08f6168c274879281b7036c37645a38b4607aa38cc7990e311e4e2d785ab1c8d1bb6231803f0ade1bb23b1c46f19591bb624380b082a339846e384b3001e118c01f8e6b0bae12f41e9880b105a52740a88de105de36ac40987b9007e09020a8c5af1b8e3984259800f097a118c01f8e6b0bae0f4c405882d0a7e127c40788690142199c35186990a16167c29c846f0b3a1e4c556400fa8ce142c735859f1c22387c70985d50c7e12fc37686990d46379c29c8859001e054417c8d92801f14fc1de8e29104a209c3b187a9001e128a42cc59f0be217bc6d792b91c1d05466798e6b0d361a7c01e84bf0c7e3504308861310b620fc29f849f094605449dd4761833a03d4377d46d01611bb670f94671c2612fc31f8e6b0baa33cc285876110e2364c11386ed0b56199c43088728ddb12fc29f863f0baa0ef47148825104e21a43b187a90cc6127c25185eb0bda17bc37686ef02a22162438c5d510e20bbc6e74871897e18fca4e882d10e2199a3b0ce1f28ce384c25f853f1cd61c8439783fb0cd61afc3b08e0f081634523b0d4671c26020c2cf92b907ea36bc02a82291a2a00cc3b082e51b9d1d861de949d02221d82259ce611b8e39ac390872f0d7a12cc7088e1f1c2a1a84265866b0a7e519c709466b8b3a338a2a2c5450a86484a259c72f1b8e1c8435e8e611cd6175c01f94a928ee202c3ac84b30cd61a846da8d2100b651ac07b943a9b6b39ac6da8e371a2e34826dac59f1b6a4ae471544b39cd6396c209803f0bae52a4a3b8e4110261ddc39787210d7a19aca5684b30b8252bc29694251a5d52be2cf87671c6152b672d859f0b3a3934a55c53f0a2e336aa54c4d50992396a335c66b1c82396c26494670b3a3934a51c53f19c512ce2cf859d096519ae01f85d70b3a1354a3b880f10d2338c2b6866a9baf0bbc6eb4dc7a94652a47308e3d28c61ca4a558e1b1c9212f46e354ab814211baa54d2cb014211caa53c53f294b081c0fa859d1992121c0818a16a947518c050820703ea07f42ce8d811aee07546bd853f294633fc08180f7133d528e6bb8d8128c635ec05087290af611cc6e354a18bb2527e01e823ea93b14fc0cd549b86a2497aa4cc59f090a3262a36d46d00ed525627384772929525e296859f0a32337aa30d3fb03ea07f42ce92cb28c152562cf8523198d152e2a5823ea577018c2f983e8a40718fc95d92028ec31d8c3b04a0d8b3e16742569283003e1704927449d8b3e1674506849d141d5196390872f06765192a49c7290e42167423585930b2a0744385549181ee11dc5074bc5978a204aa47c59d167a)))) (q (q (ReplayFast.packedGroup 6 0x1274695805d0816178467194630b3a003c4138da71aba00dc902814f1cc238f42d884771a7a334440e84990eee01da675c037242d338e12f8dba99a7003c6ae47ad8b7e0a0a31ec63d093a175c2cf87ad1b4d18f624e83ff00c2010c2eb810f07a220343ae85450c7928666658487143118f6a008608886f0684a43412ba7f6524a087c43728c604ac2ec849d0b3e043c26884c50f5a390a087c43728c604ac02085d9021e127470984bb1c2a485ca0087b10eba17642a284030c1110de0958041021e12742a2859f0b3a334c70f84c71c2612b49418105004a18f42e3844d1c2210dc68a4cd38256176424e859f09b6134472d87ada806508221bc5d9044e0eec02e92170f5e1d643ab87ad086e34f2095c10f0256334c6c984db1b55334e6698ce309b609846de4ce384c236ba669ccd31c3e134c3cc8e1499a7136c26887991cb504ae669810f093a518c7098d991b66175c02184d11c8609846f7812b1a3d334e087849d098a12ec70a83e50b3e109c299412ba50e059434c889a821f043c2dc92830bc239242638e70821f049c24e810f19a64814a4491c51a56369c02e840b0776176409593bd284904ae2ec82270a8a059c09592170f5e1ec43ab875d0c121a649438e3701063552669cce319a63982671c59f0b3a518c2569283004a171c2268ceb09b236ac6978ce31c8133ae6cf8d251c72338e23b8d9b1a7a22de40d87b6833b13342608e42821f12740ce810e8f2700d4a0e410f8f2639c426384d3021e36dc72782610f31043e02891e5093a0f94902948908561e64130820703ea040c6828d391b6200d4041849d01ee01741dd859f0b3a39242568477020a22dc08747938e42167c39784d9099a36f472d82610f25067610381f528c6338c73093fb291235746958e491c7a040c0ce4ce3a8c6334e2608e48995b17940288626893b167c24e4c85884211e260ac5d927be0024a114acf9a32485a556c1cb268929f6020921690e3043425d944e90c3131c333485b869214d242cc1a30de2480a41fc76f0f15209e39987210c7520960e68594903f0114209941e902f2b1c525838514f91e66390859f0e5e1e4e35f85348f07167c6f492b91b591d9e8ef876c8ec70114a0f476180b61824389824c8e33024414246ed85e6361a368c6b9250d1a7e3bb881c8d3733242bc8cd28cd700dc02d93be8797012c8f2414f8b3a119c92040619b0e01360a7804d039a16742ca8e6b029e0134030826528ce1c84397844f08d619ac20783050d7e1a6c6fe8e491ce21a8c261843507951a6e735859f0bd217bc94387671c5d19ae2358e1a80c3175c2ea8e1b1ce211ac03046638e661c842cf8c850c765262308c40707fe3852026c00f1a66099473582030e421cbc6a1825f066e34e418286bf1ac218443518d4b060a3584a338d53009a198c606831505de34fa331c4c30972351c6aa85e50c4f10848f246119a8639aca338d530e421cbc35f8d610d46189c27386108c4f519c6a9859f19be12e4308d2871aa9053e39487211b0e51e46c3814f060a39c473086f105fe38220a7cd871cd61c84397830504ca1afc0a78e651bee1a8c12f8df704061cbc19b8db7182a0c546eb414f8e421cbc18282650d7e39ac30894671bfa189c0a7856919d5189e7358e710d4612fc675461184ca0c142ce8ced18e6519c0a786111c0212fc67246118b3a0d0c56745b19c7a14fc72445af857247d22d1c1110c8a50f22a1c025002a050a2a0c487173910d699f926c801f150c7358d871b4e003c2ea85ae801f39ac0078d870a86369ca338e49291a372c2a085450b3a10d4222860f2902386c01f85a31016117c1e745a3877e08ac3d6864505de377221ac435089e39ac0078d870a86369c2a08611079e386c2d7854108ca16c443188691cc2519c724863f097e0be42d186668c23361c6d38541101a1d742d8c5450c1209946fe86a30b5f0c1473845a38d4637f22a1c00f0a8639aa2a2c59f0be217bc24e45438a825234259803d1a56127ca028dc48a830feca3d84031c5d13ae02d889889d30afc13182b689670a346e5443988ee4aea007cd87001e10e2251c41710a511be18282ff0e1510e671e8083077a519c7248e6b08720be41728da71bba089c01e94a102221ebc2378756893f167c02e805b093b38bc95c8dba88df098c695805b1b7510e6a338e491cd6167c6fe8439060a0bcc6d38ddd044e00f4a5081110c8a1ebc3ab87d705960c546dd92b91c5e017469544399bfa39ac390872f1ce21afc3518e7128ce39249438e5709722e92007c00f1b0e519c73587290e4207f43978e49087238241488da7060a09947388dfd0d7e1a8c1778375250e4a4472b84b9292d10e6a338e491cd610d405087330e4216741bd81cf08de39c431f85970dd618ec21c8da70baa0bd46fe82410d464fda237c1cf0b3a521222dc417287110e673582070e4207d4397830504ca1afc17f81031c1a378c3519378886b00cc69541518be2181a0a7ce4d0d4637ba07ac21f0e9a0edc91492b480c31674a3087070b25003e0508e6b0b3e07d40fe8dc7001e36046bb8cf103aa362c1de808308b617540a88d71007e1354a3b880b102620348ef91eb0eee1e0c3ae846f0a161274030843d0b62184430984351ae64ae46b28cff00b6105c07a875724da01e4127814f0d361a8c34f871902dd) (ReplayFast.packedGroup 6 0x52c190547b80ee1d6e3b7875aa8f30b0419052d184260e0c9684cd58ac615740c4927c998b335423e8cc4a8ef19fc278537b87064deaa37d2b9084d51b62f79312a8d3146466e5461808a0f4aa2dc05d1c6e512aa27d1ef02bd50e638c90c4a85f14ac2968c50a8431a041a086aca83f148c2968ba4a82f00dca0b541d823e0822a02c18f030e12c2a01c4b10a094fde01b8d970816017490d53df8eea01da1cfc39f242d4f5e0ae8336a77f104478653bd806e00f4742454b808a152a8e6c5f323994eee9c584b0a76b00f4737938ca76300f47378002a70f05ec9a493568f3b454476e81671fa507861b0830c835f06bc0ef81b082eb1c9c38f879c82e305d40f08170a6f705e4952535f83ca06aa9aec7e3064122560858894a6a7136c1244c81952e31141a18c80a6a30d841ce534b989e2fcc19e8aa0a67b0e540685339a0ae3aa420b9034a61b4494767841721f54bb623583dc9ce3023c73852e983a211b2250c64109414a7e2c58708a527483c948cad10a46339a945cc5908fa318a941ca930a4631b293bc18f06f1493e822903508ae4152923d24700f936de6db825ca493016c70852298be2357c389c7130c0d39263a382171c912846508847d140d48762438c62a41f14b42908ac2a40714ac2968ca2992b32549c351d78eda01da8afcfdd15563ffa8aec4b10a113b8600994829ce306e40644e658f7e206c90f4e4f811e06e40684e4d97120d0c5b64e49a73a27e41d94a3f867e28fa723c71f0e5a19dc35f4e45806a3a8a720c367050d38e60e880ce9b1b4ad49148d8c9c6f3df403b4e318d4646d2717c025019138a6128833681731ae429d40b58d021ab2001c0b9000602d2711c2e503a5384601c8e109c3f121c5cc4e1180ee383e92388529c1b060c1ba4e0988d248c2700c35121bd37de40884a29bd70ad431a4de3812203326f0c38116dd375e01c84171ba7016c6af8dcf8ece01da6e5c22103a5371e320810b059936fe97483ce9b7b1dac6af4dbb8216043a6dbc01d0509168e04c8284877f0efc2d14d138bae344a6dad463241d35ae3468d6a9b67175490e48598982216240fc5d7103d36c601e8dbe9a971cec6a546f98e7a1be26d7c213276136b639f93509b571b9c9af48d38426234a124c5df0491108e2b784228c2313043084d9f8be24a4a64ac52d192910c60be84309b03177c6c04d0b82b2342a6ccc38925c5365e01b8dc48867011421946558d1a19521c3c3872769364e2c6937a9b23084497648858dca221236cc3b90db109d611582749b1b1d341d8404d824e01326c5c59d23ad360602283ce9aef060c1bc44a38bae128a6b9c04b08ce4afa6b8c54d089535ae2e785cd23b600bc1f785069acb15a499e4d578d2a4d4a6a5c521253d0c86340832093ef352c4fb8487190d27ce69b89f29a9f06142b04d4b892e120c5074d498e5a1c9c32c92a09a7f1b7c69f43f580d60fd26a3d15d1dde0ff47724d4183ee07bc0ea4d3f830a12942c685609a73185c2264d37892e12542418a109a6716342584d2f8bea0fda692c0670411346e2458497090627fa685c257066d34166828c970a462a92682c51f0a562b1a23dc0df0c5211ea681c22101c60822555c4d509b63fda502caab1a0628142018ee89a07340c555c4111555340e5028ee099ff042c1394aab883a10148af4a05881e0ff477848d5842e05ba469c56f0b49211646988d50ba120be34c8a050a5a2aaa2c4c53f293a1624422882e99ef148c2bd8ff099eb2c3c2428b0899e7187c04e85910b1e112a678c2130e9a4ce2671c64d0cf52cfe04d855508952cbe0488286904f1c7c39387088ddb1d3c35e463d8b3a4d2a273cb2f090a2cfa211c17b0845127610981aa8847084c0d6440784224c320a7c5e52515043e32082ca81b7036c72b94631c92168424e814f0846139c0878127001e355c41394891a9e5254a37410f893a036c20384e707ca167c6c3810f0856323a0a7c42328c618f424e93fb029d198e2f093ec829f053c73085b11c92167c2ce84e7096a336a31ec0db1cad18460868d908847036c72b86ed0c7a361ca338061001e108c2eb80db093a18443318d3f1aa634dca3486450222139c022945a8cc71bb431e8d8728ce036c24e842307ca10a40308cf3093a18441dd86631b1a366467884e70c8a044425b92768cc7361c2eb804519c6202c409880d105a1ddc3ae93d70cc6509468f8d0b09ce4f3a331c5110cc5338e2ce83cf07a2113c4128ce299e7175c24e8611077614b49eb8865102233c4022852307a133c66818d99096e1b62671c4b709923912376c63d0dd920762b78a168c7b108c08780db093a18442eb804307a220343ae88130eee202c1f2859f085218f440e8519191d20763ac80430bae036c24e84891a4118f606d849d07ca10a408786111535108e21194631c25108e31e849d01b63854273810f0c22167c647849d07ca108a31ec0db1c2a12740308d871b26519c70984e70bb2385424e861107ca167c68a8429006e323c29185211135036e31e80db1c3509ce0208272886f072c94640db903a34ac2f08ce328c6043c093849d081636ec10381f503fa036c0818cf108ee33cca4481d51aba10dc7304cf39b2e30541318dea99e3102c2a28d3d14161d6407b849910be34dc2ec860681b71674902814f1cc238f42d880da903b)) (q (ReplayFast.packedGroup 6 0x104485a55afab5e12542428c46ab5f313c2418c62ab5b0e5c16b935cab53148454552d198b22ddc58795a925a23082ab6d5a5092a55b2ad3c0c5285f16448fe93c099ef04c467b4a93ab4e50bc54955a78a5a569aad5ca91091e2a1aad4cc590afe2c3aad3ca91092a2a12ad2cc590916313aad1cb87163a4ab4649486d90da18e2ad0c1671f81567e33a86be99bf337c28c8ac4ab3b17c4989559b8cea1b02accc38906fe2d9a576c747076e2004402887d10a21aac95a868115d9565eac1842695df14b4290951e95db2bb4469929d18112bb6576856915dd5656145854aa99302f406191d8a8e70d1ca759472a8e30d1ca75815d27ae5324a3853b5851a4ed2ac9cc87090a32729aed2a326ba4122740cf87083a3a02ac8c1ef2b1f07fc081558d868e54725a1d54f16860cecac6951d16022772ac6c40713ba0e245ac8a5296870ebc1db874b1685562e19a81ef02052ba658d8af915d24ddc56c558987120dfc520481f899e207aac3c52d145d2d0e5a18389175d44aeac3845d08a644aaac3d14308a244c261ec3c307821092579c727030e55ac1bc440795e60cf451d41b1880e06c45408131187956162ba935697c32a0419e8be0aabf557c66255778a1655daac1c5f50c694e3e30b85d0a4cf1974290857924a94986933938f24c2118c8b14acb9596351aac0c487188d55fe031824ea5cb161497251d38e7614b48e9557da11e1742abdc671061d55e63c88866aaef53149cc5575828a0c8a60fc6cb183d55ce0a18306aa37071411149f1824612c24ead3631a3627c24e5c2cf2a360dd24bfc9d512fe0d0c1a089ca93ab27b44c7833d13a955c62418a14945728b419f8a2aaadf29dc19f8a64aa0b1254a824e238306388c1ba556d891e3112ab5c7350e66046ca0e55698a76446aab3c5c50b9618d2ab2c74707650c760a5831caac713cc21355618bea0fe2aafc48f090a32c2aaec0e300dd556e2f99186aab329c419f8a9097d730445f55557806e486c11d555580ba016c8415553aaa610742018eeeaaa73c0c2029186aaa3313c65183431541553e10f8213043228b220acd0b2749104e20a8413083e3b4220ad133082a3b6a897d14f225e105c76b554d8c320a22aa5c57f18f955262b7857b1921551e6ab9398aa8b086454855438bea0fcaa9bc5b52a6d5506010801d0026095c8ec806eaa7f04c4635553d80da34baa62d437298954ee2eb8e10a5174a2ca9cc485091e3152a9bc5b70c6930fe0bd8179187d069e99481a6a74f1cd4399872d00de14241e393a6a9e3170ca7855298e6a1c9c399871f2a5154d630b8448aa67023c0468208aa63012c06452118e6a1ccca868b85242154be009801501d554b630c8284aa57026410455298bf60972a93c4c50db1549638483010e1d548e1748378aa4306cc068551f8a2e2afaa8ec2cf2726546e0fb8334aa33004c00e80d0aa2f011c0688025028554560a181190ac9541e1a09506aa271a8c8d7550b8a4e1d1c1a1950aa9cf04c42c2873f0a46539a3f2c7270e5a12943f255098e8e0d0ca8455118686149ca7b550f803a0fdaa51c14506714b4696885a49b5f1604a518daeaa1b1864141550b871204c42c1935eaa130e24098857326bd541e39d820d0a4e04c432e94f4a9df53bc1665505890a2a62a3cc14b28f1540e02491f4aa031c9c38f870aa54b0e5416b8e0c8fcb0b5c32c47e18ce219623cbc13125490c8619087e50fc221443cb887b111a05bc26c86aaa9ff148c28f8a44a9fb125ca5e54fb80420fda441c4a50cb121be108838d10de220ca6e54f98b82171c31a535f841a4d7c1d954f78262085c1c6858510de4d7e40088050f2a1e849af54f582961a048fb54f384d20de22d1c3730b460dd2a66d49515bd4d760c582848ef34d743bc47a38b0a1e8aa0fd4cd283e294aa78c5c90c6953be03b87750fb953b60c18395059e0dd2a75c231046a0ccaa74c6190e31539e10685a5109a212c3ca879b26bf4d7c0b754e58e6a1ccc0db8141276e0822a71c0372436365aa70c2d706e9537e571838d1761537639d865d0d552d6e19e8b5aa9b71cd439991ef028553660c7839ca9ab0d1c12894d4a9af011c0a154d585a60ccaa69c71f0e5a0d3433786be8a071414281815b07ed53465b6833d169950de1e383c30a052d66a1b8b58a99f08d41e386570ba15336290941f1495231646188c50ba12436485890d0ba1532e0dd80d0a9930b4c19a40b5867e02d2964c523043204c4964929ca98f1b540be8548a98b476c28354c38cba1bd2a60c0eb041152fe2c58562a97b26c424189aca923141ca488502970b0254142443196fa2d7c5bf843117094b4642580ad0f364b423d1c6f50f4606aaa5dd4bb08fa122c54c54bb952e120c553435b8d9a0d6aa5cd4b90916120c5c654b996fe11f45be4dad8432352c32e87151b5952de09881ae9c8f0d3472354b5868e52a2a59c1850b1a158aa58c58f25d5270623e89c0a3ef47dc35554af86c20a0a5e5c48709222f2aa56c0a915b152ae012801f01d552a6167920ca677057419c44ef841a1cec2c0852d26764fba0a9c15309dd529e24c84851361528e91a85a49677148c59d549d80ba4f74a4cc69f00ed525e39f85790b4930461a1833d182113c634184f0a92b16041c68d8ca9270d1c188549182ae12c2a44c2cf2725521e0fb8338a907) (q (ReplayFast.packedGroup 6 0xefe7fe8f0d232e463486290df20ae449402083bd01121e4c115835182161d6a005c7350e6614d4ab391db041205dca6d84e50a760fec285844f0e5a17d41f7842109e6560c069802f0c1e11b40828af32ad618f42b3800b06f61c1c9478351082a54a430183bf1dd646047ef90d720fe43ec0b283150d4629ca1dfc4a11e22400489383bf235112862508ec31dfa3a6476786410986010c35191f08943175c2518e111016016c41690651f5a128484646039ffa3c348de9125254e0594545435184c609941a886031e2246042eb86008c0717543018eeb206a3f7c86b916b098e3532301c6011d5201149888d808c0300e42518e111026016c3dc824120150d467fe8f0d237a45f482b909709b6177c5b4400baace1c9c38f872d0e16196c005841506a23b7487791591fa644d48a483bf898a344a1a8d54f16020d4451587430b4a212c3cd848518be2a249968b0886a3553c5768a3f0712101a005c7270e3e1c2c32d833b068e098c132800b04933b748ac902d226a00e498884a28017553c5808aed145609243018601001642dc86b916b04560d42005c00b1d52565475c400b9c22002c02d906120ca42341a8c351077d09267fe90c5234a45f482b84c5051609228e5c6790bcd2aa65548b0516da0e0c60b512f8e4e1c7ca924cb396b2290a5f3c7270e3e51d20d8d5b503612be62b78cb495532aa41c4837f16bd2aa656c837d15f128c60bc8586886308bc121802e83630af415c94f1057a0ae40d881f903e207fc07f956708620e6c8e581d3027e5392218c2bd08624a2a515cc752a7e4dea218c1b105720af4a9b81f901c2038c07f8a2b0e4e53e4a9a8be7086228c42ca95610aca32cc2124a31836207e40ff80e101fe1c9c15c952d14760af4ab3872d17ce141421885670b2a483c25393b7048628c4ae795cb1552507c38395d2946328c489744318e4e1c7c218870ea41f06c40fc80e10e4e0ae4a968a3b091e0af457f92932b9543c6247847d16652f9e15e95a508630dec2184a5386822f9a51fcb59147e294a549cf5d08aa443251dc39706ed28ae15c82bd2a6e54d46978a2b152652e4517c53b2aa528ae393872d0a7632541ed8d47145e159c2b192612a922c52417c40f080643c23cbc34129e9101e515840683630af40d8837b073610c41cd839706f61e5a218c431105e28ec2428b230af632a251dccb70af62ca2417c57f0aee123c59c44318e5a572440288512a9e10c49474797968628ecad5882f091e315c5838c1902f21e5a554c71f0e4e1c242b382bd0e5a553cae4880510a2572c218c4312522123cad14431a41e2234296848f155106c621887270e3e1c2c38781b104424a0c0815539a6ee09ac968c7f50fa24c52941c221057a0ae439a873327f6030405d81bb0412559c8ed8535084a01acab041b1857a06c49454b43a50614b4ad44a3baa7231d2417d5450e8a4b420d8c2b9057a1c9c38f870b0e1e1654ac485670e5a553c4178b4316025744402941f14761e840d880ad2b4732e42918ab0905f5694ae682b90e4e1c7c385870f0b2a562421895a3057a483ca0f82b92a1a1cb4ac891fd2ace123c417908f0a0a141c06984a707de027c01782431462573cae9cf6721660a348164a31964a148c51855cf86fe0e245b055a3857a0ae438f87270e1e159c38585952b12568aad2c2b9057a1c9c38f870b0a161c3c2ca95890ace568ead195cf2b495626396939f2b1a063c9c9952d05ce0bc400e9588ab9b1c9c38f870b0e1e16542b38431057a0ae4a7493fb273e573421655d196024a3aae6c50b2b465734ae7d28f06fe0e242478b60ab9b142cad2c48f225f2bec8978adaab472bfc947559987063062ac4d52904cd54f639a873329774e2c2564affab322b8c1be8afe94570d0c5154e818032009c0684431992a10c415e82b90e4e1c7c74094b92976159c3878709073619e417b830107b6099cad185f701a6498459d54bba9721cb40818221145f087c3a6928f256a21544038b43076e39341a18389145d52e6622848f189d44be1be928e9d031c9c38f8e810e1e1c2433c82f7060214ec1ed82672a7a351a740c431057a0ae42b38e8129765692740d5370a760f6c7409553225e17d4a5c8635051e186485f554384d64c52a5dc37b251d2ba639685f50a06550a218c2bd05721cd439387330e3e0404a7495372ace47e429d8c9515d20e6c06080bb263a48bc3878567037608248ed954315964a2c10f928f0e9a4ad442488551086201c21883b706fa29e41a18c2c95d35734a9b91f929d254649458d2f140a14eca7c87270e3e1cb4ac4870f06f60e5c17b83012b9252ec13387fd0bee54a43f780d31aae3354aa48ae8ab13553c64a85670e0e16549cf94bb16021d1c2d28855100e0edc1a19589145d5736393871f0e161c241bd8567251652ee947955f0a5a52eaae5c567251d569624a95a4ab93553c5a1874707694eee39a8733277539367268a44ab8f085c1088a2eab8b3fa42618fdaaa7f2a44a9f8b0eab8705ec2b7849caa770174a9d55c18bbe4922adfc5d927691f86393872d0fc156f63a583b68a97177c2a54b3b890a31ea534c33f068629a251dcb3b147556ee5f9848517dd56e626d943a822f045c0a155b784d60a8aadac71f0e5a0d34acf55b3846208bc13355b18bee17429bdcb77161e30849bd8c6aa16b) (ReplayFast.packedGroup 6 0x4a0e5c684851721458e5b795cf15b5353682b8d4d1f1d3dee7bd845508be458a7bdcf6d08a23dea930c4950916120c65751a7890a33342968ab49fff225c8b284d1096e3fba634cb0b0ade31a20b9c17325320eba7d4c5df008a51127b4c4c71ed13e868d384c51ffd28c67d08a311f513e8626184db1f41491e00680b0a437148455d520fa41e2b0c2868ac8a41f148ca3451f1859e4a8a6f5c5f71bd5468e5c3848516fd44be1488f48a16b1764205805d15d14166098935ea09b40947ae828d2151410e0198dcea05f42fc7c4828d20a5408e0a684eca0373e3c0cf8ffc98ff54145504b3b967631fa69dc0891a753fa625d84cd23453f1626984cb09723fa277fcaff16ed3b8e02d8dce9d6f02040d080b09d3725bc24289609cff2e8c2428b96996f32dc2428ca88497092c2ef8045264d38862ed905899133f0c7e584c31f89045e188811706112f9e38593fb0e1d2c062ec91bc95e7114477c4a9f8bae415a540c5d90bbe45f253dc451211529ae01c91f094bb297426d84c52229297687e84c721e528ee51d8e911d26130c74d4a3b9476136c2628efe94773bb42638ee29463131482649538c8219a249fc5090a69239631f8668919b40bc7ce84c7206d1d7e6498485190518065228a8514f2296c9b78a9e836323ec0d889530a462332212c5d909d50fae33c83ea82eb1c9c38f870b02ea0fae33892a087cf0dfc518435188fa32220d8c953127e4ab4472412d825a3ad42078eb6825b107485a40d381a63b6c2078ed081a71074208913280170fac0d8800b0c021c9c38f82b901a61c3c3848be7225e0e5c33c867104ce08c42fb812d187a4e3c239412daa1a113c0768c951601034e15e82b907d606c4005872d0ebe30f48fe80d307ae0f54232812d0462098c2fb842b084a01b4a9493a501c2027a096c1b100160fac15c82bd0ebe034c23283d523fa564461e858b0b22159c30080ed0e5a2bcc1a8822f04ca0f9c21583370bea10945a1941f0e4e28ec535812d1e1a3b3c75c8e990d5205a4540826b14c104b65a183fb006630fc03e876d14ba431483090a921763eec114805b0d52101c1de80830eae04b45624a5da526507c2428a5d04d629ea61fc16b274529ae7ae8f8f0d52101c61f8cf090ff0cfc535435195e606c400583eb05720af43af80d308ca0f5422780ed187a0fec3008267085617d4a0f887f1a260d446978e2120ae40542ea828f20b61c1c8164e218bb2353614690c49a5f3cec2ec8f8e9a273a1473f8ea886a3344c69793b5051e0d4417a902c9a5f40545b4906086a300cc1158081276a0a3c80590451f4e40b402d83bd05c201dc1a8901a9a273cec7a28b6980b62ba2579c1b100160fac15c82bd0ebe034c232858b01da2bcc13283e71f12424c782911b23263fcc019822900b60ef404180750eda1d5c085810d21ba14f48ce4b019f12414c78290bf0066128243fc233084b186414195ad0ba1034e21280d308e11d7e0058601192a1d7c0d882b907d6002c22780ed0c06097c39691b11f12414c78280330bb22ba42508055217e54a430c958d10fd1d7e0d882bd05720fac00586011602091412191e5192a113c076847101a61d7a580c00b0c023254579c00b01da180c8d8909320a63c14565c05b0bb22ba2301d1b1083a3c12069c5f501a50ad615a952c8c031c7c396834d2b350fae0d880c3017a002c22780ed0e5a0ae415e94f10c022bcc3018231082a54a4036842b298a55dc1f58acb0c792bce38f872d2b35180e07681b100160ae415e86010c052bb67d1816520452ba601b921b242d29ce81a90b7051644d2515c8530072491a4f8c28b22a1180e2278267225e162c235842d192a53e4301875faaa618f68b99189236254ec7824601889e0d34131826517ce11ac2168c950c01180e6978ae9003e12c2300d17323623c142eb84110c01156602e805b2109002eada800a8a7b195c4f844a181020a349f4446f80823a421f5d53723c90f9e393871f08dd0efe18387070619002e0d8853b0016564415c82bd29e214d427283fb089e03b439683bf07ae0f54210850907d60384071952d2ace4edc08284a70232048c69c83e7082a54a430184a087cf098c13291c507cd0fae8fe82b9057a53c40d880ed0e5a040c1108e1707d61564239853d29f2162c4f884b12b164e4c082801f2a1a54a4301c6031df23ae474c8e851d623bcc1de8083045600ec0318e21243d180e301949d006600d47924603a17244147f291851ee642141158081006a0ef402d875b00e91566393871f0c2e0f8c384912f0ce2099c11895b08a7b0af415c872d08e653e42c584b113e2007cac595290943449484b8ffd1e1a465c8c690df02ca0c5423b8a6a87d7113c131826517ce47142c5846529f212c4012952d07cf0f9c1f5949d1d523ae4adf8e8487d742e481e95bf1ee50f9e84b8f0d231a018c1f343bfab2e185c238400b85720af40d894f101da031405e80ff0202030c39a87330a6a559c8ed820929f2536ca7480a109ca14ec1fd844f0e4e1cb400593a70a12109c13185f704be4eec253855908d6105431a853d25ea0b7c017860f00aa0efa1f3c0770eda1dbc3ac87b107d60f9c2d3921708ee410a1dfc3bf09423be47548eb91d863a641de8089087a089c08580410ebd1286250949d006e00d47d344a1a20a3f9481e85d92845))))) (q (q (q (ReplayFast.packedGroup 6 0x591431e51198212128a31ec3c1078618f287fc029005a008c00d8c3d11f60994b2383c30c6e0af445988b52c92233c19e911921fe175c251933f28955926014801b089e02ac0668f88ac8f0f048b955d18d165742b22cc3d0932256a707ce0f00f155fe2f9957e9feb3fd4262919e9fff0c0418281da929b1c9438549458a163ffa459d645129a251424382bd116507a61c281e8ac8b12144a254378d1250dab21c2cf061159060fb81ef03ad46868d084c51fed58fe8aa963da0aa0a2c86149718a5a1464b1e89710d1225aab1ec50b0a3250dc4b5563b859e573ab1cc2bb050905fe0bf813f03ad53d632e852729e95516298954489db05343ca883d11aa130427641e183c20c42b1bcbb3292a2b92b1ac38124cd58ce1a494a8ac631ad43aa45578e6e155cafb562f8432087c54853c78cee1b0a96ac57b25a938ee1c093c6966f15ac2bf8577166d116622c8e3aac5b026c2264f6b88ba11847b554c1aa665302b15c389134958a659c8c6b292a33a270fce1f136d589e81a8451208958960919200ac47192c2584a9f8e5a1c7c3624a8195022a7c81a56218cda19cc2e84e319c6246c2b0fc71d0a0958762968d8c9fb743cc25c90fc89973f842658fdaac37586c7f984cf2001586e26884db2369586614282812c2f18741ba56158eba0542b09c45f007e0f3ab08d5d51f1d583e3448504ac1b020c059560b99c60c1ab04c043079d581e070844889530f0c1f68157095127065e589c0ac0b190416644a98a0a12a42e84dbf8bae17c46df4f7788a2117c7bb4139897604e23b1c5df0ec5580e2438ab8ac03164423a42cb8c820b2a960d2c1026d4cee34a933a886b105c21a84a2a813016ca0455ff8bfa098c906825ca95b52b44d655fd9efa1822afdc61b0aa6112aafcc09d0c3e0a12afbd4db09611a7e34f94249cb339643db55f58a9a12c2971c37f25c54e1e2ba9386a6470cf499155f383ae4fec0e9430b84ca0c2aaf8c831061d57be2e384b0a62f167c98b547f8ca20b7a1acc17906b12b465f58ad0a8fb51fca3e55ed83ee0dd2271c5a509c620dc42555eb8e8205ec2ba8586abd30dfc971817926d91f3e3e387ceabcf1b8c37384af06f1538637094e0abcb016c2eb84172875578e2c8951eaa570a0404a952aabc319d436155df8a9e12aaaeecfc9098a43ea644ca5d1911576e29e876882e305c499bc217266d57662308f6c8ef304443bc55d78bb208f2aeac45f22f9513e7c786a31f254d0ea2782089e933cec1458f489c43117c01f83cf268602c2659ccb3172a0e045b04cb387160df46184a3f947e32ca3d9c5d70bb646f211fc5d71c4102be01e823f0f6602baae8c75306961b12a0ec3ab02aa5074ae7c68b066957361688330ab934c940e955bfa16e40d41468f6c97d301442f283de849b2fa412655b5867a2942ad8c45f08ba3e32ad6cb250b0232ea165c5f1062a182442f91df0fae093c00482caab5708ac0408756a82b0144a0a53b588ee211a97dc0f727691b1e2ee86c6a5ab084c96a418d831a4beaad4c30105e20dd2997c71b265d4d269a486f4ab4b1d4c3a8867aab4713cc29a559ba41a14f4900486f867e21baacbc18f0dce0dd2449c893100e0ed2acac5bd0b9e19eaac6c5e107b54bee0c4802e8dc7063c97d46df8dbe1b8c2e848e58bba12fc37888e4ab17013c8f25589803200ac0a1558380920322abec04f1c2d55de21583daaad71ee46cd55678ea618eaaa2c7530d121af2a9fc01f028554ee04980ccaa6f13cc255552981ee116a9b1c3c107aa55f263dc047039a4a423bcc6450595116e0198076821317c402d880b08b6477c9ad41078212041c085877893ab27549b1848718f554961d5868b0e6d361604e8d84a9cb01b4a72551f87361c42a7dc6890d7d53c600c80270199471e8e3825ca95b02aca5654e58bfa0fda9acc36926b1536e329864f0e6d47a68f4944aa3ab47541af54d58c92191c39b54b9841e0e3c05381aca9630e2c1da5491827e0504074527b86ea049437386e1095537ce06f927a9be337cc6f88208a8ef1e6c3ff83aea23b1a1c34285d0a21f1d3c6b386bea1eb443c88e84c321e94ebe0a6867f0e8e0edc4008795107a21f446a93af098e1aaa28ec14d0a3a51da36bc6db0dae1c9429886ed0ce652441f6923280fb0d0c966407b8d12141a000c07d000201eaa41c39526fd51162df85c7288951d60a080c703b551a62da85b90a065244a22c4b1003e0fdaa1ec5f90e6d50562f291e4a7d3086c1da47d5874e18a43ea82a6a3f7010490b91fb026545a68bb84c122d13e867d0917e91fb1714a7d48fb91f623f401753738c9a0b7a222c61b08894b861be826b0e96189497082a503c6079c9b952e18f9e1f343f887fd06be077c97053d78c760afa09ec0db1cd504de09e8005026d4eee113805b274f505411d50f99af2372c2cd4b0d8e921cfc63b482f8af615a458643fd905e43e41fe910280eb00d403a4deb8c3237aa54fc5df153d38760e68e1ca7471a3ca6a538f8682520a952c6e125494dee36d94b0a6df1a549eb465582ae19526c9c6e31b254d861cc93608f830f0c3e0532d845a50f209cc10d0271051e0a58146a64f43ec22f8f5ca6231d142d244a1807a12828e8c1cd2a2d337e8e88cdf0a5a547a97aca4b0a562e0295fca4b0a322e7a94cc50d0a462932948c469257d) (ReplayFast.packedGroup 6 0x1b2443c8587260e085c46049238ada23aa18cc23504660dc40bb81832122143c43c87a302da0ffc1d38027046200644a4892311c615d418c88b10192100405387a71e7a0c5c7a64319846a08cc1b8818311c61e8c28789490aea424449183730d9221e4118907510f208cc85983ff10f21e8c1d38235053e0af44a5873d0dee434c18c8888922f21e40b68911845e08ccae948798f4605b411a823307160e3c488802d11c51e8e0b682350466253c3d1837d071224f401688f08f47253c11787a306760d1c1a6892911b625e410b87472aca20044b5852712e51e8e11a823307fe05b43d1826b127a0dc40c1802b045e0064ab947a3929e08d4118823320ba4274851831512520d2c4bc834311b50c6e3fe87cd100a0e9c06b821b10f20c6c0f542718e824fa46c888a882db08d411788f9121e1d0448b816d11ba08446c887ff10ea09c41838309024e196c82889070a1e23dc36681790f46240a138cd91100a0844428834d1186474c485416d921e245c47c8741045e05b419d83b110020d1c1a688f51186242c10b896b0a4e240a0b6cd3b11ee243c48b88f90e82228c1ff8235045e08c411983070612049c4619595042e18f41da88f510020cf40a587952192407483390a302da0b0c1388037277534ee11a82330059245e47c82350466245c1c683710306237218cc31910ad06be11a822f035e4fbc09393aa869708d4118834b0c79208e4118d3a922f245c47c51078cfa528a87fc67f10ad424611a823104660dcc1b88725290d259699d853491df230429688ee87ff0ffc15c891f12ca121c15d88bca11315a44a349658576259282cc357062e0c6490950418a42525a7fac7510c75247e24c891e9aef15ec4b0491f890a22e248ec235046635da48dc91911d615a447449198ade15ec4b64917870223da48ac91511ba0dfc47b491586fa0e244704913843656f2488c8f9129e0e1449548f39212252c1be893891bf25b44748903128e25cc05395ea918f029c1c795ea915b0e049f443ff87fe237c4798913115a4ab448c48ada082231a1ffc3ff0736247c82c89131232310446343ff87fe22b4243891687ff0ffc15e891c87ff41644798233045e574c31b82bf07fe0314247891487ff244c3a588f30142416446f82111b321ffc43a8ff5123e4e1c48d850f12221b341ff4ff592261d2c11a85cb26ba24447fa83e6a10708cc859505991e6244c1be838b12223f6c48f50518aea1bd2820c523123140ee18a8f4e8a1f063c2874ff58af624627edc23504660e5c9514f778c620ada662c26b0c4a4a1431c496b8d02052c3ca87e310fa05bc9c786ab024e4eb24adccb1090a33123dec05b006e256c3d792170b52169c16487bd26b5256e8ef87d7049e16b416449518bbe10445b4494586ea0dc4493c61d0e31233e00d8753256122d635786b50e6d032e04980ca912f135c2629110908b17c42ec86088b9b126424789ae8b771a1c2ff4525a2ca225c4a28ff48a1f08d411986e706f11006108820f11610ffe2c086f687fb15942af86db0b350f1e1e38ed1081644ca1e3c40107fe3b6a1e1d1fd03a5006e422801a8783176c1e8401b8a4a16ec4b5834d108a006c1e083c307fa25441e3848711690f1e422801b07860f044b5834d07fa256a00dc525108a233c4228f77108a143c00d83c3078e17343b4853291671d4c35f45cd8b9a22cc19e89269eef12542dd4f038a661b0a2e6c8450b993bbe3a7959e8b9b14942e64ec9a3d634ea756c753057d249e15e89268a5f0e840bd852e9c1f0e5411080c524e136be34583369a8f1cfc2d247a781ae1e9ca5c4c3d8d161afa190c2190e8a1a040a5832092d721144b549718072383a4adc2bd12b525ae287853b0035255e340833f0d552556228919491b344d4228914483bf077c8ea48d38d9a087cb1a475b8eb601e2468c74706864162422c3c10786109a2e6c8b5090e25422e4c74511a5170e96393108b7712144a8452587820f0c502451b871a57aa25bcfdb099e12dc88a450f8a4a16ec28d88cf0a1e234228dc5130a3625522ddc50b1879149646c896b0a1617342dd85c90b8621142928c3d12ad23666a3850b286e236429189709a8f14b429088d08deb1b2c3a086f492bb4dac1c348fb814e161a3ecc1fd0e6d18f63458332878b0c543bc87d923c655fa016c18306e100a6113803d0106482a011c73f1b5d006e1e083c31a8e0f0c1e2964700460c4c31e802d1f52006c22891828037177c7d4844f0052006c1e2805d15d203b47bb402dac8e008c01683130c7a0d1c1e288fb220e410412f91912232422247dc31311f618f2492c2cf06660cc439295ec91f70f0c829803904be555449287bf11f6424499f9082924b206c40888530946169ca28918691f733ecaad935a8c7b0f0c1e28eef1dee18f47d48ea704be3c0c75685ef00c6093c3df881b276918f61e284511ded008eb238c3d078a24944ae80231d923bdc31e8ea708a23ea231ecc3d07820f1c12f8ead062a3afc17782f114762552016c3c521fd008e61e89250c7a591c4ae802d004600a42e1801b2076113c133825d05720aa447d80cd205d257619d834d12ba22cc4678681042e1d1c0a583b710021e5443e88d50d56136c4aa503b80720f0c7d4905120764cfe2eb93ff09453dde0668f768c7b591c1e2863d21ff11448c9463da1fe)) (q (ReplayFast.packedGroup 6 0x3522491c01b276d248600d93a49233006c9124917803649aa48ac01b2541244600d9032921b006c928490b803648f2484c01b2465241600d91d89207006c8ed402f803600ba2e8c01b0ba123fe46588e30262251a47bc40f2c2523ce830828d1e8905ce10b817282db05b423848e18d1214c499546cf8d9e24ca3ecc1fb0fb1232629a842a8047084c01148ad8e8222b2462c06d2bfd230e68d89d48da70ab436948c1869258ea451c6532bbd228636d94be847f177c11f489f8bb229f20aac1552b9921e63a68b0c845b0e5c8f840e980360a6c1ff80e8828f08b40a347a9808a227a3d1c20d25c91d961ca8e228da7186490845c587f653f21abc40b29390a7e3258db4853b134c7f441df841a474a0bec33d1c9102d63a380b482db11d42c6844c81b3077c06c88ab090e240206cc2bd053e05f406c83ff074e173c2de85cb0b8a0c641ab816d03be23e448488f50c4a1d2c4ee87fd0da64f040c289070daa215c340829c8da71b4c0efc17d04660ffc0ef829e82db036414f817d02da0ffc2e7802b045e16f411980190b22163c40a84b10d9e1d9413595d3215a42ac26281cd1f6d1d960b680d90b221b4e484848f11fd1b3e1ff896d128e4dc4481435781b20d5c36781cd046a08bc1a383068d9f05b4118823526320d1c199435781b20c64110816d06ae163c9904357846a08c499d834b053e05f41ff83a7045e08ccae988f91212241448589070c4a1d2c33f86d510ae4b5a14fc3ff05360a7c15f816d0ea2036414f8233046a4a8c47b822f02fa574ca78859126610a7e06c816d2b4e0a7a161d3c1018a47f214fc235046605b495182c282fb036411a823302da4a8c0be86cf06ae031414f837d05870af4161429f82fa03641ab80c5057a0a7a1abc6d3046605b40be823525460d5c15e88f28da703640b6942f02f91b3e0be80d90d9e23fc062817d01b205b4367942f11fd1b3e0be848f0b650a7614e890c8b670af44844357891e12144af42c39272123c497429f9296123c4a0417d853e0b0c1ab837d0b6605f410d83ff01ae0e9c11a8231053a230c485874706860edc40281eb0296053447a933b120916ce14f835706fa0c640b6875101b248bc483435782da0c643a880d906ae48bc4a4435791f203640b6822f04660d5c2c890892c790d5e161849112810b0e14f88b106fa22aa14fc235046605b4951829f053a24ea14fc235046605b495188c9046a08cc0b692a3053e1d1c495429f86ae08d4119816d254622bc14f82c312410d5e11a823302da4a8c1a1892a858708d4119816d254608c499d89350a5a085449593af12650a7e2968235046605b495188af042a08bc1a0892b076e25ac400429d82da08d41178675069a0c22112c9dd24720a9a06cc22501b208d4119816d2546245447c40d9844a23741098235046605b495188f702f203641618235046605b495188f7045e405c1ab83ff0462400c14e829f0b6623d447c83ff074e08d4118874d13ba20143fe81eb220e215a2d9c3ff053a0a7c1d386d28587089446e8213046a08cc0b692a311ee05e406c85b3058623e41ff89dd0ffa1f340768231057a242431282a701ba1254aab8eaa85870ffc1d385cf0b7a172c2e2829d0d9e23d447c89dd100a0b0c0f546cf87fe0a7411a8231267624141ff83a70b9e16f42e585c511f2277440281eb029a23122d9c22511ba084c11a823302da4a8c47b817901b216cc86983ff053e22ac06b83a706ae1b3c47a86d3a0b21d3447c46cf87fe0e9c11a82312676241447c874d13ba0d2c3fe90ff121516ce11890748587052c462422581b2089411a823302da4a8c1ff826b11c224440508e810586277449542c3846a08cc0b692a3100a1e8421189370db6162c3878751127212144984225846a08cc0b692a307fe09ac4708389125503661618225046a08cc0b692a307fe16cc15e88f91146237448489152bd2189406c92e28b6708d4119816d25460ffc47c88dd115624540bc80d713ba4b7c3fe431987fe0a6c15f42c3844a08d4119816d254623da112c235046605b495183ff044a24ac48a89dd0ffa1f3498a8930844b0b0c2d9831881b31ff436986cf0f9a0a9406e80d9044916ce1c182bd0b66028474093470eca25d44a4874912320f9a3b2c23302da162c857857b128e2f3c4ee45b384660e0c11795d285870c64161837d11c50b0e11983ff057a23b4118905d0c4a22844718eb313ba4b8402d87fd0da61b3c11287cd01b20a92112c233045e404411a909d0462417411290b11d6617c42ec80370f5216cc3b291e305864d6a18cc02700320324488822f046644bc80a41af9162121c4a1416d87fe05b40d7826b122d06be18c87a3035e15e449941af82da06bc43c8235045e08c411980191182574c816907522aa0734a7880ed1dba2544af8913491830c64460892b035e21e43d191550b1a24dc10f9304918321e40b683ff0466077e13590b2835f0c6443c87a302da0ffc0d788e311c209ac36687411c76077c98341af86321e8c0b683ff035e24ac135930b0fea1f4446041af8f4636443ff891710ea20143d0892310f21e8c0b6822f20560a340d7492390f205b411782332ba63a04227846b0491245e43c908291834c544a14319846a08cc1b881830a1e1e8c18c858112450c6611a823306e2060c48b80a106321e8c3a0817706e6) (q (ReplayFast.packedGroup 6 0xbc46ee44b38b3e0feca0a853309651b6606d854528c6167c02185d70db2347c45784c50a6614d41fd883a8db3175c02185450b3e127c20b880d117214d434c926d10ca1dd440880790db205942628dee9173081c10181f503fa37c472181092a4d22be0218d0f1a3e34846cf957910e12206a7085d090f7221c394483b8d324d041e8480d9cd6107c24f85450b3e361c0ca8aef2bf91cce07b93b08e5300dc716469b804a0a1a28bc98b0a2e263a2b9c1090db114a636088ba8337482440587d7021619046dd85db2412066c4078341285112d6103820303ea07f439944b39c2a107c68a440180864b021dcc10d0277010c09d925d079906762ee8952833748240218bc4810f22bc043869b0b3e19d429a4087896a22ec0438203040e07d40fe8df1117212d40cd819d096616743944087896a066c457813d045239ac2a28573033a196c200844f067651ac2948e1519f234841dc86d90bae016c01c883b10162034a1d91df0eba085467d8d5f0c0e052c34080d70e8647dc3558107110221ec3ab81eb0f9a021c92b4529896a066c2b9842d0a5122ee2cf8cde8e6737c469081651af9066e0ce84b3033515ce4578e6b0ae604f2368c16702d2343a2b9c7330da2361c101857303ea22e4457820703fa22ec6908d9d02ca0bec6f848bb915e1a6c2cf867519bd22e60ce84b314691cce45785e10d361ccc10381f5117647940258ff51172040c69b48bb87f622e6123823704ce17643688d870ae6067445794631172390c086827305ee068c70248b98da2361c2a2859f15de22b2394c34318d11b46457869b0ace1ca43908de48ae74a1c25ac8af0cea1a6a0cec8af033a12d426080610da2395a0cec7290d361c842b3870f115e518c0ce8e1309ae15ca458ce6b223204f20cec8af28c61a6c0ce87290e42159c3878573860635ea0cec8af0bc212cc2b994630802067468f88b11aa6119c0258e3523ca11dc2108e269163081c0fa859d0142068407b81030ad2267a457c69b0ace1ca439087088d3712cc457869b291d22be2b4859d0af615e45a04573915e15cc2ce857b166122be2ce856916611a6e259859d0b024e822d8c48718bd12ce2d881f5073610042b381fd09660754062869a915b010498947bd9b3639aa294c59f0a52326a259c5b10f7a0134a3381cb115a12cca5248ada8ce049c0078d53096a12fc6aa8d610da304f436894129157331c2428cdc8f7b1ef42d8859d0736229a3dec59d174215b43de8ba691532e9c2b68ba0914f15e42b48bac8b6316c42b381fd08024f0434dc69b0ad215b4667848714391a6e2ce8785090e1a6a452c57919911e1650b8579144516c62b387290e421c3a259cd5d0b6252342598da688031e143de840091170af44614401880216743d347bd8ace1ca439093668f4f1e9c2bc856919851e7e3cf8b2b0ada2c9a3d3ccbb0ada32d23cfc56f0b02330a3c2c4010b3a1a0e341857b15f11a0e59385691649118e59184851651100620084628c4719642e8457180265172231c4531c7910062ce92412902386c2318d5c87bb148494e43db87ba0f6c00985b507ed054e341815286373e4c14690c6863319d43a79214854b142c152848515864a4c286960f15910a962858ab50a1a148455b960f157509c633b866f0ba109be645852d1531083e1528717260506be36d929e82230c640d780d902223f6c1cd820f11ce250c498890102f2029c6bb8cf0822306bc06c8111072a09bc243896884df083c4a1893104de1d4c4b388d312c109be0d7890112860ffc13580d70c4622b2107c487035d044606c837b0222238c478874104e21ffc1ce887511d2143c475857126ad04460d780d907fe173c11a802b045e009c11882330032083c452839d01920c6c46d897302860d3c28780a7026212c478b8f1f1e2a3c647898f2304de044432285f10bb24cb2107c1af080203641bd88a7069e143c45487d3100a09c40138019019206bc10783ff01ae0e9c11a802b045e23e44a480a70aea05ec6f994b90f4e232c47f81430f3e052c78c8f130f0a1ef444548a9841e03641bd87a1115223e44a480a70aea4b4a454c0d906f608bc118831b014e146c13388d7069a237ca888976914f0e7406c4401835e03641ce850f1202239c4b48943118e258a0d7c401116206bc45f88b9123e22f44548217114d22a645588b10e822374457932f1239100645881af117e03641bd88a908020e7428788bb11eb15d498241af917206bc47a8fdb115d23d610f874d1156237606c837b07fe09ac98f83b48c17052c0a6860a90af09ac968930a8a5f09ac98f431b81b20e7428783ff01ae0e9c2de85cb120e2374487890111f21b2c0bd820f1b2218a43a0852f0ffa051442b867d063624cc47a4d3b8b1a061469d4d49a5324afa692c06b1a4934ee110924c9a3708749334bcfa80a4122586c46713ab48c42db91be92f3023ca904975a7723824371495f8e5a1c7c35f494f844e4e9a306c0bd0205182e732957e8b4f18342d3860a832b00d40ca45f58bea50f24a5d1ed2399006e00d96208dbf006c36f418d803606324a0c01b2b91052600d8148927b006c99246d780361b5a49dc01b223924e600d9490926f006c97e43eb80360faa0bac01b02e924d600d94c89267006ca39492f803651c2218c01b086124ae00d9540882b006c20a49298036) (ReplayFast.packedGroup 6 0x43ba669c403083a3b4a667c75304e224ee49d86be941302b40558996878f0f1c5049128998704fc49149d993b20e144f742cb8d4617541654cbb884e13ec2164cb5884e568c2164cb186ee1b944404c9b9f7205948524c8fa3e63dea4e9c9d3067a27aa645cb290e4a3bba642c6dd1651316604889450501301604780c898070eec1de913897fb059476e4beda7d62fb21dccf1b1ea63d5464483b895db50448724a9d95da2a725f7c16b02ca3fca5f5ce8f02d23b5a5e2c1651f9d2efe76295a121d12eb604794ca974313dc5d0447f88fe45625d0c3fd0b290986130915096ff316419e8bfa967b0cf46094b31848e280c10489050f792ca633a874f0e152c9e13d888181b209144404b1b89062792585c1f903e2075a57cc7250e361afa4edcaf913b62c1257cc38b07122c82577c1c70376082255bcab707160e2459e4aed871658aa568c4e50a692ade637838f1615288e0488a2326892a764ca838f13dd25d6048861f24de25d42264a358816516a511c0910db206fc034872e942f057c1044a0d8be241ba504d13d082e3b4a4f0c4db0ec5276e1c78c52939b016c2f89456933f2efc52d83431791263e01c80770eda1144764498b901a03324bbc75324c657442fd825c8d97040407f820882f705ec365934892d324243844967880e2c224a1c9432979258e9a8830c929312544a4455d8dbe157205bc0b7047525865f5955915a1254e632833d180925262418c02928717142438b7e92630d8c0c8491f8bba29f248ec03d1cde246601e960c921f02f401745038d12140a486d03d1ee60a3485c49078c3611322adc55b0fb124064ed8487185123fe4e6848717dd23e6ac089e091e3125cab848eb8dbe158a144c36f0511238e0d78190906b0a447c446d58b0215b458d46438316061c01745498eba169a24ec33d06862ff2211c7992a310d764918102828f1894adb412fa73e14f202fc6d5042614b49888849108648b41de817b0a92212c3cd87ef109a1f8c1d18745084612741af835d0c86020c0978129028e4f3c8ff883500be1f7c9ce877891bf4a0423848dd8bbe518246dc91711af03a415b4847855257e23c5c06900ca082223fcfd31dba44fc02e840b0fd61db43bb876f0eb2204c43387b1108e227c816847f226a1e2c215941488ff3b7420584a30bae11fca2547eb80ba102c3f5478b9dba235c3c5876f282a0fec2108793227d235e01a816500a2179440a9415089e0fec2109159227e01743c9876d0ee21d643bf884708ee45148df83e31ece455407b81a1248e04ca3f6c5d523b91fae0b2803500f109863f5826122b11fae8ac841f1db9098646b87eb10ca219c3ba87ed04c243bc76e816b068a097c83a805b062a065486982ef1fa5098617c8edd1fa609840ca47eb8fd6099487747eb91ae1fac8ad85d50c1217c446d47eb91ae0c141788fd321a605a446e87eb0eea3b7401a940911b523761a2831511b7097c83a48d78d521a8487782fb22b5232e1b582089057176c962426180b6098483a43c189b620ac92e83c0918f06cc10448bf917e231c7f784d51fad231e25e84bf1fc122feae28ffa917b12d407a48bb8132082220ac3470829158622484470c36158245cc6890a621b1245ac8b5117205ac0b38f9891733a840b48e88916b2bb4753400f801e34922fac00f0be922c600788b4915f003ca604557801e155a456c00f2bed227600793429137003ca95487b801e51fa41dc00f2839209600794ba901b003ca9947db801e536a3e0c00f29a91ef600791c68f3f003ca924799801e340a328c00f0ca11e5e00787c08f07003c9ba4737801e4e02397c00f12311c86007938a8db3003c44e41dd801e07722fdc00f0bf51b46007890c8b57003c911459f801e47ba2cec00f0e6d082600782088a8b1ceca6145298262149c3cb450d801e34941fb44b5a7121e7a259d3930cf511e601a846101ee3ada103d5f925cd080e2d5843a827b020c3ed40af942632c42438a08810f4f9ca50404d833e0a44057400f9a56003c043804d28c9021e72b872f001e0cec3908529009b04f4093804d010e334a026c44f0406003c026813d040e22c470d4207806e013c2f091e507f6395c7358545096504f6026813d1cae080c9438e6b1b0e1a642a288ac827b167c1fd85331ca5013620d8203001e05ac09e400f809a369c6958037001e39ac2a29287040e11e2259d4012625081e1fd86992625021e0438e610b3a2092101c04d1b4d003e72b800f069a22ea0fec037262507d62868523153904ae6258519150903be64785191535003e10382030e42167c0fa81fd0e5e003c1fd84791be21b149cc400f83ea080c0078d0f009a363c10381fd01de1b446f8812b1bce049c73586d90f3104ae0438e61190a04ac7358de91a86127e07b90b481df03bc3b787b10f7903be01b8729284a1e0a007c04d1b1e343c10382030b3e07d40fe80ef1be2003c29a413d9cd604f443d8d9a801f1a6401b80871cc239ac00785451a864c4c09584171bcd03be390859f0e5e142c3628cde81b7176c95e40618c820c546dd91e11b65013603082650b3e036c026853519be35f425a8e5b1a4200d473585d501de226c5628e2b098e283472140db80c21cbc13287210d7d018673582651bfa099402680610db212cc69580db00c2059424f803500f21db48ef8cfb062a)))) (q (q (ReplayFast.packedGroup 6 0xd0c6295241823e082291ec2d706e5470606c89229ed73dac8e0523992061412919c9151e3d48c610c8a86895300ac2545167a52e37bc8b388be96574e14595522d920613cc03752258e4222b2595d5ad0af215ec595522386862e6a02fc56f00bd48568f791ce9bcf379c2ce52138d0255d2908d63716f1476e8ed8a429453290c52a94951451482e3a8870ea3ff192c09251f7808e510a8f8c30d072e0b7a570cae123c547be05d80c1005d478e6c68daca3a7474c5214adb96de2e54a4a8adaa22b036488a8310a3c353fc97a4bb392061b2a572cae5071a2eca5b5c37f16d52fd636e8bf4a3bb1c9c38751db94aa0e0452051d9827e050401751d58e8e1d045d951d394aa0e3451451c7844203140814b8397160e3456c4a4d970614542958a4ca29f3b5c20e914ea32b136c263912ca323012c2358bac9707291428c8b82a31324d419b5187a52218828c1d0510d95021e01e8086a0a324f4828517b8c5618b4138895ea2cb4ee42578e6e8bf7280c2fd513d83721b2a89cca47172a2dbc6208b8ea26734e431d512fa3fa11ccafc83789b5b2de45218b7b1b5a2dca894c5d513993b4676890e302ca3f3288ec0d913b629a41108dcb0e6e44560a08cc29a870fb41f78d42a22306342af510783ee027c482489d927a227257dc37d07122bea87fd0e51d8a407485a90ec8fab037c3ea473f8e7e4992874c56f292a3392650c0c5158f47f47184ac1958215b45634c97829605ca349c4d90d252cde2cf81428d072cdc34143e78e8e0f9a590cc53194e2a9464b8ca12a122c826fec50b085637f249ac9352b2143263e0867aa16732ec29a50b18a6a10b2856d1e127951a4634885fea15717446f2c6911bc942962cb84748037036400d870aa1431af417b8a9e97cf1d4431d872717cd405e80b8ea8a0b3072c82c46d58daa5524590509d8e461cd431d4b418ad22d02612cc2520151c4e2f8871319f5405e80b8eb89ca3240c0258cba91e723cc8054d898e3a394265ccd89197142462df83f8a1130e7416783788ef71dec058508387164b7282ec5d920b941be2cf94d6a0c3276c0c18a6886c706e41b1839ca0bb00dca2d505985d638ea7a4d5d31e920a3c1489014a0a3190c1ce504f8b6a170433d5033889a155423a5029a052463420e8ef2a053100c2028f0ca04f1044ae0501785163b727f7c21f25b927c64f890be94f729ec83f4fe9a05220848134fe1818600ba7edcfb90b2d3f5e8359105221a208630a88209f730e741708e6e9043022423b882108713ede854828b21dd3096830828b20e92c0e30e828295ef30945818af7070a2c4a7d1cfbb214242dc06d90c69f073cec22a9044906b454441a90529eab0a447ae4f4da1de0a3c8544d5785d239ba69ad33b29ca355a465c3ab119532fe78291b120a642d48c448cb82ba232c90643df85060a042db83de96070df41c58b02996732cc60c838518b930961c4838f07063092617c283050216fca874a6994d2314c1c28c1697eb1d443854a6987160df46174a6794d22a8c533833f150919463e08651061d29a6a20833d06862fd224ecd35093a29a4543449d893a32fa793d5230739390604c8e409dcf059426d84d91dcd3c2e0b28f0b09ae3bb278fc6210ba13aae755839c9ad735ac25486549e3b0de43708db29e33354c7fd4979808e25e21efc01507bd3c5e167839c9e27024499e93e29db70b8417a81248d831cb438f86c09d931a5420a4eb7ac4a4832759d0931e0a45cc4a890529d1f1c9474746bb8d76226a755c2e106f1052605d81489c8718747214e8f8c421a3a737c6e724ed39ae2388475087e165a692c1c51a49399617483790316061c2184e618bfe174272dc80d01a1395e8fa8e53812239261ca82809a2b007468a4e4386d20a0a71ec7db24f938ee1bc839c9c6b13e429a4e3184420752716c1671d9d21be340886e97cb1bfc5f24e27a86607c47134e2b99aa12aa713cb850b7e1ef21b2c72506ca0cd2711c34904e21afa70dc00b0739385665d82089c1338242134e139e0a45cc20b91b09c1310b429895609c0b1a2c1a48eee9bfb142caa34df189ae22fa6f7c8bf09b64a5a6f4c125005d27464f38989067a27426f3d3170d2217425f6cbed18f137961f685fe9bbb124462ac48718a91d9e3b3807898e701246f14a1d8ad215e463947858f0a15a42b68a1c9b6b08644c042dd85ba0de46d9c6e50ba11ade2df86b69b4f12145054bef97de3a640b48f049b3f4e6c71848838dbe220a6cecffd1fbe105c74c4d8f898a136c7c14d878e4249f26becf1d1e4e130c78f4be58e0a167224ec49d06822f926bdc1c90445302e6358ac3067a302a6bbc133107e00026b0cd6109ae136487e4d61a1ee136c8914d5d89aa3f1a6aac4db09b245ba6a9c4d109a613348bd4a1f8bea0fda349cfc72246131c888468f8d261a3c2e84517943e145a6a1c6df1a6f06342b14d2b89f24ae2508d23b14213496a2f80cd02be2032690c61b0b3928462488a108d6f171c34b46b18d621adc2ce4d1f8d2e167268ac02502bd285e8188fa309ae413a3c1c783038206d450b46bb86ce0822359c6b30d761672687c38f15292fae3188917254a0a1a5e2cbeb02d62f12681c09501d52eee5878383184129865dd833d14c133e648183f499bb192ca9b4cd399ba334c76d4cdd99a6101489e447f88fe) (q (ReplayFast.packedGroup 6 0xbbc09582bd03b6159c07a89f48f5b04ec15d95f908e23dec2138d8907f604ac899849d26de342c49287ad07f144ce15d95f904ce0af431b86d922261d4440b859b117b4b9c45e89f4a2270aec997909d0c7617d431592d72a1a02644404bfda166082209dc2bd04ce012409d8e712a360aec84e842717fa003c4574bfda16610b24efc9ef06fa277a09dc13b085a2ff429a82bd26de3a3624e8d05892225fa5fec42d02762ff429a4cd999722fb4603833f19b132e61c2838b18352ff6213909d085a099c02482bb057a04449b78cbb07de13cc4bf932d17fa24f405f88af005e071c09282f1117e16c42438a1b067e300209dc13b216132ce39285fe96bb003c0174ad781ea169456b8b7b24b22d725b0d12521f641ac7468dbe8277099c15d936f00920fec09582bd022218dc216909d265e109c65d83ef09e62ff449e813b115e31cc9ab81c726fe1b64905881799662d8236cd0ed1d8a438c83380391b7d04ee15e8111009242745fe893d03264cbc227916f017e3c64017890b0db204949bf81050416071c16082f1266a11b46a788bf226616c439c83b710021f8c09d8817143603d49c78785090e300209dd0e302763f025fec22324f12a3631d8427001e5582109c21d042625ea526cbfd1fa5104eaee91128257142c1338cb9192a1b0c9958689149a04ac180867501de104c1c58d04825704ac295851515194d5e9938d53009254ea93cc80d2b0532e6285842c95072a0c54a838514ed2ac665c85230a422ac28f8d1f1062143d693c8606896f12dc87a53518fb612aa62ac30928560c424fad2c518a907d64fa8487190503be0fa80eea69351142814d539aa643ea9a3c1ef12814d16075859e964b2c9405680ab13392c9659280a714011ba630e86e887eb53941fa53438bc24fd29a0c3ef00dd09f613e82b6a6074ea452844ef89de26e2487c0c3121d43f69818fc309a643f299fc1cb019d4cf6a5492b887eb4dbc1f983f50bf20cda6fbcd5f1bae1efc0558df6a17f3e2485f828f22a127c64f89052a66310447d44d078bb2366c2f88d188a2f145c683532d808e4bf409f80bf005d2a662438a98a64b562c2384a8387160df454153218a0a337a98fc59d0bea1a5a98dc0132a7d4c5e3478332a60f175c8924e8d8072010c7465303899e13447e54f4d9e9a3d7297ed4d70a86045408986cb26893ede7db90249eab43bc7aa9024a5eb07e415b52ed97760b7a972c09101a14b8e174833290db0f5c0618052909f024c2364717907e04da277c4871735077e10c87450b02077c1c784ef0e7e213c351871710d94b7e04892d7855a54b2969cc9510694b4679d819f1f4d4b1e6348b418af615e45a0513188be44d2264c4c9099544b62dd8270920f0a447c7455388ea11c42a989069cd739ac819501181ea31227f4d0111fd2400a7e6d1311f9a13048964a31ab6228c2962c49108fa279228bc4910a2d28c6aec9178919b28c446652978bb22b3e2f88acea273245c15b4bcb979626fa2d8c5b113cd378694b8a15890a126450a46d78d12002c3a786d70b3932ae2428caa96c32d845ca8de122714b0e2ee91bca583558431d4adf956e2e9c5b9838d15bd4afe8998470a0bb26042438a88839307dc82e41bd839206f41044b9989062e6295ec18d0ac9261e4c384992c054ac606c81cb2b110b760c382dca547188413852a18e621c8c35e529f838a06e41044e8f8e5a3a3a94cd5db0a694a5e513848719ad490602192c29dff11f45cc4bbb8236490257fcaff17763bfa91dcde5121145b631685fea2cf10fc0c848bfa2ce22fc26c916ca2ef35c42e395f48ab7156c912515f8e9e1afa555d15f155645da690ca89090a2a423e0d4f90f81185e30b8d2098ff129cb074ab998fe54142418ab8995f15342564a07a476281c2438cae9677498459d4987931a12144c352878c3a18643584aaf930a126455750a18e5a1c7c8504aaba2be2aac26b91b8a50b1d3c49d4b8397062db2386c74f0e193e167c2819f1fe149eea9a95fb0b39066e26d819aa4ef0daca1f82dea4bb1a2c49048df8b7e16dc2e388de8d8309c43604f1786223c5c186409d81b2027492e926ea4e31c9438d86bca4db53345d3526b872a088a2e6c5cd1721499e3a2931a8d6f1adc2ce52658bb24ec292ecc5b005d2cce07a89e693432ccc24389a0a2ef45fc26c9176a47b042c1264b979366121c5cb505d83de074a511d433144514a6106852886430d0419045118e7614424a0c0d912810e9610b83a49c4f102c82e4d5589a6355267cc2b31c4d23f647e8cf88783010c1e049578e8e255a306c0e10c1924be34a892e8dc31b8491e525780964bb28f3c21323cd0f763a283dca4a30af4088444b8a9a11942db844b004a16e425845fb848e17ea126c229049900a61de80288a230d04a7a44ed8a2613b21d2c511275d041e1d2810698b7061c93d48fb871223ea468c52711a12486a75892082eb03640ba4aa7890e2a9a62acc5513c5315e62d8c5d0cba315a8bacae516f145be9e180ea9fb303ac1044c8f889e323a78cd3e32bf21cdc0e3846c9aa7114488644c989923c62654cca9090e2802265cfd91aa6132a7ecd16f22ea13647ec5233857a04449194f19899e3c62819d03308e147fe32691fe8a3f147c0fa524d866a53ac482516d898237c48b64937a9d624da923cca7154a) (ReplayFast.packedGroup 6 0x2c9e5938cb08633162c18c401b8e9e006a64bc33d192d37be1e48dee9be30f246f84d9f8676367a68fc7551a3d3f465a093d89b4f4b5c4db4a19943212646d34e1f9fa216e493f46d98d1e1b623e2cc6f0f8a33a2369c6d302752f7e8849101214e20848344bc79f5a23345b48a3a94a70d0c5294a6194c22f1a4e4d4a71c3d084e109931093432f7c24c89c89337268424c899aa66b3f040d281a31e35266e4cd89a091b70b5c46d40b7807a02da996c03306ad410e6af805b01ee410a97ac97f09322582971c255056d38a671481ff17a94a9e12888d6a2c74b5c2ce4fc19f8243ac0d08f508227044c2844afb95f6458a5c9cb93148e23445c7527b815226ca93cd45f019e4c7416f49b78d3616722e6c5cd0922123c4db42138432084a934c251057d496646b82bea48709449b749338d461fb236cc6d91265379e38e8de6a2471a3c499511fa246445c350911e9f1709641334f7f884e50441334f219e423e2c2638f7ea287490c95c82b6a277194416f50afa276450c857882120e5027e0c0809ea49711544104ffb853a3f147fd519b9fe246bc263919a9fa351540c288ea847f3f4411f9034a47706346c7516f8a86385c91c4cbd997a27aa787d16f081e10447874095812a484603380eaa41724e48f647178e2e01e244ec14111393f6617295969d1300e40218e8896771a8433243519676123c1a848eba4fe51542e088ea864f1e2c1938fd8942313cc95c4a079422281a8f6c1f903e2074a709c40d1c2545be776841d22fd32f6242849913c932366528485191932ae6558cbca2672eec43d51138e3e17fa4cdc4851335441ea2a8658881b106c20684191dd143d60e181b704113a7e79580f71d3d40ce07b8b68a0571a84ace4d0181ee34027e8c23f24952f8e5428b0518a2541c5f14fcb8e4e48ea7e1c1850abd3e8606c86e106e2245c97a48db85aa236a328d4f90ca13e6e8f6957e9bcf1c9439687311bcd33366738485199904be09793f09edf40ac7cd81a11e613da65ce8b7107022d8a783c2471406071c0dd878b1cd53b660678141037e262a735c1c7037622ba732cfa1254e3fac2618fdc8d3718741b6869b10f5363e36f85649afb1d44997870a96bb02fc5ae4b079afa363c7b48f6e95f72becacc8b069c831d440ba863a9c5f121c58b4d6180b617c487a4d5d81ee27324e7cbf9090e273a69fcd931a7e1742676c5790ad233b2692d3f10dce14f2687c9090e1534161ce82eb1cdd33662bd80f49177025445d4c6d802e38ba5ebce6f2bf21b8a504ca0924d12f065eb8bc114592f5e1c48d0e97070d045eb49db93b62e0a504ca0929593036606833d18d931760de859a98a73e4c7a282cb1e9d2ffe06780cd003a34925fec38b18812d6e52a8b5b16f52ace62e8bff067a2aca56dcadb12f92d3e5b7833d169d28362f78a0c97ef449c3789120954b314c552833d17ed2fb6178826693fb323424389fc97830e2c51e412b82562e3615e811116c345ecab34adba88e26aa56bd4d114892a367e881651db1264e4c9848715b9280674a84db1e0d252e4a592ba93bf35847e18d5d1f9523ee4fd83431305101e053813b880e2bac5168341162104ae09d853b11f604ac70948fb91f604ec4b3c2bd117923ee09d812b2ad122f647c936506862a644c146d983fe441a369c38f07122fb21dcc9ab13720d0c4be413b82760ee421682bd171904ee1dc813b264d15565e0826b18310ee636c813b1b120ee436985550576099c21682bd08ea35ec2b384271b124cbc84e812b15ae1ce43a888bd11f63c9a369c3b90db204ec369896693b339941ce4967857a293482683fb0c6e0bfc5b046d3857610b436c82bd027611d46bd83b9084e4cbc84e8ad704ce1d4436988bd8a6a32ec1f7916f03791b4e2388f27013639aa1dccd890db204ec1dc855508e218ae15d95f88aab127497182668773427436c813b02560af42aa91f30576099c3158751117a064c213842d07f60e5418082ff05020a0c00e85bf07f213cc6448ecf0da60ee245ec59b117a0e72315d09d057a18ec315926b2a191b4e07b8a008aab10b423a84711af657e4a45855505562ff2315c63b0c5639043698cbb15191eb64ec838b13bd1b6609d82bd085a362415d82670db21eb44b38adb22662e3670a8d0495b74c9c7a68a4d971a121c4d74967a65e1eb49bf8267084e427421683fb02560af4088844f08ea14d42b3859126de32ec1f7916f12ce28fc4bf8243127a08240e18a4d090e3362526ca4d251e41724b3c267213a0af40888637048624f410481c316c11eb6216812b0f5a1ce43a8896715b640cc2cd8a30a067127470ad36f0a692b6e9938f4d15b5259e15e8223084e362484e842d025611d42b38e1511f6003c8b78bfc91f7553c0bb81f7066e28fc4bf85a510961e6c243896711f652e46334e15857a3d3407a8b3f96e2121c4d547ad857a088c1338d89213a04ac31d862b0f5a2b5c8198a311ef62cfc93d8a8d012e3852819c2bd02221274122833305a6245256bc63b0c5611c456b809b20652b5e213909d057a2a340078cbb22de08223d6c63b2a9e4c9c7a68175057a044456d9211048a11d43a289150ace1b8456b46d984ce0aec2138d89027657e47bd84710f5a444c36c9133893a342c199833704860bbc9a346d98ea257e42388f7b07f618dc36c88172392))) (q (ReplayFast.packedGroup 6 0x4ffca3e420781da32fa0b9c04b175a1b2a008c263057209941a6801102e6081c1ef842d047e0fec15e80ed276622fc65b8eb308ba27521efc3fb061e0e6c1cb83df23fa5644210929508a615fcafc828305024d5c94d85c7004a500a2bfc3fb01da12346a693451d65123615e926088a70fec15e80ed08a651f44ad852d2362414c9a28f0516d2424a229c4611e8a3cec7428d2f16d10f7e076804b1ae6393c94d8683102a174c759420782e60994187839707360d3410383df1afe384c64a8f6b184e31f454b8c4525522c521efc20702e60994187839707360ae41a682bd07be35fc64a902f235a12342299374891b15fc24693ba8aff12545c844538afe2df2103c265061e05cc1cd837b069a0cec15e93011afe384c64a956d26ea3634aa584cb142e160c7d441738022098c15c8265061e0d340b98453158e0fec076820727f33acc9a291b6840f0e749fc82070d054ffeaaf961d2515114e1fd830f01da114c11f842d0a6a32ec89e8b2b1d653c4e035815e88a7040407f83fb061e03b4210804b1c9e3c4c00788150ba616f475993f9032602ec0a4879719be46748298ff32126130422953f99f721a0a759cf0920aa2da484a49d5a0fe40d45b48eea82e705cc563834d1afe3254222cb2b235905ce1318265069a03b49808d7f192a3aca008c265061e0d3419d82bd01da00441cd935d084e10ac0b991c523fa498422291f30a6a13949e0444586f60af4285929b25161a0c6c6417381da012c6b98e4f25361a0c88e401184c60ae4132830f06764d74213801123fa2b1c1ce817323e611120b9c0ed25ce12d488e40118856142c1fd830f06f602840258e4f1e261b2c0a289d5057a03b4a3e928b24c205cc10b83af0ffe1f1c88e80110ab20a649a28ae888a72da47618cff1d3100460088453232d4fbe7589097201642d48424829905239fa9f5d61b0ec63e9a9f3d3450d4249dc5b4909aa7b30a3480553cb840e39ba9e0c90d1a9a0d5c68946b79c861adc35d53bb95c6160c5d146b79a2a4b5c35b82848ddb1a243765389a9be2dda57ec48507074e241c18afd06fa2c221c1c3830712306a9dcc0bb02924ede481955ca123038c8489606a76b00d489453b38a6a558c29d5303857a4c0a37fc4f71b0d1ace37f8be50d6638d29d4c10b27514ebea458370a75b4fe45bd53ab8106020485d53a987760174a3d4dcf9e8a17c47c746979b9e33ea127c5f1049d193e27f85f90c9e1a5a9d3d55d0a12129c0174e379c6e18226e4c28f1b9147060e791c121e94e9623e8ccaa2af455c8164b85970a585c44d44eb940634b42758da8a6774cec9d983f88fb303d4945428981321f6430e8288a743129c1fe538babb64832573c57b0af22b9a8abcedd22b242d489f515380da099a868d4151fc20c2256cd11920e921be5c08b4d16da2e2456c886f171541ce87590d120e6455c1659152846308c4036802ea5570ae47bf5137980e121460940119e1a463402e801090532b8c9558b76802343148c690df232e3c347fe822b0776042c30a808908ee00d40088829087544767849055231642d48db4fe18bc2562a0d3d5af272208440d383b498eb246c7f0868298cb31942428c7498bf317c2428c6a9aa335446ff50f7a1ee225c7e350e38aca1c9c88e50d7a1ae46048be907f059643ea866d06d226e433416590e2a7132dc456e837f16c54e1e1768f1ca70b1b6c66a4de79bce14229c0cfbb218e247c80a5375963a123c58a53718f6645f42ea9180a16f0a2c85b536b955241244ed4ebda6d63b042078ebca6d7107420890d4a6cf45f420e8eeaa6bb0af41a8535785020a0c00e9090a68f0ae4afc46a98d52544a5a3cd4d1a26102c4864ae595ca0e2c1c48b46a68b17642ea905a8b931724ac9849509063342961c83522b21a848ad44459d563ee42225283a586485a93bd0530d42416a930d2831593123c77f4a7184122eec6f8421d843e08720a9ca7102a62b2219cd5f91e910c9e0888905064e0ce290ec0f513c544c607a8b4a9967035c4ff470b8e1632cc6874db5a2623d9a66dc62d1bc915062a089ba997b507c8f14c39819e071c4c54bd1997a126490e4b9f973e2f4461c937719b522962b688a48a232d2c5218b790a222dea654d20b1951233611f88cc843b08746da525d82ce2b022afc5610abd2cd64be84811491269659a8487134948ee04680ea959f31b4a6b48cd919a39945678fac90ff21fc54450f3898243ca916cde10cba286234fc69f27b9444e2fd825c9bd31c748894787927a37a210dd04f27ea363a07ec21b0f0e03f2905c47d0922282a88ec59d0bfe1b7a681d23b0b2d0ace1598d02a14f582c1884cb18bb209ca4e9c775001201e24c6c543268a050a2bec04f022d15ae2b5857d19c9253e4e9898c814b0294038894e97d70d2c6584a5384662faa211c4230ae1254e52989528993142c2644351a4c20d42834c0d9241537c604c92769bdf0d2492e42dd9be237ba015c02b05b937c62b38df099d7177467543218a420c821d2c343074931fe3a094b084fb039c13e415782ae31fa67cc1f919f123b608882bd11d9256608882bd12b125be08882bd12dd16ce2d981109e170dec88e496b868225aa773c013245935ae2dc8d6a974307dc5d0498f8822263a711cee71e1532c63458e2297d72faca96417b8aea05ea598c2311661) (q (ReplayFast.packedGroup 6 0x21e4ac8954f0a1603b41e483d70842557409085670b2e03d42d292bd18ca213424d83211072137432e913688a728a48ba8ae7064244c2152c2bd0eaa14d4152842109f20fb423885e70c2e19442e842a581da455a0cccd7f04c600ac0088235069a03fc08080bd01862eec017853500a70fbc9db402b80220b8411a834d068e099415e802b05721d540cc822104c6111407f8bbb23de014c215800f030644ea029c2a500a5111611083c2854b088411a80ff23f22eec2dc91ef05be1cdc0ad806b2732081a0ccc34d00560af40cc81a79562123c94941998b3611120c8c23501fe030405d8aef177648e4789405f80be2f04293815395ca31e41c78b1080bf45d429391d280a7384c2bf402b80220b841a68263005608841e18221046a03fc0608bbb23de14ec29a83ef277100ae15e850b06762cac3ec4011869a0d1c132833b01da0c3c1bd82b904c60044015839b072e002c02f805302a60fec2168191283e0664afc84651a9a4d142d08eb2833310ac00582bd252656442398be50c9e469c29182a4832310ac1cd839706f60cec0c895f9205e0da20c8c00b06f60af4239856717ca193c7f991b5233a131c2874153861e32541cd839706f603b4229902f185e32fa029c2bd014203fc08080bd0186014c215842d08ce11ac94a81531686507c66f83ef03221c84280802f0d9605dc2d08cf111dd064691c8ddf1d36246c7fd4153a52a0f9406180bd020203fc05082bd02a60fbc0cc87210a0200bc3658e9b02ee156c39c8190833348e46ef891b23361b3a0a9d54f057a066424d8721104a38f4450873902ee054c4208807075e317c96a8cf482a70af40d38153090a2ad496a8a32834f408c2738cf71155066615e8ddf0332317c417919a83330da4aa782bd075e200440287fd107a21443f78d8d034e4bdc0cc8a5714ca4ddc5374199907a14742768198834f1d345cf929d09cd014e22780ed192a014c11f8e130951014e05082bd08ce11ac1e5929500a651a40d788a10e7205dc9c88ab9034e04c43af84950906332a229cc9506d1014e1e585b9192a553c15e938500a5017e008802b0016098c15c8265061e0d3419d805f08f6114c23a447b8a6a1394005853b07f64714285830f0736553c1cb837b057a03b4210847b0ace2f9433e8369278209a46c68c650e8a4c44426884b10fa1f1c35686ab0baa25b414a450f9b1a317a23dc53b084214d427291c50a160c3c1cb839b06f603b41b4812188e657e49e04053a72256bc61a8053075d017e2858265061e00ac1cd80112a9e002c1cb82b906f60d3419d82bd018604849d9853b0a6a114c45f842707de139465d83e50d9611b42178c5f1d360ebc0c688050ff636340cc805f090a11ec5e9405f98662cb4664805f15690486132830f00560e5c00880c3017a0284285839b04c60dec1a682bd08ce11ac94a853b0a6a108409081af11421ce40bb81f7274e3a6c0c8d2d511ce1214476412181da447448d89030d961424090819086d30af49818e7f105206c62428b6316e24aa456e4053900a21442e4402b8022113c13182b904ca0c3c1bd834d068e0cec0768053005656441b4819304422b1c9c1889b0a1e159c8e2844f057a03b42328557192a507c1fd8d131a9a4f9c9a28ccd03624eac058877d0f021d743db8609270217c49ec4557a05e32f21b4c44f01da0da4287c23f085a384c64a84a989523ea483d8b691dc912a6818900924923a9a1b4c30f073a564415e875506d2337c2548c951fb6165c1eb842b07de08cc5eb84a7094a00bc13f93628953337cac88473225e186c39287270a0e141464a855707aa12a21b4c2bd073a1d541bd833b01da0da47ed85971c862f5c65f85f50c9e167430c863486d311cc89795f90dce40bc57041b19e4a134c7c9416d810e001c04194e31ded00ae187837b06760af407f8101017a030c062839d005610b4709875502da06c47ed89470d6d05b664a886f2796325436a871480570c3c062839d018602f408080ff08ce11ac973816d192a337c1fd842b07aa0fb41f7895b01da00ac63a93f882db0c3c23580c5073a119c973833b235a3f442bd90e918d1014e008826305720994187834d11d256448fe836900a64ecc76d850f04420d7430685cb02d9143e1ce8bd721490da6ac891c5061e0dec19d80ed06d2088456393830ace226c29d8535084213949e08cbc86d356448e2830f01da0e741b4850f17ae14ec29a83fb07ae108427284f5274e01fc456934512da40f41ab8ea892db09043d793ef0eb22da490f8ef2915b415c113918d21be3ff49d48f0c86d30c3c1ce9591057a1d542cb853b0a6a0f54210912f0e4a1c9c1b485091bca00ac4564715964225b45f195c7075e20043ff887d10ea25cc2a2871529b925ce55194f7163d25b654d8b1918923244106930491d3004413182b904ca0c3c1a680c5073a25b447493b317ad23a6132834d04c600444b680c5018602841878597276614ec29a88bf084e32ec47483ef230525b618780c5073a030c05e80ed08ce11ac973853b0a6a10844b686cb2aba061c63a911c92db03b4481891b2239256e119894792061aea474c97312da23a428d89468d672c7c6288c9f0a36329a2bfc23f01da27549f5961b0ec6414c754905724ee3702229cbe51ace1acc213401180220994187837b069a0cec1efc567057a) (ReplayFast.packedGroup 6 0x36942b982011c32176c0e6909d149a0ea413293cd27a603b44a88d271a2235bc6864573840238645268a0304ca37fc73685731a590d561008e19149a0d543b184111a590d56050820105c638641aa82011c32503422782011c32011410281cd28321ed4434940b03390816050820105c6386484e8a4d1406081413293d301da193c6918e631baa37d472e84110595193e501864f156a34b4736845d22312ad650185db09aa25446848d27081e0b2a4a8d4351405193e5018dff1a1a37e426a95e4840b427410293d28a0f0bd4133420581da08046d28e191406254469442018c9e141c958909d1406091c10082050e62011c29d8535084201bc284811915ba385a283cab51caa193c84e82010e62011c9588cdf0a0a45bc283811907de2b768f793d2956b395464a864f869a4274501824704ce56cc17793e50bca4f4c17f8a4d1406091c39587350e62011c86892cf237e18840628e170c9e19642108e60949b0c1417e944c93632fdc87747bb8f7633ea23eca4d092211f44d84aa38552099a54dd2e908e11aee0fb81fb0d752a5e88b8ff102ca3c02417cbbb25da20bc194880c94df0af4a3e928b0686557a435c89d166d06360c684b08de741d41488f448d3b113c0a746398c8649ca1c2c7430c4a0e1436686390d3a33120f4c62503d118e63668743279221ac44486390d461bca532cbbd0d1d295e15e8d20942f174448b827c93b71c1c8af49d59a2a22ea430c63f10c1264e33a834d22bd25e60e692fc92e715c473580ce80e3002403891fa92db17841e5482b89b620aa443c89f02ca221a4aec19f0c3104de26681a3026d221e443800092b708841ae494d88be03dc813494992321e043db93c4928f1014a11491b84c60c32477c16b00010d261a495ce8a1f099428748ed84ca23a612f88e7829e04aa45bc63f0c82436a456cd3d116e365a455c50b2b36337a450cf99203e13148104879992a446a437c9091e3d210648b954c905f00bc12b82de90531c744a647fb992a55a23ecccdf0efb14d488d445788ae44aa39bcfa51f521cda22bd24f216e58f4145845721751cde85b8fcc8e2f094c15f4715857e1c2e15782668e1308bc15f825f22711b3e37f82088d6f2be438446ad807a501ca4f46aba4f62e3a328cc9b1d6907660ea82f503b1193e39882011caa4a84990419183b6064430c4635883a48a230dd2d90529153e2a792248c331864571848515b9186615e89928b8703d4627436f8a5a08642e1816e8513226c1b782890c32168a301d35922c5172eafc904c8b9325746c8458f843e48c22bfd5b516ad156e59e8ad28aaf0af455c95af067a2524add45258e3e4772287c25f025513b64fd80a7163d139e27d8f1289bb0bd47ec44c7806a1c5a254d587163d123683a8df7226911ee5b8848516ed114e2c887108707369cb0c436980ee3df460e4011869a00420d3c0c525f9004600881a72b2247f422981a70022099417a91fd05ca0ae42a196191e920dc4a0f82bd1cfe4c0c1c1836888a70bd410341a7834e031497e801087bf2bf457f438383622bfa1b6c2850502187470642a58c3a0a120d3c1a700220bd4ac891fd040e069c15c91fd00220be417282f5091a3d242a19618840f08840ec813f028247020d3c01105f2069c06c804712f203fc08086cb0b3e0a9405d91ef1206003c29a8cdf040d0a96a8b8010834f0bd4008419183224e547c241919f9e3d840d0914c82e74124acb859882db463c86391991042426a02fcc5903064f8a015c46b0e21004619d8347069a0044170802b00be1114388816d088a1c442c7853d0ace0a942c7853d018a0884980920508562ef40c8416d8176030411a834d03762ecc29a405f80560044132805f2b220b8411a834d0e2205cc0d3844f0b1614f41b683fb085a0f54232816d0706337a0b6c2bd01da20d48d88e7f20a605b4790436d869a0cec64a8835192a0af48d88ab9234630d49c88e7f083a499a0d3c34d06da0af40d34383a11e587c687436d906a12320b9c2e10e220ae41319591001608d41a682bd01da05cc2c5853b0a6a14f41fd836d047e11c45e395f91e9239fa1b6c42107aa142438e870a82e7142c17087110ace0cec15e87d880bf00ac00882e1069a0cec02f80c3017a1c442b3858b08d614f40b982a5885a384c2928c95202105ce11a853b0a6a109c65d82a480bf00ac02f801105c20d341a3833b0e22516495b935d085a464402580d101220ddc1ef8afb08fa0e0a02fc02b0022017c0b9432187124a2a02fc2e1069a0af43888d7f0a6a165402f8cbb0d96063c57d848f15fd05ce015801105c20d341a3826501da1c4429d853507f6098c15c80ff0202123402f823f197629c483a901716d240b202fcd73174205ca015c01105c200ac02f8121818a111202fc01105c20b041a6834704ca0cec090832104c60db456f805f106a114a1b6d1c522a23254a0f83fb22b241d481692c32b390c861a3834d002200ac090833b06422b7c02f82c106da276c216846708d611ec57b92e7168246b223dc05f08a50db656f805f0c050c861a6801105c200ac09080c3017a08d48a88c9519be10ac48182a587de00bc08f86ca8333478c6d68ae724d904861328199238a35fc15c82630a1600ac00882e1058208d41a6834706760a9456f84531e922bdc5e095f906da11c429a84e5057a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb46888d0d147e0b149e680a1060a074c4ae8cfc858b386417182c4875b03b450185f11c32175c1d5803900b6105c03b877710ce182434c8a3f1bf50b1650185f10bae0eac6948dfb058a105c51f86990f750ea670c8a0307520b8c69482c50072016c20b869687530ea41d68e071a3e372471284589a1f34840458d0f1b4934860458e19007e39a46d28dc50f6e204447bc5d711ed25364a68da09a3f280c69491191bf50b1650182c51bb5022e6ad82010115347608581329a1f0a447034d098c964f4267bc6fb0e0217ea678c4f32891333e7d3828b1f753336298842a99931d4c9774cc59fca06847b9479da2aa1e7451b4c7d98fa3f4c79281a51ff132f602d8cbf0d4232f265fc41f032932f67be87ec994f3ed483a40db8822036a64dc3bd01124882648d13508d64552646c4171b7d31f663e81a3033e3e3263ecf670342455263cc26b1b8d2b868ca8fd4853b2b8414e84d90982467a63ac4cb1aaa132426b91ae98df01bc21848a5883a22921b4c40b00ba0da261ccbad0d9630e2634cd852b2e49ba632c41110a50f0674c8ec31e220f047754b43968630aa2b5c56b0f4d1f3e98a87cf052d312605d81b3120a1b2a622c34d0d852b3e02e8ace8e1f24243874c3388d638e2225c44b102a005400b9176985f49845fbc2bd08f92e7e4238d4c93a7010448f93db13a61eda31fc1c70dfe2bba09cc7b510d21edc020863f02722182010c01d0041285e2e38bf692f30d2c5cf463981b218e2013c027142d1aee0fc86ba910708044bc4841846621022bbc2011db115ae2bb856a8b9f173c441469b8e361a6a397c2010e5d30a6152933296fb15e45be42b380ca0aca08fc11f1be109f6318827c918f011c06481bf0402231a613d0611e15236e11a88da981f56248b741df8a5a077a0a4c221029100860108ee697ef173c6b54b3b8baa2cea441c5c111051a6e393869a97c703646874bc784024bf25e0ca5720b92ef65e091d297673e6c95d4ba79e5e152c7a94ba18ba210fc9194b9f8d1610525ccc24714061ef43c58dee971f0d348bd4b7d8432148c6a34b6391760a125aec48f2749255622e8954968712146144b41897e3a4a59ec9511abd2c861c490fe963f30d4ad7834315712c6699a8fc11eb2067c7e341e98e7a07a219cc33908e12c5624a8b9895fb2bf46464b1182621d7a57ec483092a335a573c61915ce16045d344b58ace11cc25a4ae58ea64b02571ca190af23782570c29d23352b769318a9f0c411dae3b58852959f020c01980f70406475a55ac1e127c5294e18a90e0931f10742ec803700b6538c4c78dc4949b55ac433498f8f62124cb0a495180b6176401b841d0f7e477c3ba881110be01dc429849302a123ae07b841b113123a607b924891bb43548bf8dc71fb9229607b912891071a34441464380de190a44ec4c5281907c60fc81f103a91ace27686b287d3076c30c4203a3d61d6402e847704060fa2386c64b0dfd1b464818de689871c9c6a78d3886ab4314145905685f34ae4199402d959e0be40888201008e06cc0df813f06aa00b412f84c302560afa261d415029e2d74215402d848a0aec12f82f9060a0d540df82010366044449c8209027e0bbc023802d09861cb4393891706661964386802f113a02fc280814f0da11c361aa81cd037e06cc08882010ae2003c0ad8e1f08ce1b4621489f289870be418283550d8606fc10081b3022224e410481cd2a3e011c15b8091165e241448185bf0b8e187468f402d837e06cc17782ff040200b4593827906ea294c3978725001e17fa1e3c7ad13750d5610081b3037e011c088813f078e00bc3c5830505f21b444af800f0b762be406682ff05de0d5462c81cd0e1a119c261470d822211b431085e5199e0afa368c2f905de011c088813f078e00bc10081b3037e1e2c2b9800f019a113c17f8355128a31640e68305048a0afc095951f282a46fc99783fb0ac6193c4bf86d109d6121c4a946d1a0e6121c4a988a51579193e7eb90a88ae7056419844c3840206cc0df8047022204fc1e3802f0f160be40958355057d0f1e17c8355057e02fc474435583660bbc17f830505f2011c1aa8111037e080449c82091206130c1ba813f005e1e2c00781cd057615cc386895f056e091493788eb078e18be5e88de1071627222edcc0f067a31ba1e3c5db07f650541e345dba0e62864877862f097e176c8a3462fa1c2452c83b83c52281176e25f90710596433a2b9c111040206cc0df804706aa24e410489030a6913ae54191da89872be429a4355822224e404883550e4e130a1aac091022224e41aa84c384be0ada1aac091003a06fc10081b3022224e410482ef05f20c1439682b10c5e0ccc44e824509ee1964384423f839a1c42102d3190a4a1b42100c205039a0d5417a82ff149a080411f8da51c32387416387b710224f54a8b80450756113c46e83cf1aa20fec2ab4355814208042b98da5149a427410281cd06aa13ac70c84cf1caa130c1718a0306124f4c6bf80ed1c3a545c1fd8d1d089e5702275ce191b4a177c70593e527a637340768f0f051613aa2b9c205039a080470c8a4d1406011c2b982651bfe39b469692912232114471f4573a7ca0d5410281cd0402386484e8a4d14060eac02384c304ca4f349e9929101da38746f68d1d1c66370c4b0805b090a263a1aac20506aa) (ReplayFast.packedGroup 6 0xfca6b5ca970739358e0b2810d09824f6a20bc4212611100620b85d702ca135c0d184009ab7072c5e3469788421a5a2a8c5510b5d04e62ee8138983f1b3460f4d59989241fa69ed1591c02431255fc58d1a7914562958515157d3556763854b1d41354604184550405351e99792189a8711dc69c4bcdaa7a52ac25643cb879610a24e1cbd31386121c5e64d3da71614ca5e9c2b917a5187630e889a96a72d4c19e8a4a97a70af45e98485179934e669e805d293134b63798f28998b33148c54d298bde4212387d3190bfe1c3a274c111057e245c2744d2785620afa58ccf551632186267ecacf1eb10a7667e829d1f8a4002691d1271f92432c76791252836446a030ce771d0e39cc7418e7900c239ea690cf4b1e363d6ca0d8f5e880f28fc203897e9a3f0904941450785fe141a688d2951325343e15f8d0d8c664b8a5a0cefb20022d0474b4d01857e0d1c7144cfd853a466c80084bf1fcd33966cd80371cb1312622f8f448117022c6244c39811630e231fc08b0c7d1c36045870c90d7022c4354b3781162cda4eac08b13a920be045882e840b022c1024973811625ca144c08b051122ee04588ba8a9f022c2a741a78116069a301c08b0c05081e04582068707022c1c14cd5811641ba5c2c08b170932e604590e28dff022c37f432781160c9a538c08b14e12ffe0458bfe931b022c4c649b7811626da62ec08b18b932de04590f49937022c8994c3781164d425f2c08b1cd52bbe0458aee9317022c4c5469b81161a6a5ddc08b263d2dae0458bba837b022c0de46d781161b5a0a4c08b02912d8e04592869637022c6c34a9781164a7a30bc08b0c2d1f0604587c0943f022c8644977811644f2485c08b17c923e60458e5a8f07022c3c148b18116287a358c08b0d6122be04589768f17022c3c544238116108a365c08b0d951436045850c801f022c00745f5811617d244dc08b116121ee04588ae904b022c44d480d811621ea3edc08b10491ef6045880c8f3f022c3ed479d81161ef23ccc08b0f310a7e045829e8f2f022c3cb472181161c820eec08b03b91b3e045890a8b3f022c2cf459d81161672104c08b0411190e7a489c88b5f022c36743f387e62c6c47c43f3892e23e208fc08b036647640df800e80d3022c04885af07e62a8c1338719050216fc39a87bb04ba01a408f81830f3a108a08fc7190b7e2f1c321811f060d1e7604585af07e62a8c048828125ae249c45887190b7e16dc13387350f7650441e5825d00d233e478c43cb88560f2a39ac7190b7e0244140892725ae0d9c1ca86430f3e230475681ef03fe1cd2321c08b04ba1ef40808ee087e71e7454b842d07e5140e65c8c3706fa319a1f9c25f05e2012418083f30a06024411982b901fe0a04b0c81f70c85140e54b879d1c2616bc931850f046e02841349503181a08748d18a6916c50fce2d78a9724c60bc433783010122140ca818c0d050e16fc1f98c731b264d22281c09105721c6414096190b7e501428183f2952f022c04892d70b5e22c45b589268f3b022c2f1825f01224b5c2d7823307961e7445884210c3a44b23cec5e3009246fc1e593fb0b5e19bc119926308561e746a18cd48f3b4fec04882f1060a0c045b5836d15761e7456f8bbd0a462a5a5b5c5af01224b5cab380a104d20ae410e862f16d530360c195a896d708dc5b1cde117a2272463f92d905252cbe119828504aa09c22d7c091209e380c59782851546090c1808881030616ba592c42108d92aee7e8856f0af61604672482b89ae20aa445caf711152a4e10b9322911718645b593ac8d8318c4360435191160d42545d38f12ae0b0432d830a950f08445434a6d8ce219e42e84a53858239ba501c5cb1525133e26784d12001257649e95f292a7042c0cf8132929b504490092b8861f4e1c1ce430b86160c3a43fc4672a7520ae26a90008023022c00847bb81b21a2c49296431396096433b866f1b651cd604582bd0412040c40480910b7e2cc43de804b01860574a3783508e633e4c8ad829120b51cae863828f1f251c8e0458b628d8b013c02384748d572c94355861888972d7465b42018402514c536833f151508066068ac483e73adc118408b83e60804a0a808a83e7112c04582010bc20f2c0f9444b889639a234bd58b0b724f42254d33711a9112e2548d291406016c6d2844b1b362ba43d880ed0eba054431b93d28953107469444598c820eaa225c5d91b290eae30a8c9a858b4e5c2544201858a09941008da4858b0eac1628dfb213a0eb64b084850753254c43f8aba85c71274746848f057a2582162c08b03e6280c12387350e461cc436293cd084217842ff91bf279a1cac39a95b327ca4a8a100c3fb27aa03b47348a030bb22da469441f3a46e4f5206dc4650895022e694808b0a1e036c9e980a1246d036e0f9808b0a1e4f4c1328e1905c60b146ac8dd91bf208041808d831cda059406d42c581da0994501805b0072105c0fd80770eda1ddc8ef881319f6280c18082ff058a294c6ff42c590561a8c6b6408b811650c4501805b1c3200e40f98247058a105c1d480ed00ee1ddc409826705ea0bdc5748d63105636a21d4ce1928620b149e98a03082e17c401c8637191a273430380ab10ce1ee46cb8d00858b253450141fb80b600e42eb85f1082e38da0f9c1f303f60eac7348d0f04ca143c9e980ed0752)) (q (ReplayFast.packedGroup 6 0x266c4e4838917a10dbe1b7911a8dff034468a88f88ca7041c3ab41c1a1ee225c87941b5836a0704104463f808a3a22021c043008239122dec7470e8233ba2d7cf251f4e0a347dd41d5a3b207522afc3fb06a112fe89288a51d9d0ff64e08bca875702ec4828a9685bf012c41884bf029e0c941d583fd00360b7c6f19641047e11f623e856b2c7d0b7e1d582df07b60ff49f685b9069a281c6c4853528be45721d5c2df009620c4008432585be012c418801105be4c0402584bf075607fc0e881c5039620c41ed93ed0b721bfc1fd837b014208742af8bff199a098c23e8a0713ea18dc05787450b5e0c9465445afa36e3fe484a8f0925ba00d494b455f8ed2216a16fc4bf00960b7c41885f9140e12fc05d810105be03640a7804b10620c440d991d90f16099a16fc14f097e012c0e581c5075607fc9f688310b720e541868b6b05be0c341948266878f0e2c40b8491078d12fe06783fd020203fc15e801b08c651f43418cd5089604c47fc4325897e46a426c8fec80370ff42ca83fd240a16dc2de85b5240e012c418814f039a071c0e8859317ce30e40ff8a070176240c29a801b0dba0c921fec04b0abe053c4189205240e16dc1fe81cd038e06ec0e885af01fe1b2c31f865301761122329c6e3064916be2af804b0b5e07fc61c45af90fe157c1fe92070c7e25dc6b4432586220c2c5b5832505bd0ff6067804b0abe2eb42af804b240a516408080ff0b7a481c2d786530f1600bc04983fc8ca7012c418814f18dd157e32993ed0b72157c43f92eb12ef4cbc503455f830a03fc08080bb0b5e157a329c04b1d02033c06895191ae603fc080808f1a6e444432985ae875725dc0e2898a845708ac1d54c859d32068c78443db88420f6a63ac0f708c202c2637c01104cd30de12f8c6e80c301847ab415382a645d2454c03b006a39f227fd2b909fe2532453c38d0c311e7e61b879f215512d645388a88847522c25a43c388460f0a639ca190a4e4de262ace8f066521fe025887e984702f4048808d1a1d2fde63691f511ad2f863fb876c97770fd449547f7a3be1f5c6a2935a86bf05e40f587f706bd2d862388f7b1331208e1178b609033345c23b882310312e6e20e8d4297070e5c6424b29837a472201fc03f0072011473a4a49962a19ca50fd08904be258a490c88b031653842e8827f261d17e60a78311259e16d42db85b9265e0aec13385f918aa09749bf882f803a58e22fcc311259e16dcb218309057a0aec1338283065215dc7a48bf68ae72e6c524834316e1114e2f18a1e85f348341fc85f905f1108eab7834317050f0e5f08c228753121c1d4432fa51e4a2a0acc159067619d457c839b16510b0e33a910e82b30cec16181590b220e6ca3a93191a16248405f91cf03b60cd4179845282b30e6c0ac8e41140d06de21883be82b30e6c06c82c3067605641e1832f036e5644198432f8376030405d89050d9506de19d82c302b2002c1cd825f06120c1c37d8701036e1674197820687870cec16181590736036400582d108460f0c2b98329105e2ed637d87010b3920be12f9493222a32da2b9c2c30736036419d815905a2108c1e182212b1e0cda1e1c221073620a417983c2884706ec06080bb23de2414211415987360364110817f2a3e4c64338951d02b20cdc19a82f303b62c2c060882e82b303640ac921484af095c2b942c3976a0e6c5dd859118e60b0c15f4c73976a0ae497a4bbb976a2584247849c976b0af4746875126d12986530942d1769083e0bc826b041d2c8e35c80109333118c59182bd090e26624e9c5d513a520ce3508041123e4c4c3da85ad10d220ca4d3c2bd15e228e419e8b0e91cf444c133456191ce099a214d23f0ac10f2e21485e107950196032923a80c33484030407d937201f44d34acf82d238b2237c03708dd2036186839510192a9e07b8f58897f12fc2609000932f1014567455d927a21ea21fc43f0ab9118e878846289f313e45dd4915884e33c4216486f9c5e265a196c39b0cf20cb2223cf55185d0cb63268235065a24547fa432d888e1c041964447888e0bcc0ed4447888e0bc415f8c7308ce2a9c15f85250c9a08d41798b0b1a1a21ba639c447057e031c17880bf263219d411a846d05ce1054639926f25ea3edc4e44c7395464c72223c447263a31cc15f8aa785524ff2223d3190c9a0bccb2084470122378c140801705520b7c1738336888f149498c864d1a0249e2196d22f154e164437d859d05e20afc19684471e921732223c2e7057e0bc4551432d8c9a0bc41738591065a2a8c93c432d8b2208d4532832b065a09f457782ab088e3a3a553c64d15160ffc15f414981fe0522545c2bd0222245248bc831002e51221ffc29b07fe245a4c2c2ad2a1925f638186fd0b3924be82a84d71f4d12de51f84b690ef24bc29a46b787360c42334c74f0d6d132e1a68c8a847f072c11f44c98992132c63a882b1fe10dbe28586c319290d064fa80af06860c8e553898480fb25f4340834102961d1429682191356352c1b7807d0f2a1f8c43e8a9302de4e3c19189572842016c01a864109b217543348877083a4f7a03ec9ab100201f21b7c341029614b46c692b506de0dec42681270fc621f45454d4b8d020d0410c8d4b136519ce4a182bd234519b63a982bd022219b433989150c752a3654690ea9adf0d341334d6d8716) (q (ReplayFast.packedGroup 6 0x21c476b4153ab52222a087c3051e2102c62f886a30baa181442f810f01620bbc76140b18baa181443188690cb60c2c74c88611dfa3b7432b812302a6076c699881480eb18dc17f830105d201d478885f10c6e1a8c2ea860510be043c76140758066016c07b889f083a400487080b100ed003612f850f04ca0f0c24b8b8d1b120af478680f7001a456417f82e91ffa437c03a80b182160c545f0400d801a3ff4177833312fd00360198165033e01d43b987710f1a1dfc099800d0d3a02c224bd097092e426c758830105e20c1401980f7083a41d48328fb3033e042c0b28d76892f362415e86370cb61a8c2ea88b31d6200cc07b841d13f628d42d3908510ca10843ba88ef21250f0e132825f0c6e0f0c24b8305224a41ac893889f1d9d125e31b825f04ca0f0c28782bb00c23f2401d8243048a208c24b84be8ac3042c32094ee897f449c25f906a892f4cbc6c480eb06020bc470193f50b460a0c7a68459082e43bc44581c9127d1166a0f911a878703ac1328f5c80c3091412182650a1e097c07582bd0222158422788231fea36240ba83eb104e0bfc174839707c60ccc4c283c30a1633dc7e4912720d6134c22c8060878750541fd83c3223632b432743c39b120ba4199882319ed03ae4768265171a0f0c0758e40878703ac56780bf00920af401681110a1e091443f846b1b124cbc585964125d6125c2858cdf24724fd41e144978222105412282650752446c6568c370a76232432a867b0a120f0e29e830a81d72b3c05f826500920af40888301038a0e54174839b04be0aec6c48e531166105432c80eb19be446c5308a3f078625fc24b826b217a427c86082cb20bd03ae7388111120653146b5800f01d5196656782bd0a1e21fc08880bf0092362420a8265060222cc15d8e5304be0714738844f0cb200bc007941507f60ea432746598602143c56782bb1ca60af412f887f0bca0ba40e28cad265e362415e916d295648cc3908658959f012415e8c0523ea2e64567932f1e4d2b3e5cc8301057a033c567850e9733390402482bd0192024c067844f180a47d4287825f08d63624997934f06ee222c5cc8ba107f6108455d90ae9743179402491e4970b3b1487390a3170a43b25ccc265057a4cac55d90eb229a22ac1d44b8590324392567c46b1a8d2abeb1693ae953f028461c401b88d6006a543c4051aa1056e0ad9340942f00e4646454f8e36153a346c68d142d299600a8d448b7b1d2c2de44ff9a5613fa237c04508dd291e1068a868d7707b435d45cf8b72173a4dcc2ff060240023e0c7c10ba10666a0f8198814b02ac0524327864e49324d1d25117410a260f68288931b4c6c4c640538026014a0c4c1892741256e5c28208919f0dec9b5421bab2a086a452c0d914c9227e01988a484071014101454f8e4e153a103c2071b95140e2818f688e1b07fc3864817859e0cc23d1c8bf17a51a7e44d867a897b1a7c7fb8fdd097a3faa34fd16909ae4682301cd19113d17e639392ea8bef02a44dc80ad134506a6426884b0f2a1e6c0b781e5035117366c8838d26521e8a191d47d057a0c8a15ac389014e0a5a0f0c19115620ad488d81e1032210acaa98c80856b053c2c782bb03c20af40c882df0abe14d42b084e5048e0ad41bd85cd185e17dc134834107fa27d41d787fd0f9a37cc65982a08bef47146c78d4d121a1a7c68945cd856a06442b0853505be053c15d82eb0b9a483424e904d185d0ad60a782b5009e4b2c2fc8116856b06440f0853b029e0c4415a8c2e8b9b4b3c17585b50b6e48346db43838c060e0a152c04f166d07861ed82bd03220d04558911a8323078436192cb278e4fb454f9567029e064455182b90b9a363c557419183c24f1cabb814f04ce2a7cab3941124d207849e39577029e099ca0886c3259620c400a93ed2bc2564446095cf0502205c1768f491fa643e40c88acf148d07861a8814f05be099cad982a512be559c6c681e10b6a16dc1ec85f7140e47f4467802512b6150a467c97917320974110931a8bef257cab38d8d061a0c4461794af1b2907860a782df102a4b3c00a8c2f28fa363c0f08280854b0d44ad9814f04ce14c416f85e1259619d4418866f122e00544678d8d054a1c9c6f585f72a6a281c6ba91fd158e30bc1878f48854b56cc33788cf113630bc1528d95a8fa363e689904d02ca16ba6c6c2b9140d361e2df86171b1d361694b8f3c9b070244a984d4b9d0a3aa41488edc9a8b009404888d699ef0af41d4c3a912fd25f6005897c8d0f1a1c67b915e851b3e3414690c29a8743f488d443380da345201fc03f08663a8c0198f329a4317843268a8a856b348421382df1062053c6a185611e92005415a8ff49a874b2c2f0814f214d34866c486b904ca109c16f88311e920054b1c81dd1c05083e3e687ef041d10de0488437034e47da04dd3c30136082268ac3f70a620fe20f9d36f03e6531222cc03b04523b3c89290a9219644342ea810b08b120de41b87fe99df3aa41258eea997b264c6b395e091271d1c3a18b768deb1d0444986f498df2dbc4d5849316ed30e6093856703420fa25ffd1f31e912f2e4f8883508d6378a5d6c99b0262261a087c7d723be0c540878009049d274e8ac8907920e415a4e0c16709a6107c4e9498b883e32f24bbc41f0fd902a605480ab0c31225e177910690b72bfc24a8aa88ed3) (ReplayFast.packedGroup 6 0x79c10742119586483c29581e71925055e2548c6b158625bc670815716720e24108856f251e483c949852b0dae324a108cce1167231ac25483891586085c47a8ce882af055c67084a918d62f4c7078ccb2a7230ea0abc4a918d62b0c2b3859119d20e2c0ab928e841f2f4c14d84a9041e30a48b2420f98d6159c2c6858b156e483c94741e7841e0dfc10884692b2208940f38c0a844b16342c5854d2c52142cb079292841f2e8c5618c6b042e2f4c66580df0c52083c2b3858d0b162ce46748ab710ae31fc947822518761ff494982470dce063c3e6931504d24e7c7938d6e841f31ac5e98ccb01be25bc1c392e716722bfc61d89dd041e1ff2108c96f070e0ecc6358b3915864ad4108884919d258a43f7835a87672b0c28592930d121bb41d986c5181d1bb60b48167069a3b2a1d9ce9702d60d347e4437f92de0dfc1c3c221238e34ec30680e323b10dfe2b38b390b0233a4108cc6b17a60a6c561896f0dae339c1a1821118760e5c6d5421198d61d34108837f07661ff43e68ccb14322f4caa18ba286b70cec63583431816339c906963305820e1c61d41578a160864949920f0a56324c376865b06b633a44b785a11432112c21691c718d60f5c25489230716055c37a8ce08ddb1b0c0088a1886b719d437641e795860cec5e98c6b09520d0c67381e706b6208c59c435b95860d0c67382170676137c0ac8c3b19d20df41358c7f0ffa1f343f782a106b6091c160863c83cf2b0c635834319ce085c2548bd30676079c4118b3909be056461d8ce906fa09ac366936d18fd208e2548c6b1586085c5e98e0519d231fc40287fd10a21fbc9858c3b2952483c8f3481d9c8e0ffa3fbd29720d91f9e7988d851ec91f767c38f37252e3d023ddc6a112ed1e3620886048e7f15e439f4779ab5e4e441c68afc8ee71dcc65441b3836610aa3b9c2bd08951cae6ab839c8d7b1cac8ad469d862a1fdc3f3466ba46a161405394b6835304c40d4465f93fa0af457e465996a62dca322c9630621182e22a89968c0b117c47444538e4e1c6c22946038be217bc843418d84121c840c645f9978a2efa2d9c60d03a915fe29886c2864330bc19084628a3328fc0cc4511a2be359c361450f99460d0c62744f594ce12544b044e1903a2672254c4a91dfe2e4226fc395124a0b3ca76825923921b945f544a9974612a452884f517520e945bb44a9975e137c5bb8a510b6612a41bd850f09c20cec0ac833d17622d5c1c0868b16ce1eec4e58925048a1c6c372825904a21f0457c450f89520dec26f85111756143c3a78675255d12a65bb84f51752294428c928f0ace137c3a6814d0952143e2878bb08953056425489c9024e328226fc61909be15ec5d144df96ee13d45d48a510a324a3c26f84e089eb13d4528450f8af22e8a27ac9c916ee143c5d7834309c2159c27a82210b6630bc8e380c50c1a4df40fc81d48abb0d0c0a580b512ae2a4c9ce93b511a9143e2878b15170d14462b48ba28a1f13d45d1850f0e9e2ec45bb89c9185e31048e380c52b220dec0fc82068a1f2e8c298868911721af419d8675176215e42708b7689eb18645bb8ba30a463364954833b067a2d9ca548b5689c303d45d1852314a1137e5bb8aff2712137ca44857e89bf07dc5288343067a2ebc4608b56897f125c3518f0d02ca3ff224bd00102ca3c4223ec5d90c050f0e93e84af18b50c9e0258d83180a0de20d9c2df084d047e088855c82334d146b0408d8232072c06c81cd037e06cc04680bb017e024c3de8e1f0a020f0a046c1190396036417e811f0856023400889f283670bf4008808d0232072c06c89f30366047c21541b385fa099411f81cb039a02fc04980911f8611f2046c08d057a00b402382e50232072c06c81cd03660bf411f8d89265e0aec62c8327003a02fc0498d3708f90f0e21588c2864f072c06c8047023e5312046c119069a337c1a3813f05fa072c15e802d05ca06cc0df8d7d265e0aec1ba8c5913e202341048f131192554c5af8b8917022db44698b8a811b072c06c808d023e23244a1411982320d3429a4119808e072c08c80d9120602fc16f8cbb1afd04666bf81b30d9615dc02383c3037e082408c80e905fa08fc29881cb00ca1ef427a82e5064e251462c8265039a049c9d9849710fe17046f285f92511125e29883fb09e6126c227850b01b24ecc1e4887f07aa34fc19d82bf0c6e125c4e18b972c7e16c450d8ac10e8e489c25487fd02961fbc604937717b9125e24b8c25202e58fc3c28a1d19da1d1c91388011072138432f84bf1fd2121c28144bf806e19ac94b84a90c16463224bc21d096a144426f91d5106e489a1e1c1b30d9606fc10481cb01b20f0c284871d0e5a24e49eb43c3837e1ef40e580d9023d0a367828d9b20a5093e0078d14821f0a3482a40b184ca3d2203ac2cb1d8501869cd8d9f2235003612f850f0786003403082450486479407586371d0a0fec03a8f251e8a059401a805b00f235843b685d523be3e4c12782f1207501d618282ef18a501860758f8e801b0f0c030824504860994287825f057a2e3424b800d00ea00cc02d80f7083a01dc3b691df19f60c4c4bf407580ea03ac31b80b1021e12fc7888e9905e24fd401d819f1d863bf418a8645078a494c77984bb082e3c1225fcfd31dbe00ec17893f51d763b5418a83c50ef23b4c3ee84170f1e)))) (q (q (ReplayFast.packedGroup 6 0xdec3d9830102111ece15e844b18be572c23a44cf857a4dbc2ab842d0a620eb2197c2bd075904261e4937104ca133c17f832f02124dbc3028cb514cd18162bf8556899f0f2423a8a310646388c17f83c910562aac7d791191d2d0cbe1e4937106f60af42b382ff099e04241478471065d0a3ea13854d195e171c012844c82130f245838fad14763994084961283f70f24983860481a709941e482b904be1fcc1fd80d3051e175c0fd8605a64e10d60768ecf249241aa147c3c901da584478690971f1e492414787b3218a0c14afc84451ffa067c5b041fb84ca097c3f983fb01a607ec75882650572097c3f983fb01a607ec21a830505de01d478844358792111474c8e85051e067c75c95f916c107ee2eb80ed007210d40fd873b0c0a0c54a2782f11e9d10d62eb80ed1892214c5158e11101e059400388691f660c1484d86a3086a16b43328f45071e3882069c3c901a51fce12f826507921fcc069c0d322b2175c42e8db515b23b7242ecec51ea2181483347f384ca56443f98f4d0fea2174613808f17062aa242ec411109f103c78647f5a3fa564410347f385720f248fe95912bf23dec23887f3133208846e582ef12b51fce23882bd071255b23f8d20d2b9e14d2286c221018a47f4286419b9d7a36740cd8f0e8fab0e2405692dc8d3b042c34e4087800e021a3e8c8871fa5022e023808b120a23e23d2c49515ad13d615e84f48b97172c239474381b2048466191c68e773b8c67d455b857a0e241c5837d0ab62d1455b8c428ab70af41c5855a8e5f01b42fe8d148dbb055406280bd018624d449b82090662205c38e88e306c51b4e9738c2916064d32065c08d019515ce633848713dd0ee61dc84870ae51a2659f84ef172e15047258625900a2144820451fa60e582228ec753057a04445c7863a8a2b4acc4f6450f850607741ce43a7801a4132077c51f0a2a03ba1c2c37b11162ef44e586d316b10dae1b5882486b30af4556884f267d0cce0888d3725d63b820efd28d011a099a0dbc08d178d062e20f81671ac105e60de839c829b11d43b941478552503a047ca9914ce0cec4cf8e4d0cfe18945678147248e0564047868911f60c4c5428b05041a305c1358179029a0b041ac87f30fea20f43e882a3262a091c5d9936f0a3a312a0a6d20d1896053462383a701be550c3e887a4811f051c9238a6706760b3c9c983972a3a095c0fb818b030e4c6404781b6828f19fc54c8e4d159e267c0a38a67070a23ec5428c1729da077c58241479532299c19d87250d92267c0a394a9059e1b741999247048e143c567467f92ce5542287c73b11f6312c33f87d5188d051e4cf83a71c9a1b244b38a6706761cbc34488bd0a1e0d0c3128743182e09ac1c292470db6313497987f50fe21f4442e81470cfe091c9b78c4a917b31446518bc925c230b2397ca8515424b8453c468995520564534408f8676299c04782ef022b097c198408f94ce0cec45e95b30d12011c36580ff011e04545dd802e8d131cbc3448e4c959f23ec628468994ce0cec7a482eb11f6483454285370d111cbe19d88bd1532299cafc872f159e088457085b70a860a12570d3252b163dec6404acfabf21c8c2db932506a11cbe07f810117761cba561c43105de095a560c24505de4c5a55ec43105d2095a55bc39512492a6615c88bc91f723ec1a19365057a30d247dc8fb057a2ae247dca9911f529861cd8e4091e323c46b6894294a30aeca08436f8a760dba500cc67180e0cf455e49d794023b2a4c8c9d713de0cf44c84a01a20233f488449fd918a4ae24fdc42b09fe099a478c8f113f917762ee8b0092cb18f44b249b795c23f4a4cec99d1dda3a442698ee4933b133c5004439a07e10e48234997a6de12bc9aa927c92fb4e6429c911a92ef09a414b496f85ee004249fc301097e0da650283689087210ca63492396de31045ca48f58a46170a1b4c25f05d20c0486b83c126e20da42ac91bd2b723ff21b4d37121ae00e40fd8369210923be258829c91db4c2400848e98baa0da22a8c551096123565a3890d1a2634e46a648d384be0cca449c74b11262de245cd44905ce34d2459cad30a4633a2089c04f0842050c70b81130a6921c695c826690cb385c98d8d0290c7059c68e469fa4b61a7a430c1b323f1215eab38d211cbd20e67018b6300d120de7ae84612241208e1a68cbc8fdf0cf457a475b800a0902333d4e504cd07f62ec81fd0b5a199a205c40b19c91d3615c9410855b0ab44db461f8c3e3dda37ac10b0eb51bb633d86e78b8e192432685a28c8f4fd433d86470a091b5e0ed8b188da3012c06646c58952121423d922326051a26689902f02d6413231cc315078a2ecc23b8ef48c5327c438c88348adf27c49f188348a67007413f86388a5f0364025895c8a57001c05944fd999e3f4a241cde70a690ece0499582838307047e4404380863e721c3c53509fa240c4be80d886ff4fd429a8e030da10d6e5798eea844b0e5c5fa42118932055a107c5332235079e33a866882af28643b98c6b17a612a40f3815702b249d49668c3b0a5e332a0abc1e702ae2f4c2548ac318d6085c6748c7f0ffa1f341078c3b2a86332a107c58d1c1d079e0ab84a9158631ac10b8b3903ce33a463f880510a208448f341e798d612a459c838902ae2f4c36d858b269e27743fe87cd1996550c2418c3b1926) (q (ReplayFast.packedGroup 6 0x3440b28ec11d5e18e477840d19f623ef47f583c51fc50216122824305d20c0417f800501da07ec0428c4501a219a2042c30105fe0ba40428d2281a30f8ca0a8cad0aa23b348858f8f0c16440a042c1fb01da32b429a84e51eba4494767932d22090086132825f004203fc11780490756040418082e90dba4b940688093048a3152010d59105d20452002c265000a56448fe82ff06020ba4042810304420e740108365143e0cc2010c005010a040c110839d05d20c0417f91fd004209941bd823704be066c57c8f2704d21be438e855707f604940728129092e3ecc7fe82cb1f7d0216174830105fe0014010826506f6038c0708431066e04140cd8af9010a0e744ec8269024b0d3c11b86f90e3a05a4072d30314ae186c6c84085800a0394180802103363114285826515f2257cac882ff05d247f407080e30862049424d8245066e0af41bd822f072a153c5638567010a053c2328d3b0c4224ec39c812d2c5e169494788491842210c638413ba51e295a096c12d251e121460d412d857a4a3c23d8485140207a45e14085800a039418080210336564417f82e923fa03840718431024a2b1c2a7839501a6099419b808508e2181414740858ace04b40428f7a825b0af41918ab3169e19442aa833d17b62ee40f48bfa800b0ba407f804900420af41178005069e0e7406283ab025a0c8c5bf8005069e0e74062812d0202074402480ff045e0eac010849d0b1e0c0413286c30a160c8c34c825f05fe06e42b0813b0d9a02ec0c980ed06f6125449f84970e7e0f0486b8797116e29aa096c2bd159208bc0108301009203fc08082ff000a0d3c1ce81d10372158405d81630f2e1e8c14d826b1ca63eec75c812d02ca3e8a0b1c561009203fc11783ab018a064c17f802104ca03b450281b314ce1a641b4413b817603140508b5b02761e5c50281b3154904ee15e87a3117e1f12002c0ff0092008415e837b046e08bc00280c5072a0eac09d8c31091e310a09dc0c5031e028409d833d02c62d220c7c2bd1842123c60c4163842e04f63a092dc8277028415e8a7f14ee290439e8fee800b0c04050802104ca0af41bd8237073a058c0fb818f000a095c18a872b1e4e04f43648af90276258439e82990f92223c40186f71b2215d4547431581420dec11b826926060a4c18a87c9145a200caa78c7e862b09a405082930f92200c6c882b914b21f3c5444257857a2a545ad8ad3147a29d46cc833f0ffe2b543e38af929e60a4a002c163000a063e0fb804904ca08bc49a92e51e4e1c94469400582c60bfc18080210e3a03b45f78497097e05a400281050252139c7fe8e9911d23f920b4c497097e05a40b281310629058e1ce82ff00920c04050802104ca0dec11b822f0d9605dc0c79051095a095c0b189b902d33ff474c8fbf083a0b2c12f8fb282c7058c0b487ef162505a609885da82c7059411b816302d204a409884bf062b3b0c7868f112c0a1754856416995d63b0c18a825f1d61058e0b481630e82008c96e8618895b0af42568a9115a628e428d8acc895b04f42568a95147a1d2c51b8586895b1cf414c87c9111e200c2568a2d2b0a2a3a256c73d2a9e0ed209ec619149e290c28d8a5480430994010813d060215846b984ad224d15862f280c527d912b6010825f095a0ba417f830101da44942a8cfc91d9e348c886803508422e6c88244ad804204f417f8fc905d22fa4062839d069e4494076906b1d9e432c20e803500b6158209ed5910602097c17f82e905723f2425695f90a9e0e741a791271eba41ac76790cb221a00ec114805b021658141de813c8a9f08841ca8824895b008402882e905fe0c048fe9591045e12b41ce8221158e0d74092814f01b6113c691941507f6097c210864e895b008402885e505d20bfc12f830123fa08bc78e83790e4a1c9c2ff86271a45008601081fba61a097c0fd90fa804303fc076810105720bfc12f802121f6449483595e51d9d00867e4830113be29746a181d10e42153c2a885c70e321cac4ec802109591dde986843521f51cee2428b508e3b133c30c44f183360cec8fe9591057a081c64586f909e21c7423d838f099d1c761c588a68df328045ad84cf0d8b1b1415e848502ae22cc95646c5857a121463b44f1833647f4ac8820701a60af42788c5f0af2155c8ac8a57057a0cec62f8c8b07f608bc23d825f048a090c26781311fa60c1417786c312be4334839842107c616ec43244f1a2b21b1412f84f08d8b47f4ac882072a9e1d041da87ff10ea456419d819b19161a642ab83fb01da3b74000877704be219c83a93030fda169c26785810df113c62ab83fb01da0cf476e8f6720ea00cc39d44cf934e12145008b0914662ff4596419b857a0eb419d9591057a066c12f833126de205c04782ef05d24e6429c844510b6453a19bc25f02aa10c20cdc0d30676564411781090572097c1229123066e0cc49b788170b7e1c7417782e905e22f8c222888b11924d5c89a8cdf084242fa084c2bd0d89034e15e825f0212034c36291fd2b22081c30c82bd09520f2419d8daf0f4a0cec21684270a62322c28583e516b6479c4268855107a201c6c88a4316ea2d2c5aa84f08213097c0848411081e3a0c22f83c905fe0c04174819a821309941e49591099e04246d790b1011d04261e48265099e042427a83011e0504261e4842d0a16) (ReplayFast.packedGroup 6 0x63e0b181d1038a072c0dc81930a3a052c4b381690e8219cc1c583b1100221f46c4932f0c6e256415e8fa9031e099c8908fc921f61e2c0f0804b10fe02fc20a8d37005e06b408285791961063e7d4816303a206e428e814b12ce05a43a0867307160ec4400887d265e0af431b834704c60bdc68f87b10eba063c94b91b7035a158c29d887f192a45c20d6c56d0b422fc405a8c9e831f058c0e882bd0296087c15d83950a3a259c0b487410ce60e2c1d888010fc61ff4997907f009621fc1998601212e18dc9a286070b4e17b42f5939d27922f620b1c51d0296259c0b487410ce60e2c1d887ff0f8e0aec15e8637031e098c0d6826902c60284067928d23ea4f8c6c18293089e00c41a78a811f52485c3d787d703620bdc17088dd252e3eac8318dc7210106c631b87f722b1058e0b482bb035a57e4134818f04c614740a589670e8219cc1c583b10ffe1f1c40288510c6e06c414981630a3a19cc0a5896702d21d041c583b1100a214415d81ad2bf206c40c782f5238a098c31b81e90a761f720f4c51d192906c615e84ed141211cc2b381e9014e06c20f4c9830a5a084a0d6c18f04c60af40a5821f0a3a259c0b487410ce60e2c1d888050f42214499786eb0c6e07a47a48d4d1a2623cc17b82f5035a4d148e28d5c83d3063c13182bd0296087c28e896702d21d04339838b076220143d08851265e1bac31b80a1035a456480b8c251a0e40b20d6cfb91d561acc36a8177035a06c61628212831f14740a5896702d21d04339838b076220043f186eb057a25f41338247031e41347db80a1073a52d4437936511fe146c340831f14a627da0c7c67304ce14740a5896712fa0af411181690e820e2c1d888010fc61bac8778247073a0d9ca5a8cf904124d9490988fe82e714ec969416982d214740a58967057a4b34402885126ca21bc1ee81f482d3298432f41639a9600dc3f3414b857a0fca096c00d04cd04a62899244822f04a408a81571542148c88d811711ea15e41618ca48253055c5508523025a2c740948c4e825b055c0ac8ca50af22a842918117022a313c9a5928f0702137c6154129a55a12a208bc67f022a2a849019568822b045c58e833b189e4b344028851022a055c1cd8aa116fa329208bc33b02ae15ec47a8aa0822b045c6528aa10676055c0948675022904a6550821902ae148c08b8ca504ca0cec651853b0e8a313c47a92cd19b20e942b3856910022c7464c8711193a25ac6c58bf3094e22e208bcaa10676055c29185790b850456388856711e903969b08399065a1c42042c08501a2099a069c2911ed90346042959123fa081c15e80ed01a6352c07283fb057200441a689d305fa0b9c08a811729c20dd439280d108c60c840b98f6e81a33d2419c83d501a1045e1ef902c822b2b2c37940e581a6352cac891fd040e0af44e9841d00220bf417388cf1fa62ae4588939081c70af498181311cfd034eac891fd040e186404280ed00220bf406991c525a208ec3db8775203603947d980e31d3103960cf8ca71d0a038e02d841d00ed034e8ac8fd3194e3b74816841d08490216069874d068e034ca7280d30e9a47f407282b9022a1084ac88207010a1784036894d09fe0be4071853c822b56448fe8207057a10b43f882cf022a0ce42549303036239fa08aca6f088d039606994e52b2247f410380d30bfa1d344608e05111645641a48699062601b407683fb1a2a311481682f3238a17e412087b70f6a1dd43f48001068a3b12069d1fd04c6034cac8820701ca0af41d68f550952186439d93031cfe224c0a592c881cb56448fe820704c60394213842b010a142c1fd80d3057a03b464586af0d6a045437c871d022e456481682b9024a3d246a58383110e150c7e94125857a12a439d9303067a11ea08bc38f071a11ea08acf550c3239fc66c847a81cb034c131959123fa081c15e80ed14924e44ad785571641034e131959123fa081c15e80d314924e440728115071256ba08ac0ed21fe334c04740e5857a4e441a48e05118256bc160877915fa334c2e48b4281a70fec13180d32b2247f410380ed084e10ac3f882cf0656021417991c501ca1a64645888b22b243fc8168fd328da221c76940e5ab2247f410380850fe24a64071c2d123fa036467182f300162ed436d8d0b0dae158c537844107ae00ba069c26301c6034c0728677140a023c3fd40e58bce038eac891fd040e178404285e10021034eac891fd040e109c2f08011004103468fe84b30cf638940058bb508e502162be83108043109c1ec83d51062045a002c2b9010a099402483010042001415e822f00160e5c1cd824527c6038c1d687d9010a0bfc117800506020124005839b048a0ae41cb93e30042040407f82e901a235cc12f80d3017a11ac94a94151bca014c7e5802f0c421c8431140d3800a0084042830105fe0e5c1cd824527da0346117804904ca002c12282b927c6038c15e80d1085a109c29a832f09e6034c6448b5c81c72be433491872509034e216937104be14c4197877681a3099441184f506dd021612f8265000a0ba418082ff06f6090c12280850336034c34c8c450e9e3bbc33494fb0d0a03440718eeb083a435a071cee91fba435483e81650d3903462b3850b0d321bac0a783e3282a0c6465683fb095604ec06884970baa22dc33288730eba18244998d2881a3))) (q (ReplayFast.packedGroup 6 0x53c3a194150842040cac891fd04be43bcaae800b15be222c5de815306ea1c9439386e50bfe22020a9c2bd05de0bc47e491270262136407a8cf4801700143a1822f1916002c13586911f960814440837505aa14cc2184103858601ec071941508420144002814f0e8602f4235810305e2054c64593190ce20e1c1358509179e43bc102c2bd07bd054e16180e300f650540288005029e1d0c2108467020611ac1fd8069170a222c12f939f15762f7a081c2c300f6053c233846b00a200143a1802b13620a3c8908abb25ce054a077c3ef0291038e88d8313020601ec16180ef060a3f2402882f1000a064464592630e8601a41b980e302a72bdc877410381de01ec002959123fa081c87783151916498c0a940efa2360af4361820e80f70b0c08182050426064415c82bd00f6142c077856701ea56ba077c2bd0b96292203dc0ef2b22199c03d421382061fea102c1030ff60b0c08182050322084c11a80bd009603bc98489030a220d8c365421380964c240d3830c8207081415c82c30206012c08080ff042606441ea860d238e11ac23395b304ce069c18f853104660c3435786b504b60a7c92691132222448437e8aba84b756cc1868267057a007c12d912128921f0421f8675157508ce13395b316d60bb4151866906c61e2a109c10302020b0c02582b90426446c66f842b07da0fbcad9826704ba27ec46283290f7a07ca109c0ed05be108413581a709ca3f247679105006a0d5c892410387f6081415c82c3057a56448fe8213058a4134afc8e4304ce0cac21085351bd60cbc0a38cf90206088411985cb0ac61a0c4eb423384660e5c0fe85970c8a55f4371432f8d2a4e2c2ce85630e0a1d52195c213062b446c189c2bd041f083c94942c584260b0c07682c48427564410282b90586099c109842128221b0c17695ce840b0b0c1898191062a02141ea83d701b20ae406280bd08d6069c7e4831f01c63edc96f8719124e16fc44d82050c890c7e133842b12f2504218ac2c30626021492b82bd12da19a44d88afc86270c4c29d887906270ae416182670626040407f8315223610aca0f8cdf28223edc0ae831b9196209218ac31301fe040406c82b905be108406280bd04d633547288fc901c63edc41288cb14e20c1a189c0ed1eaa0b16a0f90251d9e449488d93f708424412161d30d0586097c87d930708690b0e87d8ecf224a128c40987b9058e4092071c0e30c310a8e306886d005d0a3e15e84a9090a2e72136c2bd195509ae464853884af0af44ee87fd0f9a12146f98a5e841f12148d38523243503be077820e84730c1c5eb839c84534ef490b421381da44947679025216a441200cc239042656344188019002a053c16f85e107b64b2c2c98d7904521abc35a85310d72245c6c3844919722cbc6c78c2e847308a435c8b8d28f908a610985e10cf6192470193f5106200542248d7484330c8c2f082190cf6084c2cd92a51c061dcc4188015029e0b7c9658229214e0dec1438d8f124508a610c82130b3620c400c82df07b64b2c17b81c903f9086635c819084270b7c965821903b60bdc10942199656053c16f83db20aa46dc8c58f8d093e3c22109d2cb05be076c1768d41158e20c400c801307b607f435a95cf029e281c664932f11cd07f62f093f51c06120a0fdc8371ff2059478441f583ea0af4248897a83eb123c51c41e9a05a45640598f6280cf019c21541ad82d235aa08bc0b5022d05ae0728ae281670fec01e80a10bb23b7407b816b035a505ca7193f70f6e1ed4003913f0f0221a40598421089e118422a915122aa45140b380db1fa64524965915b0d4212e40fe416b9dba05ac3b787b11b3505ae0508edd01ee0fec01e800100ee016c02e86f3227e098c21090ef02d645420d8c03701ee14ac47541ad8bb2365ca4f8e7c831f45542d0915082fb0c6c82d416982fa05a43a882bd019e3b84235818f265e22c450280b4831f05a415e817d019e11ac7708ff51c1205f40b482bd019e162c720846b1fea1d44977842d057a3b8491d948501d6033c23585e718da044429a8223276632ec494814b126208220bec169057a16440e882bb02fa063c4b981ad05be42ca0d6c16903a2063c5f3842c831f05a42c8835082fb19b46be4173806a062a0b4c2bd02223fd41f58d4682c737f4517414b817e088c3de40b5801a02d206ec5d92059035e15082a301ae03742f59456816b147433980b502e6052c13182bb016a058c339851d12ce18dc1ca82f505ee47140b48d4d1a2623cc2d7934500b608a494b8d610c6a05444e687131d3e0854136826b01ae217c616892d0ca505a615e95f905060a042db801511864794238414b816a058c33982bb0a3a259c1d38f55072a0a0c14083510b6e0f8446f40b582c605a40a5867307164cbc15d851d12ce02d48ac817d04ce3b147db901d1b3657e49f187af21ce53b43ac8d1715d905f60b4814b0ce60e2c05a91590142058c28e89670e820ec43ff87c704c602347e989770c6e405c6128035252e40b205ac1630ce60aec0b4851d12ce0e540e593e3035a05f40c78239006e01047e480b51d1505f60b48673014214740a589670e820e2c96d83b0816b14740a589670e820e2c1d8880110fa1e5415d82bd0c6e0d1c0d880b504d6240205acbc9176e14b40be8a930c6a02d20d8ca5b04d629e20d6c44f06a1) (q (ReplayFast.packedGroup 6 0x38e476800481c30d1c00240d1978e002a060c10d21b5022e216808a8177142c206842d00f5023e0cc8abb0b2e043a045ce1300f502164b780048047008c002407b800a0af408a800506760af455c95af042e1d2cade880510a212141a882bd00f62bf40108b17010a09bc94e875e810b0d4415e807b15fa56bc55c8319190e3594641407b857a2ae45be875e804709940684021800a03142c8960119423f84008400b800a09944b780d0800b008400580050916045a010c48f001500160118005004256cc005844f057a557c537808b04be021403d877c810b02ec042408b857a002c22780052abe1d14a3e928b042e30bc01182370faa118a011c00b089e008c00282bd251630bca3e84632abe542c5ae40238042002c227802303650216029814880f7002c22782bd0a5a51f2011c2210572008405d80c12b66099c07f85fd00da24f459840058042002c22781b30046088406080bb0572001413380ff282220ec11840058046088401080bb0016113c0d9814f085a0014224923f0b7e093a002c00b089e053c2168531000a008401181b3057a23646a98159251630bc95c848f0ab5008e01095b30016113c15e94592a32008c0028049005e024c0a7832111b1008e005844f004206cc15c8267282217f4a8c8e052a2e3c5c33b93ed1a2a10b2010d5b32b22008400a802506ba08840428005011e01ec0458022811f0214002808e810b56cc0108015004a0d741108084804300843fa80858016113c15e83211b6a053c0424021800a008403d808f8572002c2278a6f140630ba03dc00505725644133808f2b9e5044215807b01c2264c071407b800a099c15c9591011e573ca08842b00f60efc002800b089e006448d408f811e0bb4361408f80f614c4257808f01c60bb433440e3a3fa38c4005844f057a2cac0fd947c81c347f4718800b106e0014227868b0d5e4a545958963021e0492047c00504ce0ae4047874f0d0e276c3838c3d04ba1a1400f91f0811f002c22782bd0b3600642c98af91ad230bca3e91f31b1d01ee00295910016113c9558f7b146210b4213868b13b614c48488c5c80430bac00280232b22002c22795cf00f629bc010407bab22001401195cf241a0ae42db828500160af466f8535205e2b22011c2b923fa5644005844f04ce3dfc02788150b6a09743cc931a8043002c22792cf264d002ead9800b057a008c1d6807b0016008c047869505720084002853513f5023e15e8b1e80f701ec49a82b900460084002800b057a342c19a82d105d60b3c48780e104420e7470d890b08ea11ccafc808f082a110c08491231b1e0f5455c408f857201ec6858935066a0b444878021059e0384110839d1c36242c23995f905d6008c002800b057a21b40478a4907ea2d1a070c07b1a1624d419a82d100420bac011800500160a8c04783f502c5008e070807b004200141bd800b01c60ae41338f7f282204941ea842b0a16048408180a101fe2f1c39a8101240a08cc48d8675073a1be4267813b0d920de40bb80228277038c03d81210042001415c826702062f1c0708f7f07aa03fc08092050466246c33a9411199a10ac14f82391576002c37c865b2a9e142c1bd92548207048408180e301c2008400282b904ce5044666842b00f63dfc1eb83d5057a47f4239813b1c86051c6f583971136165ca8a8962827756cc09d839d1c3619d49428af90c4104ee1cb95e70b2d048608180e301c2008400282b904ce5044215850b00f63dfc1eb800b2b6604941bd8221018a471c1ae847319f204fc2b38d8f0275040e07180e10042001415c807b1efe0f5c1ea95b308ce0f8cac891fd020608843cc85b28207038c0708021000a0ae47bf807b08ce57e4005812504ce50441eb83d507c647f4123837b01da040c8e28d8f11aa095c52b410386060bac57c86691c75038e07085570015038603d8021000a1a2c1a58d0b231224d412c95cf01c6088406291c723fa038416882eb05da075415186c30a1a2afa071c07b069624d4010808b918238141ce407b820606441a8802100f610b40028f8b04ce10cc213407b80420014005849d03224aac1a8402180420144005807b06462d3c0ac8ab3057a4a2c5fe877280f7002c01080d900a201ec22280c1017625e4537407b8442050409f835d0176022a028c74302820482010c02100a201eca8e820501c5040e537800a80f7008402888a501c608141169489059e040c13f807b23f90146010800b057a322c1d6402180a20084071cedd0016456420e80e302a6096412f80850336030c05e8978833706441a881b3086610b20a9c68b1dba456406c800b231218f41338ad903220c8c1778ed081c70ae406c8a6f011e24d4071892523124dbc0aa826711924d5c0cd82451d1e02f436591672245038e15c80d904be021406180bd082a3b2427f88c880430144005855701c645641fd82b904be1d3404280211efe218476e80ed04be021481681a70fa1038e0058557057a0eb4133824309e2040407186ff032232ec47c40e380161be409284cf00a21604005826709e23b748ac8ad919210146005888b00a2038c081d33d1249014615e83211116014416780e3824a133c1c786c51401014644595970b2e014405e807b857203fc5e38945060e07dc0c38c3680a347f4239934706e1002e161807b000a179402880e30a16) (ReplayFast.packedGroup 6 0xb7c1ed814f000e006669791c504523cea003c019029e0b7c0038d4b185d001e0d08019029e157cac683db259603dc09080b30bb20a4444c93f7000e01347f241a18032053c2af83db05be3c344e99057231a03dc02e95568033145c0a7851100321c1c96582df07b614542898ffd034246da28ac51700321c1c9658f091d32118428a451381ee42d48c58cc508c2144a28bc14f0a224b2c16f91c507b634bc114cf731f1e3a146dc82288a2b1dcc00c82f707360784260451185be3cec75481218a2a5634210903d01ee20c40188663259640b409092d10a2241140418a870ef514569658fa700321c1c82a81a188c20684289c39b133104865ff8c2e81b71444230905501b6412c75480f725963e9c829816709760482288d6270cc63e0a1fac52507e911be0b482a2808718fc2378042864b0a8c16ec34d265e033c0e8808d05ba0c9417b804b161a1436199820727da1dcc2dc88ee85bb0d4406781d1011a10b417b850d0ee64ecc16e450d84ca40d41a883fb0c6e098c067808d08de41fc94b917c83fb3c348c68409236100160028b348017002c0fe450980161b020b5c00502d5052e002814a864f001419340e5800a0392065c005019513fe00289ce89eb00142b943b9800a0ee2278c0050d110d06002834089df001428a44ed800a343a274c00b1581139e002899089c3001447844df800a13ba199c0050665133e0028540898300145d641df800a077a25fc00b0f0d01f6002807c8973002c36c43b3800a0eca256c0050da1129e0029210894700142e2449f800a49621bfc00b06fd0ea600283a8893700144a74497800a13820c6c00b031912560058a6c823f001408f4491800a18ba245c0050c8507ce00581f2890700142fb447b800a360a231c00524d5112e0028bca888f00146374445800a1da2220c005167d0f1e00283c6887f002c3cf4435800a31ca219c00517ed10c60028e56884b001491d4065800a019220bc00b12410cb6002832c882b00145e64407800a101a1fec0051a4d0fd6005870e87e7001427443ed800a34021f5c00514350256002809487c30014355430f80160c3a1efc00b12b90f7600591d8878b00141f943c1800a231a1d8c00518650eb600292688757001457143a7801621aa1d2c005243900b6002802c87330014a984387800a1c521c1c0050e2d0de6002870886e7002c4b44371800a48b210ec00504390dbe002857686d300144d24367800a2e5a1b2c00513190d7600289a086af00145e8434b801634da1a4c00b262d0d1600592bc867f001490542b3800a0aca19ac0050a2d0cbe0028f06865700144c34329800a31b2190c00b1a7d0c7e0028be48633002c78e4315800a15c2189c00515b50bae00283fc815f001405742c5800a3b82161c00514290afe00285b0857b001496242b9800a3782151c005140d0a7e002899a851f001450c4285800a2cca138c00b247109be00289f484db00146bd426b800a274212ec0052b05096e002950284b3002c3474257800a288a127c005128508e60028a9c846b00146024233800a1eb2117c0050f0908b60058270844700146f14221800a21ea10bc0051391084e0059362841f002c36f420d801624f2103c00528bd0816005893883f7002c1f541d5800a25fa0d4c0052a5d069e0058414833700147384199800a27ca0c8c0051425061e0029378830b0014946416380161b3a0a9c00b1211052600291f4828f002c48241418016240a066c0050199032600280c8819f0014067413b800a0afa092c005044504860028988805f002c0174115800a26ca088c0051375042600289aa820700144d441018016174207fc005138903be00289be81db00144de40e3800a283a070c00513c9036600289ac81a3001450540c5800a279a061c00513d502f600289fe817700144da408b800a2652042c005144901ee0028a2680a700144c04051800a278a011c005135d00860028a20802300144f4400b822200160028021089e4d72002c08500460014010844f0175001604280d9000a008c0088021089e002c33181b3011603bc29a4021800a01440108b2300a20084002800b00a60314045801100f6002c0028fe10d624284222407b801600149388fe105ee1112029c05126b900869ae8c950a7601ec002800b2aa61434010904f00210146029800b000a25bc0284053800a0d3402940bb800a004433186b90115014e558877306460fec0058221000a0cec15e80ed2abe4a2c02983a5259a09b440080f50f2a1f8c43e85670ad215746608bfb030a057436581d880a7001419d82bd25164b34400887d2abe2ac4008865b12ae0d1c2428bf88017014c00280110016028419d82bd0cc6022c35c80bb08c651f4aaf844b041a0f742bd81a880a7001400882f701a2038400580ff0202001400882630186099435c80d9017a113c29a80b91976014c365890f030e081412440c3800a004435c80d90016099405e80c308d61784984841705ce0dfc29a8e5100a655ec98c818d0a110386002834d000a004404585e1001611ac13180ff0202036405e80c301c6038472880530d1a191c0c69319247103860058005011635cc23580e100220b9c15c80ff020209942278cdf02061bacabd8b1b22a23fcc8d69193233a43740d184c10b11040e002801101161784132867b1c061b9c314888b0a31))))) (q (q (q (ReplayFast.packedGroup 6 0xaec78680370432077c2188ffd08f646dc8ac805f05ce17748de88590a7a469210cc0bd00460aec0758f0d006e01dc8db844f218a022410c915905160d1c11d87af0f8647ac13b843d069e34f429f93f12349086686280b5004602f47868263212e01dc8db932f08ce012c1998169089e0bd40cd8ffd1d56064c05f81c504320fec410918d164a46c4139c4cd24b9086605a80bd00ee46dc0258637022e40a4007896d005e17748de810509b209ca075c60f0c2a50e205ec077004611cc7c780830046113c15d95f91e1a03dc25090c48107003482b4077816a008c006846508d6113c7c79057232e3c3407b80770106274c48e89490ba64c947fe4083816a008c7868263212e016c2358f8f08ca465c04183bd001a415c11393bd05ea0bdc7fe91bd123e1ebc17087570216437a03bc0b5004611948cb8f0d08d63e3c305918d04c6425c02d8083077a003482b822701ee4ef422783fb07ae108415a80772362064c3b687710eae1dfc08289190286274c7fe82e1017a437a05ac0b501d6415c0fed17d0046113c095d3311e1902ee1329056816b09947c7917d150207f2011cc2f016a008c192915901d602ec025822306a902ee8be802301d6033c05a808d064a04ac15d8ffd22b20fec82b828b13c243148de82e700bd008e095802301760fec05a8265150245f410c8fa91e71086605a81fd84c6425c3c68f0c804730bc05a8265004604a44e982bb03fa01fc72441fd816a09940fe8e831e7204ac09491f31ef20aec4e980bb0046362417090df08120f7410c84211f223dc467582030f5d0f7605a8e8304c63d0c02d812923e63de41de8f3913a60f748d84409a6c2077414143dd825600dc11383fb016a02f417a8f22867f03dc15ac0330ddd07f605a826504c604ac09491f30176008c0c983fb20ae465c84b8f0d006e020c02d80f70ddd02f60b386f48047008c05dcf8f08aa465c8f981290175008e05e80231f1e03be07b8f0c817b26645238051016a099415d833b1a9a241c13483af0ffa1ffc3e687c7056a03bc98a80bc82573c3431b81170256106c8d8412b8c6e045c8148f0d0c6e045c1ed833e816b18dc0958117016a07f47868f8f05be0cfe208917c83fb02d431b812b022e3e3c8d89301081902d631b812b022e04b478680b5236210240c8d4e5231902d605a95d50c6e04ac08b83db205104ae05a812b067e04b2095c12b025a02d40b4831503fa0b7c15d851b129a44949a18d9f03210cfe7c7800d185e11545cf9196825702d4b0883dd025602d421681fd14220aec95c806519760cfc1b78aef09790f7605a80cf2c2104a60068d4c816b157c05a812903c210b4213872f068244920fec6370366045c0fe86370366045c16f8a04874b18dc1d29085252e40fc752889f1e690e96a25885f10ce1d643dc93dd243e485c74e41a18c6e3d244798d4d121a0bdc90f934523d1013619d850b043a13c4132819315024ecc0d08f492b7e0bd417b82e10a1201342d741a1abf2323c2388d6900a213fc057856b0d0206849f9439785fa0c1418181e50275094e701828283cb099c15182531546122c0d5cbc7017e0f7204bc097094d05be3498fc88253078409540519bba0142088c08b090e2c2205dc44f185d02a630c85832a9e0cec0988397095204441d283af11a2200440287950f4204a4a5b81ab090602a40f28675017605bcaa291e0874b04242408b708223186419d811129ce2dea088c6190b06553c19d811128ee52da088c619067602a4a738110872f18dc22784470c3204c42c1833b0e96148c9af40c59046014e285851d018a39fc265851d09520e6c1a681e70ace126402940c589960e6c285837b072e0314295856700a64a3c0614053843a132c1bd86750e9e123c3a4928f00a216940458053035e212c09880110f36570a062c4cb06f619d43a780c5251e1dcc0d78496872f0844265839b0a160dec2958567072e12641d24397814e0d3429884cb0736049409d839705fe1304a37826689831c2c152439789961d3c33a895f1c0a0e6c092839709820c341c38c9a898304ec121825f08661304792452b8cea34421e1d27f07850a260fb82888a370aec4574519ab2e2aba28bc1ef0e190e8e4068310814b00dc052435f87460d7a27cc4f90b39105e1bd8416841f083c4d142898d760a2228ac43720b1144e0198c748a2301744a341f38d2a07ca0dec1bd08e514262d784db02f90a16117828488bf187411643a5a51e2c3a1b5caa302750d8e88f86a923721a948d5432f830e0d0c195431b8c661422114d5f90da507e63248af882ef1924372810082bb109c0fc842d14a2057490688e10a1604940bb822902ba0aec006904d012a0c6a114c4cf09be0d9c2208a292a2218620bbc12500da03ac15d822102ee0dac1b18fb7099e0d9c2208a290b9a18620fcc3fb025610b42138cbb0a162844095932f057608a40fc84a700ca025c2b283a48453003454082bb02564cbc11488471ad20e9419782571e3207043b943a59aa611c43d38593074a2a9c7654229832608a4993904d174e30bc1b38d5501ee4ec423a8cb7114108a61978a971a9e3edc22084b501e9046631b8d131a9a046447941a181ea315a0a7d1c50fba3c1407b807d106a46c417b9345139a424a090c1bd041253642cb40c19dd6117c742404da482042c0604007a596) (ReplayFast.packedGroup 6 0x410468d81e3139a0a84076403d808e001415d8077007a017c28e8067072a020c22084f51a260afc1418e031e2219742774083807a0014023807700be1474033839506f60aec01180831a260a0c14085b7002a20549788e030ace073c788928f1d32134c35083ea8107133c10f84df23aa0ed4312836680cf0f246a584cf185e110410f84df23aa0f541b3865d0a4215e407a84e30676049c853405f807a01dc0238d890576012c03394e90446559c23593e301220e540d3805f07520b54767802f04c606dc585815b0a6a337c7824067807a001499780671dba405c9bf84cf0882140c1c084870205019e023851d00ee2c3401e932f03a24bac00281b90a2a012c0508d890576008c041833b05ba0bdc05f93450112035421280670a160264784822f143a03f43a38cec81330afc1f5874701fa0a12044c2e103a207140c98a9702821f6c66f853516823a547538cff1d7d020e0e8804b1d9e020c16f80af0ad6198c1b14083817e069c1d4403d80ee011c002932f05761474041809907ae0f5401e80890136344c80b95a5161a0ca423582350a2a158c755908909623b3c5a082008113133c220861915ce0e34044403d80ee001423d803d1dba352c26788a7088100f6023807705764cbc00283fb013211ecafc84730b2e0f5428e80230d760e741b0821b069e3b0c9a28ea9004618dc054803d04824a5c3d88eb10eba27f4a258ef281533a1c32080a910ce169c0a886a31cee098c76740a98fbe1ee43ad82cc8133033c6178d131a9657e435d80a88107001499782bb0c76020c0678c2f1a2657e496b809901534be455d85991e11020e31d8047000a1474aa7807707aa2a2c041809b099e137c22083670c322b9c6c8880510a2223204dcd13202e2c34235839d05ae02f2041c63b15160aecafc950d29d24b5c04c8473003a165c10d87e52582232203bc51d008e0fec01186371dd63aa402280770106026c0968eb11b7e113c61782dd202d026e0238eeb00ee020c21382bb04c651bca0880651d9e32ec1dc9017295206b2041cea907f60aecafc835b1f5101de754804707f603047d440478c6e045c8148047004618dc08b841d000a138476e8351081e4cbc15d94e5025a01dc1ce82e1064e4d9a03bc0bf018e06e40e284a711fa0822023c24f000a13841e28351004618dc08b841d08320aec68995f92b9611ca002cd890576008c31b81691fea07743168005022e107420184a3008e01dc486950d2c720054984822480ef18b41fb882f1a25011e0118637022e103c50295bf105e0fda002c04707f63fd40b48d89004618dc4c98a6103f605d41128d47268a0dec4c2856700ee098c17082f5238a00140be88f31a2616bc0a88635252e227c42f8f2b1e5a1f5c63c40058c32020c00280a907c22dcc5d283e716c901de0238077185d020e5c9805080ef3fd40fd8225130a36244c98169004641340be86a3015d011e28e80471b123fd41fd875103ba05a415d80230c6e29840fd8175024a08946a39345035e0dec287856700ee020c1eb83d506ca2a2c044904d0b5e098c17091c311e6344c3f0818b082a40bc272842103410226220941f251d020e3a88ff503f606bc0b48471257e0074012809b1976057a03bc34700ee22ac8e588772235011e6c48ff50ea207740b4833b02b20ea4a8e81fb130a351c0d78077008e4afc1698543077d01de1eb83d508ca12e2023cff523962a2a020d36f0751008e04180411f1e011c78690c50046113c07b84a0808f01047c780b5085e01dc011812d05763c340fe80b701124cbc023860b296646344fe84210a7a253205bc0230ea207f47868077057604b40208f8f016a36249978ff5008e182c0ee85fb25ae54341ea918d0202007416d89fc811307f47868077057604b40208f8f016a008c6c4860b231a17f4a08804707ae0f5421089fd257225340f994cf082e09fc2879158808f01dc0968f0d00823e3c05a860b0321010603b823702d2022405b8041086e04b4404883912c501060448329016e05a4011844f073a011c7fe804105da39bc075846b2c4645f444e91a481d7022405a842f004602f6997832708d901067fe804102d2022403b8b8d224a08dc011844f237a3c5c68f87b7102248248be846b236e13641004047a65e011a05bc08902d201dc05a9159016e4314145888b171a0d3c370925f0f861ebc11e85d30cf6177205bc07722b202240b482370046113c445847b030a0c1c167917d025a0aeca088a051f5102260b48e6700ee449405a8023089e02fc09682bb1e1a091c075821d016e456404490c527c60db45c682cf0751022601b8089051608ec3d787c323d6497c13a843b069e0d4c06f8df309d61f4c0b081ea816f01dc7868037004602d415d812d018e02fc0c9912503a2072c0dc81c5236e3ff43c58165005e04148fd81330b521e244168611234a047408f40b5816a45648cb8023089e02dc7c78467017902de31590c50516008c2278081016e06948db8465017b04ac8be40b58046113c8cb862b218a02d42338f8f01de128205ad1970046113c8be80b51ffa50347d484d709a2131426d91b7236246948de854d19ba281205ad17d232e18ac011844f016a04a49df854a816b11a41ac404782d2011c11a851480ef008c05a80bd08ce465c05d80b5004602f4131932f08ce01dc025833304ca)) (q (ReplayFast.packedGroup 6 0x143202fc17d0d4240ba02ec00d008e00042158501000a0aec092805d019e30bc2cd8b2b021e025439188250412171ca02405d824a00340238001085614041f7804d04c6336c19d842d000a0aec1ea83d700ba129c346818c80bb0494012814b082e22ec02e864b094a397c047405d841e12c2026c00d008e0004215842d000a362415d932b04ce25344fe92b9282214049a1804d07ae002c6078f16809b36249958061015d00fe04884ac8017195c29e8d930425000601f800b001a011c1fd8005265e362415d80230c6e00f4096824700ca0134540842728de3dfc4fe915319760574008821d059e0b440d6805d1b361edc3d887750eba169c30386a7068617ac00084eb01e64fa440287fd10a21f3415389c32082298a02ec72f142201741c2902c80bb019418f805d012602fcb13834080bb08c41e080c71f4a1dca026c03f05760034023800b025a019402683fb000a4cbc2108b0d0096006c16f833300ba02fc033805f2079019e0968065001a01a412b8ab480bf008c8c584b50c6e42e4145913f1ab6066c0e28fe5166217a423e405da65e00fc586804b00360ccc0068047084201340028abb2315013601f800b001a011c1fd8005004618dc1f2803d084e06cc1ea804d0bb20172026c44f00962c3401185ef07ca003402680bf00be217c3ac8d3080bf008c31b85a70c0e1a641bf9344809b2c340068023073211ec5e3807f208a080c40c876d201e1fac7cb403f801a00f4006804707f6008c31b804d0bb200fc02eca4d289500fe02e803f1ee50176011804d0bb20034023803f084e002c09683fb057618dc07b8e27220a221c7f2805d2bf224346cb941702121ec41a1854880bb013c8c28455123a0784486829108e60acc02e913e809b003401f804d207901760e7826d166d013615d800d008e0fec01f84271e7603dc0198005004618dc02e860b146a116c9a28771208a001c3bf95f9089e119480a905501024e34289822f08f23d242d781931a0900fe0068047084200fa005c00d008e0fec011863704c600f4026800b05ea0bdc8e2934500be273494b80f71e75017e011934520160fec01186371b361edc3d888110eba181ca258dcf210a23dc210907e8017002c006803d04c6011c01180dd07f618dc02f404d8016003401e8263008e0fec0118637009a037402fd07502a2219c3dc8d9b20590136006803d04c6011c1fd80230c6e0bd417b82dd268a113c0269001006a017c041900d0c0e3ea4033405f87f6054450b929710be40dc3ac8421161a10e2026c2dd089e003402382f700464d1417a82e10a3a002c01e83fb057618dc0268151142e217c43387590f72366c81a8421161a012c218805f15a2487a02fd0191f3e40e40858641006a08ac809404d85ba113c17b800d00464d1417a82e104c60fec31b804d0106512c8058d9b1f521ebc4168079084e017c29a408390ce1ee46cd900a80f310848424067a1021084301400b8a3a002c1bd82630676003402383fb000a4cbc15d86370022087403b80670a6a13c41c5838906d2060ca41837505ca0b5403c8427007e4ecc0218cbb012a233478c877280f3139413183fb001a108403c80910096006c0178b0b02b501e601191c50749019e0068005265e0aec03340778a060d1c243823300f9019e10e837b06760b9c70185a309e2140c243823280170dec0068047000a0aec01185d30bb24d1454086b905fa1084003867b207a0f5c373888b0a0611dc005837f208a024c0e4405f89ca0fec21084f3119a418c9e79078809b00d401b80331e523e546ad9002807f011c216803f0a3a14d201fc047085a08741fd8005265e0aec298803f0676017c23a84712bf2013427885971f720ce202fc03f0676011c21685310a1600441fd8005265e0aec02f804d868e013202fcb2b01e900fe023842d0a6232ec2138011000a0aec7bf812d02ba52a401f8c2f06820f1c5188f7b1b6a025c62e403f88ea11c404b817906720ee2008c04707f6001415d80230c6e09bc15e8441002210b42138067007e0ce423a84712bf2025cadf8dbf11e651bc3978cbb00be118c0904067808e0044213842d08820af4137803d07f6001415d80230c6e0afc28e8bc10a6a4ecc65d83ef0356010c033812d119a380c17b871914e636fc6124067808e0aec1f78425000a098ca08815d295205949f181ad09f9004628e804704de0afc1ea800509ea110401e83fb0576008c31b84ef0cba1d14033834f002201dc041934502fa0d8487083950222416c01b8d1f0f5e1edc3d887d70eea1d7430385ad059a0b24004852900f1020e1769343072a2f5c963948508e657e408740778dda1cc2008c005008e13d413782bf09de19741eb8441265e0aec586846b06662874008963f0e32380c8dd4011800a011c13782bf265e2c341eb846b06660284277874509ea19741bd83952a9e04440bd8011090e3182033c005008e13d413782bf09de19741eb8441265e362415d805f161a11ac9f18333143a58fc1ce819b017e07140d391bb209e0bdc3ce812c80bf001427a82bf09de197422082bb00ce017c1ce40679e92094c398405f800a011c27a82bf09de1974220803d07f64cbc15d802300be05f417b83031b1e2f0202fc37b09de0afc27a826f0c6e09a4afc828325e252cc7018567039e307c9a291c50a8a224444488510f9a) (q (ReplayFast.packedGroup 6 0x5740ab8fb682bb0c3c0adc6710079055e1d481e702ad054613380b5009606ac2f0808104aa2c341588aa30a1602fc106802f02a207bc8ff803d02ad054613380b50356142c297839b02ad04ce01a8133107e5092095c151178e072c095808082a305442858157817a03f40a9d28f01510546040842700962c3416f801b0cd202dc1338aa311920f544138bd504aa02d401e8655005e052c27b83a9224e05bc04a41478a2e192c04881470b6e0a1cab183c2829f02bc04141478a2e192c9fa85312892228c1e180251082226a08fc11f015105161a3936e82830a6c040413b812e161404d41399ef62bec124412d810a1c0437d809908ca04b42fa8426825b125430b8675084e38d4216400180020e5a095c00103c904a6000836a82430004108411f80020cba08ec00102d5046600084ec822f0004b1841118002055a084c001093d040e000849a81ff000425440fd80021242077c001091503b600085bc81d7000422240dd8002308a06dc0010869035e00083fc81ab00041f940c580020fb2061c001075902f600083aa816f00041c340b580020e0a058c00106f102be0008370815b00041ae40a980020d5a04fc0010655026e00082b881330004151409780020a7a04ac001051d023e000821681130004608408580020662041c001030d0206000813a80f700043aa40798002334203bc00118c501ae00080c280cf0004587406580020212030c00100f5017e0008af080bb00045a24057800231da026c00119ad011e0008c1280430004010403f80b632fa01ec1530c420402018c1470661008e78884d51e1100560c9832919e1004606295e0801b2cac975856a80171a8456240059d9e107c88d4001801a00440238001085610b41fd800505760874026833b04c6002c00a93570062008c01e803f19be18dc1a382f5029d00feab38ae5003a4b5a01ed32f1b1220d466f875310ae0a241ba4031857610ac9ab95f904d2098c19d83e5085a00349978d890e3253a40ef803f0b8e16acab3883908d6337c7158739053a0edc4e188010ffa20f43e69315068e331c97b8c00802b002c026800d008e0004215842d057600c40258015058a0494194823504420d1c78940318016013419d821d001a00440008005004640bc28e8cde8047133c3a083b71a920d9c4028851292d0056005804d067600340088047000210ac216803d000a4cbc15d8b0d0096023400a846b2966008c9bf8031096a352407a402385760034023800108560134005842d0096005405f84a707f6008c31b8a9700d62b941fc82f719be17a49a2860710ce1ee414640318ade13f4139963e802b4cbc18a8c2f05ba2b941068377066a15ba005c04d04c600340238001085610b401e8005265e3624011863707de002c28281f703de0054617803100ae017416e804b011a075c2258c2507be13f49a2817280bb4cbc006800500ae098c0008047085a00f41fd80230c6e23cc81780b103b2073c8e285af02ce062c08c83230bb2036c69740579d56033c0584031801a011c00a8c2f00023624005850503fe07bc0fb842d007a001499782bb2bf2159401f8031084616648d6805702ce0a947fc4057864607d40568f8c8063064c0068015185e00046c4800b0a0a07bc026821d002200c4134833b06f60b841d787ff0f8e0a5417a805c802b00046c4800b0a0a07bc0a2800d008e10ac1f7804d04c60cec10e8011074210b401e83fb000a4cbc15d844f07ae09c403f801504d257e40488473068a165c0c9803106f60b840e783af100a1ff43e6805d1e7603dc15a805700b607ac1509005200e151c07f405d801a4714131803d0002011c1fd80230c6e176402e80f7139a3ecc846909320ca12ec67f405d804600348e28263008e00041fd86370bb20bdc94b92170fba3cfc7a381391e2900c60268263001a0004023842d007a0fec002932f004618dc28e876500ee40b401b80b30fcd0056000800b1b120034023842d07ae09c41ea850503ee01341318cdb007a0fec002932f0046005420b8eab205a02cc018846b031d00c601b86371b0900560ff81ef03ee02fc04f83e303b1002e0068047000210ac1f7804d04c6336c19d821d085a00f41fd8005265e0aec280805d002a0f541eb800b0642083499d803100ce018423292330c96397c02f8507016213c202fc0230c6e017a030d32f001a011c000842d009a098c66d805d002a0aec215850100160f5419083ef07ae08340188067267611cc032809700c1019e1eb83d5161a02fc346923280cb00340238001085a01742158501002a002c1ea804d04c6336c1f783d7041a0aec997832100620c6400280b1096a07a428e807680c30134131800d007a000402383fb004618dc54b81b50a3a0bdc02fc14f283e05f4479898b0b5d00c6afc809500622a5c0de4031ac320dd401295ef0505005602e800d008e0004215850107de10b40028c2f0062171c2dc84a527da20542c9856b002a58e40874031801a011c15d82eb185e013419d821d00220004215842d007a0fec00280230c6e018400a80170062012c1ec81a90a3a12c433d8a8b015e4d1431d8e4b00be20043fe8269050208a43f187cd01ae2ca438994791ac10186617800d265e0aec0118815106216dc72f80af00c2017cafc80952c720094258834b18ba112c350873080c320c4586831f06de) (ReplayFast.packedGroup 6 0x2d40348058816b09940248001086600b47e48ecf006a003400d82b716160c0402cc9df00b101c6000820704460c54ab088d6806300040184059810a3b3c1fd829b000243ec83591250bae36f41e8400d84ca00b4006911b1d9e02f47e4400d84ca00b40248001001a005402c83a90d86578418d93fb00d210cc58582b680b300542f2804900024e8c1ff8a6512f2047a006c085085a0c0413280010bca0ba4006803d82aa2af413e8348805f0e3c02b400b81a640d2004c0011d323ff47d9800581020a6c2f8876080030014131825f0012000407240098016001400481cf005e34142cb402f8016001400082ff01aa030c17a80110751002604c8001001211ca005c001000a097c7a4400585520202000c081055e002c0008005019e2a5c1a88cbb28dd0016000800b0102095415480d7000a002401e8a9b005d00f6005800100122a6c04082a9001600141768e6f00020024a42846c805f0e7433c815a8017098c04082a904be02d47db90170132027c0b281ab09f9000612f801b0002002c04082a9018a27c2005c263000a198c025800504be002404080d7016a1c2c12a82a92612012c0cd85e100360f2c0ae8871038a02fc0b140018002001612f8263000a020406182a90016006c7db800d8d860ea2005c26304be00141888081055202dc06180b500122f1c18881bf047e07342cf802f1f6e115cb1f849d15f20032002c26304be002404080d7016a030c05b82550552002c0e581d1152e0c3408d83a30e36001400d802f061a18842f394cf117e1dca017c0c7017e00ba002c09f116a2fbc8938fc9224a446c00288328017356c005801b04be098c061803d07521cbc0958084807b3f2489390fb09b60252005c25f04c6030c004800b07620056216808480170ca4186800b09920a74025803d1a4a0cca005c6c304023b3c7e49127224a446c0b3800a8013097c04c810908ce043c0048fdf013204242338009023a2a04234936722fa3bac8bc9035182a508c44385111ac6133426c807122c245ac8b980152301002604c810908ce2a04234810f089e002402c84d7236e103cb0488130f7229f44974059813204242338a81021e010c2278d9d00b20f3a004c0990212119c540810f0086113c1e9800900b3043c04c810910261ee42338a810086485c7d34009813204242338a81089e043c02183d310261e4408e84690142503499c90571d5241546d18165080228ac4b8829901f603cc00480590f9604d40cb81ea823b098c8128263021e0264084846700864c347e48469224243ec26b844f079a2a0497f4109908e0424087c085021e0004423808104c610b4a37870b084e13ec2bf811d01260f0208ec0c307520352087c00101321194233884701aa0cec0be8f49021e020405a80c30e1635343518083002215fc3c1811c8233024c02480cc8213035419d80e59b1e027a06ac2632099031627e9017017b059c04f407d81fe126403e408d811a00b40e58308815b3104088409d80264dea048cbed0c7901fe6af805b0ecd01b62798a04807b14f4b11830c803f0ba41228155157a110c1a440179ffa46dc63d91968027005c0968012802f578c04c4013803e2c3401e80170bc6004c216403d81262c3410389150851005e196801700020e6c33c867116160354183401f802e547c7ff808f07363d2200bccf301ca49ba009c6710036109c33a808107fe004c176839b05ee1bf438182c505f213e2009c081003611b421383ff0026342428b8cf109e6005c00f832902460fe404e8b0b0231004e00d846d010225d401e8013003e01b446b403da632006c2368975018a0fec227867503560ea4047809503820bec39b4031858a558421940258de23c4200dc085011e0094210801a804b0b7c235804b04ca097c0188025012200f418080ad084201fc04740ad904e042201ec031015a0b7c1ea825f08420fec01e4031815a0b7c132846b04ba00c40ac9120807b119c227846b012202fc857803d012e023c1c7809a815b0b7c1ea825f084202f40568091017e047401ec46708d600ac98c85250ce217fc01e411d8276025205ec2df00960c040cd825f08d6020405e825b08661c9c4138f26817b0e6c05e40ad84ca097401682df04be08dc210846b0a160284585964100de30dc08e833702fe082c04080a9011e02f40ab951f0cea271c2928e4b0cb60adc3ff93f304d21f1c340829306fa02b2018c265005a0b7c235850b006203f4546809e8063097c132846b00960ba40188157224101fe09582df04be0fec227846b161a024405f8097012a026c1c78585215e0204048801d14ca1c9c4ec401b82560d34040812b084e06cc1ea807f0036012c13181510e3e10ccaf1812b084e006c0d983d500fe01ec0a8c26302a206cc21383d506e602a404f809517fa026a0a8c0810c6616ec6f288c880ff006c13186b900fe37a482782f707e901fe17386b9036e006c02580810a16028403f80bf02a209a415582f70cb6098c19d964100de083401783df23fe082c054808309660d1c3a393f3076e1a043ff80ad0f8e0df414b415184c60bdc585964101aa01bc32584be80ff2c34025826301020e6423d843305ee01fc040829b0a4a13f46129017082e016c01a91591806434c506923c82570204285812b04ce109c0d98aa304aa0ac4061804b161a4fec2f08151046a)))) (q (q (ReplayFast.packedGroup 6 0xb9c2278c6906b50036002800b00362a04040829b0002003481a907f22fa00dc007c39f1abd0036002800b00362a04000826701020a6c1fd800d001e02ec31a8d5f1bae1efc249881118c9003e1fd8fa901020a6c1fd80050002099c005801b001a2cf422e8451002e278422e828b07f6001400082670016006c0068a8106f6020414d8b690ec6124c2628635234a43148db8147237900361bd8001184a402c0ef8fb313c23ea484d844f14f60b9c634400b81020a6c1bd800d000a00046968d4b120e357c8ef885f0f7e1dd440d8d2f1e764ef44a88489001610847b9400d86f60014040829b00020fec05082911a96402c01980f71ba6241a002c081001a0994002800f00123b3c7ae803501ee08e2007c26500220102002c05301520014285856701e90016040800d001e159c285800506f6054a002c081001a026400e8265000207248f6801305e2008401d895f1b5e0adc002926f084211c2010c245048609940c1881729c202f446d82d50d3609e448883f1186d004e00e8081001a47b40e48245048602642c6801300020c2c08b802103da00bc60688851f4209e405e872708a610fc25f83f10b7500be0098081000200ec00f889b0cde1ba415b4021803a020400691ed0392090c04c800103a625040c0806f0076108400f8553113500761328081000200bc00e8021039e0bbc4b2803b0a6204fc10280051e2632da010c081001a003c017401d80420204006802f04ca003c0e790ee800b0204006801d002608dc002803a80430134017400580420012029c081001a003a017c2ff01d600d41328081001a00bc7a84049917e053201dc265000238541d44021843a028c07e809b027a02a200ec021013d00161228099001e163404080850a620014255801f000216ec83482b708be040400e861f0d3200ec04c800f0102021429890690486113c1fd819303860e9c02a804d1dba0cfc7b3401d810a0fec00e82ef231a012486c401d84ca014a002c0850a620264007858d04ca17042e392a50cde1a140fc8897000a0a1c00e89d507f209b4029c47f009b004c07e403b810202141fd829b007601348e687bf23be1dd442f805320021fb47fe4053821a1e4c77e404d80020134086908c807702141fd8193000200ec02680531d6101360008fb280770eec040808507f60a6c4a585f3239a018c8ef824d10be0fec0268933200200ec7ba404d9e1a00cc7c74005801e19bc3428081010a14c404c858d04ca07e444b85c70b82007c34c8243089e0fec0c98001056e235c8a180e7020a0b64226804d010a0fec00080051f663ac4842805382ca04ca002c08507f60014862918d1f1e492c8cb4005810a0fec2ea800500e90136000816c803f534c40e400f848a0264132808100260004239801f05fe0bbc01882050c3e14649378f4d0162003c15b401f9ffe099412280810002076c0f8801f072a49bc05882b729a60ea40a791268083010404f404980920b2c8c7404980024212009c0850132004c2c8846d003611ca020c02109320102023c2590bfd01060208021090e01da020c0210a6a142c000811117fa010419d936f01110106956808501ea121c2b48079012e02740264021810a142c020806b008e01941a180f5012a2ff49568569012e018404e8020808f04445fe805300c101062858041008e02545fe80490a6a0b0c0428001028a075407a8569090a025c04e80e2809302140298047012a2ff41614047890a0382020c0a90a164ab424280d0806b00d42858097012a3364054403580020cec1338081005e0204004833b0002091400882e9007a101a017c00d010a0fec14d800122b23b747b3803320ea01fc0068edd1ece00242658265000205940208406805b00042464009801a0024016802f008e00d40248060806b003401a806b0093029c7b34047805e019c02e8035815a027a017c02f00ce0e2c02e402f871200ba016c02d093208e2016c00922b20994000802d006a01060188fd2806b002476e91590486003404283fb000204941d4802d0d323f4c1828b3705561af42ea800520e900261228265010a0fec000837b05d2141c01e803513720124023869900820024090826a8013198400440478222027c0818057067a3104023405780ae019c3358b7c80930004122826505d200f41d440358002091413282e9007a0dec01a8111013e04c402f833d00cd00d601a80418932139a01ac499013e09ac6208131011500c60aa84e904fa2b0a016cedd001a02141fd829b000222a40b2807f20e9003ea6983a8801b012400780cf04ba0214006801b084e00c465d814a801f021400680b500b2071c0dd800f0092074401a801b04ca00b40ac804100e20fe4ab0858d0b8212ac034809501fa26da034c5b50b820034132800105e201a47d0869e816b02d401a800d04ca012405f4041800214c402040bf80360214000842708da081c111831500e203a46868d1526de0b8a05ec395164d02d61d980850026028411b809b015208743a09082806b00d405a8469023102d600682650036354c0168fc921f6021476783fb0536147c40591df224a00046af906a80b3006c2134035801a006c13280350e5a1c7c319863100b24ecc132802d03821dcc236809309860eca02cc22d0d7d00d6006801b010a09940168fc91d9e00d4024800114ca10cc066846d0026) (q (ReplayFast.packedGroup 6 0x1e043ba85d900520bf4027804b80960a44028c1b10087010c849404f9f123e4c3dd8f448053366c3db87750f1e176401b801118fa00a402582910e6500a67c48f4f10c63c9200ecd9b0f621d743da88690f6e1dd43d78759002e098c01482fd005e00740219094803b098c00b8d9b0f6e1dd402582fd00aa069407b801c809741d4021c05b00671074a94402f8bb200dc7b38f931f1a12244728f730d2e3e02014c05518fa0fa200bc26305ea0bdc00b801b01020a6c0148f0d1e223a647828419106500a600880371a3e1edc3c78775005200bc8d890df112a3ff2017d0992366400402d841b032900a601b8d1f0f6e1dd43d791df1abe424c02589c11f65005e17b82f5046e471468f87b510d2005c01480111e223c3474c8ec31ba23c12014c0171e1a015400b82f705ea08dc8e28d1f0f5e477c2ee8263002200bc2278ec307b63ac47428e991de6042c1dd8063239a56ac014829b1d7257e477c402f80aa142c00b82f705ea08dc8e28d1f0f6e1e3c3d787d70f7217741bd82630022089c7888eb11d0a3a6476185f1021636ec6e3864100860c5c784802f08ca3be41de891d0d5a1eac07c80f10c2a184c1af402f80a2325c191401785ee0bd411b91c51a3e1ec43ae87b70eea1e3c3d791df002200bc02782f505ee005a017c02f089e0bdc17a8237238a347c3db877504c60f6c0198f8f0ab246342029528806700bc22783db00aa0bdc17a8237238a347c2ee82630066015c4c78fb3210a042c1dd840b014a42d202bc7b10eba1ebc8ef833b00223efc83290d919f6357c1dd840b115a42d460e821501be041c052404d8f5e477c015402f85ee0bd411b91c51a3e1edc3c78011005e0134027d1b121be3ff444a91bc809b00bc17b82f5046e471468f87b10eba1edc3ba87af23be005e13180170097426c800803f2369005e00b89c1008300ac849402f80aa0104017403385ee0bd411b91c51a3e1ebc8ef8032808713649f0404185ee0bd411b91c51a3e1edc3ba87af0fae477c2ee80411ffa3e3c8de80f725f6371c48e90c5069e49bc8cb4041883a00cc07b80872a5100ce131802b1e8900be17b82f5046e471468f87af23be098c00890df20ca00ae0a08d5e802f3ecc3dd8ff28023010c02680410102004419d834d068e0b9c131801700fa01ec10e801b005a020411b89f1055a19f40274017809600aca808a650199004611b8043009a010400880810036099c551800104aa00bc1798016805f2c3400d8311005e19342f0810115ba380a008c04300820134067801105ce0d3401580328023010406780430096032404080dd046a0524194804d046e099c1288bc7062200442f0817706ed0106026823700820b941738263069a0d1c8e280811a3e0a6c3d791df00fa08dc4e98d4b1abe1bca00bcc45002e1162027c0a9010602bc9f940178002005a021c237009e2a0413180810536013417382e5068e179c02192170f5e477c02b80590cae12bc09793f107fe09ec0808de5010901667d68e651abe28ea02bc01506ce0156002808480a70fec042404f810208dc133825115460134160804f025e01541798059046e099c128800100ae091c000800d00a5016611b82670002128a02bcc45096d015611b8081154601341338251009e04bc11b82670002094401c841280a703fc06c8b4d16da291456b891313f20c72027c081009e08dc13380010496094432c90fa809f020411b826704a208dc1338001009e292c76780730229013e0008658809b0b84020c2370077099c000808e807303fc01ac499062500ce04a80970152020c04f9511013500be1cd86b7065a0c1a016c0db013d00860068084802735fc1a6821d000a004c19d84f10b2230ba009c34d05fa004c4148d7f0226220c009802108e2162c132948b01dd00860098d7f04c60d3429a82fd2a0237942a182e5110616542e78021005a16dc224402d84ca4a0407740218b2a13741a6853504ca220c0c48143009e04e2009d54f069a0cec00984f0803b17749d8401180220c4200bc0c3147d004e005808480234dcc183400d811e0016000800504ce0d34020400b800a020414d800107f6099c006800b1e7602ec80590431d51002e006800b0022004c8ac80b31ecd004e0088421001a4ef4000800504ce020414d82f700263ac47798f11239a477c363401380260004002826700220bdc210800d01020a6c1fd85590bba4ef4000921715d21ebc8ef80f71abe3d12009c001000a099c17b85dd001a0fec7868f8f2066425a008c00d277a000400282670016020414d83fb1502004400e8017002645f47c78fa901562da200ec0810536002c00680110002001413383fb1dd60bdc78889e105ea3a62009c0810536005c6af801323be3db43d482f71f25005e000907f05ea3ecc4f082f72135004e040829b01ee374a008d1591dba00b47b3400d80020014005808105360fec00d8a810022004c8ac8edd226a41d40068d5e80270fec000808105360014005801b0022099c192844f00263ea483f4013800a006c000826705ea010c1fd80810536002c0088a81002645f47fe89e105ee46f2009c325089e003c7d48eea801f020414d800e80232a04133902d0176402c81a8ea9064a357c227876a801b00e41cf400b800a00041fd837b04ce002c00d800d202e3bac0ef837b1d523a644f08fa91e22) (ReplayFast.packedGroup 5 0x1142ef80031d32001c78284d11c260f42003c015000e015474c8019089e003c001834d1e1a0304237844f046e2bcc22e840f01263c2467784c51c0635c477e400780aa005474c800f058e1edc40880031e22005c00340158006005400c800f0006006c17a8013089e28c406589548037015400e8029001e1d8c1318019089e0d3400d846f1c0600ac7fe84c509ae11448d291b72456465a015c00f0ec60064228845d131e422c84a8fb324561314846401b84c60064001801a80531044007401d80aa098c00c844f000600441858325003735644c796108033003c16387b7102236044279331001f000c775826320fe45f401b82371502003a00bc003069a00441858325089e50346c0899d14760fec0368536800f03049a94003802208dc1318017000600640038edd00360bf40ef808d0bba405c6b9823d0f5e1f0c0088ec31df2526c75c401b9dba3c3400d80110bb23b0c7828f09190a015c74c4007800606dc00b80110006006400391590036098c84b91b1236e3ff402d81670346133402984c680334fec23591d10615001e00181b704c6005c001801b1b361edc3ba80070f1e1ebc8ef8019083e00740b381370e52425200ec02b1f65006613180030036366c3d791df0081001e7e99075007e4542001c0031e1a08dc00b80031a96098c1a6833b0022575c3da88690ff24ef47588e851d86001c09382fd1e2200640098f05083240aa00ccf110c823b747848711034a00941c98391167603b41a7817109d5001e00880031d863a141318eb1277a08dc00b8d4b2bae1ec43ae87b70f1e176476e830b1d32067c0858db11a3a0064784801d2b1a0fec4228527000e3c1200ec44f08ca1ab477c401980063a1400b8e99046e352c54f4003802e098c0088237006e00644e9915904761edc3c7878121be3e3c84b805b000646c40148ffd05fa177447540039f1e456400e801306163ff4003819f01ee113c001401d9f1e45648db81a508c203dc001401984c6366c3db87b10eea1d7400c801d05fa013c021802f869a00b200ec0191b361edc3ba8263069a007401680428053059c4a940198032113c6cd87b10eba1ed443487b70eea1ebc3ac801704c600441ed80290616004c2ac8033005d00a622780068033366c3d8875d0f6e1e043ba801704c6006401482fd009e016414885d900a100a600c8d9b0f6e1dd400b8263003a366c3db87810eea1764025401d9f123d1401f8f248033007400b826300aa004c00c80291f6603dc6539264805301346cd40198022005c18582370032108405c401d802e098c00e802880b341d48ad87bb22a1015e2668cfe8053366c3d8875d0f6e))) (q (ReplayFast.packedGroup 3 0x10849378af9004a01242388d748003000c1338001016e007c09480170071004e121825f02aa004c1228011004624ac19b8015008e007200fc01f010100260048080804f00c4040402594ca0202011c3ff0101007601380808037490c0404019a54e020200bcbd50101005613e8080802703a40404011a7460202007c02d22350036006800f000e0c04361808104be0ba4122803d05d20c0417f83a91a45003e003803a8007000c81240078042000c132802f20a5000e11b803b001e0b1c3da8869002a000c17a82fd1dba3c4400380131e0a207c78640079e2200447618f09004600940ce4003802a003c16387b71022) (q (ReplayFast.packedGroup 2 0x6c3ec4003823e000604280031d9e00040068c8b00421b0c88d9263060a30fc04790ef150630345de4003800202140068c8b0006002c00486c324c63034182826117de2a0a001c00104be03fc00186c3012200d2001c0ff0002021400680350486097c645801f002205540138013132e249400c809112f2) (ReplayFast.packedGroup 0 0x38003010a00240008005001d0026000800300fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35697 : (runProg 6 (evenMask 217) (s35697,get4 s35697 0) p35697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h54 h68 h76 h84 h86 h88 h90 h96 h103 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R (R Z7172 u54 54) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R Z4869 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1822,(R (R Z5625 u103 103) u106 106),Z1822,Z1822⟩,⟨Z2652,Z6492,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z3863,Z7361,(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R Z5000 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z2034 40),Z5759,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3025 63),(R Z6726 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4282 u86 86) u103 103),Z7656,(R u88 Z393 88)⟩,⟨(R u90 Z1332 90),Z5136,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2230,(R Z5962 u68 68),Z2230,Z2230⟩,⟨Z3215,(R Z6874 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4740 u76 76) u96 96),(R (R Z7768 u54 54) u118 118),(R u79 Z646 79)⟩,⟨Z1504,(R (R Z5375 u86 86) u106 106),Z1504,Z1504⟩,⟨(R u48 Z2364 48),Z6156,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,(R (R Z7025 u54 54) u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,Z7232,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4895,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1846,(R Z5660 u96 96),Z1846,Z1846⟩,⟨(R Z2750 u118 118),Z6570,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z247,Z3903,(R (R Z7421 u54 54) u118 118),Z247⟩,⟨(R Z1150 u24 24),(R Z5018 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2107,Z5782,Z2107,Z2107⟩,⟨Z3085,(R Z6752 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),Z4422,(R (R Z7683 u54 54) u118 118),(R u65 Z450 65)⟩,⟨Z1364,Z5156,Z1364,Z1364⟩,⟨(R u48 Z2254 48),(R Z6012 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3251 127),Z6896,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,Z4765,(R Z7837 u116 116),Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5398 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6222 u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3456,Z7047,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,Z7267,(R u1 Z43 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4940 u76 76) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1906,Z5705,Z1906,Z1906⟩,⟨(R u49 Z2921 49),Z6628,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,(R Z4050 u76 76),Z7482,Z284⟩,⟨Z1235,(R (R Z5037 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2143,Z5808,Z2143,Z2143⟩,⟨Z3120,(R (R Z6815 u68 68) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u90 Z502 90),(R Z4518 u96 96),Z7704,(R u90 Z502 90)⟩,⟨Z1404,Z5186,Z1404,Z1404⟩,⟨Z2302,Z6054,Z2302,Z2302⟩,⟨(R u63 Z3268 63),Z6927,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,(R Z4805 u103 103),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5455 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6318,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,Z7107,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R (R Z7305 u54 54) u118 118),(R u1 Z103 1)⟩,⟨(R u84 Z998 84),(R Z4964 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1939 40),(R (R Z5727 u96 96) u103 103),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2982,(R (R Z6696 u54 54) u118 118),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z328 79),Z4142,(R (R Z7632 u54 54) u118 118),(R u79 Z328 79)⟩,⟨(R u90 Z1315 90),(R Z5083 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2160,(R Z5844 u106 106),Z2160,Z2160⟩,⟨(R u127 Z3163 127),(R Z6839 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z573,(R (R Z4622 u103 103) u106 106),(R (R Z7739 u54 54) u118 118),Z573⟩,⟨Z1478,(R Z5354 u86 86),Z1478,Z1478⟩,⟨Z2344,Z6100,Z2344,Z2344⟩,⟨Z3323,Z6987,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),(R Z4849 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1762 u106 106),Z5596,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2575 113),Z6448,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,Z7136,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7183,(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4874,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1827,(R Z5633 u106 106),Z1827,Z1827⟩,⟨(R Z2671 u20 20),(R (R Z6528 u54 54) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,Z7372,(R u1 Z213 1)⟩,⟨Z1075,(R (R (R Z5004 u76 76) u96 96) u103 103),Z1075,Z1075⟩,⟨(R u40 Z2040 40),(R Z5765 u103 103),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3050 127),(R Z6731 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4302 u86 86),Z7663,(R u1 Z411 1)⟩,⟨(R u90 Z1336 90),(R (R Z5140 u96 96) u103 103),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2241,(R Z5978 u68 68),Z2241,Z2241⟩,⟨(R Z3224 u118 118),(R (R (R Z6879 u54 54) u68 68) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4744 u76 76) u106 106),(R (R Z7789 u54 54) u118 118),(R u79 Z657 79)⟩,⟨Z1514,(R Z5380 u86 86),Z1514,Z1514⟩,⟨Z2373,Z6166,Z2373,Z2373⟩,⟨Z3412,(R (R Z7029 u54 54) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,Z7240,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4905 u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5664 u103 103),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2826 63),Z6582,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z262,Z3978,(R (R Z7432 u54 54) u118 118),Z262⟩,⟨(R u88 Z1156 88),(R (R Z5022 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2125,(R (R Z5789 u103 103) u106 106),Z2125,Z2125⟩,⟨Z3091,(R (R (R Z6762 u54 54) u68 68) u118 118),Z3091,Z3091⟩⟩,⟨⟨Z460,Z4466,Z7688,Z460⟩,⟨Z1381,Z5162,Z1381,Z1381⟩,⟨(R u48 Z2259 48),(R (R (R Z6022 u54 54) u68 68) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3255 127),Z6901,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z693,(R Z4787 u86 86),(R (R Z7842 u54 54) u118 118),Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5405 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6230,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3463,Z7052,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7279,(R u65 Z67 65)⟩,⟨Z934,(R (R (R Z4944 u76 76) u86 86) u103 103),Z934,Z934⟩,⟨(R Z1920 u103 103),(R (R Z5710 u96 96) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2943 113),(R (R Z6668 u54 54) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4074 u76 76),Z7567,(R Z294 u86 86)⟩,⟨(R Z1257 u26 26),(R Z5044 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2147,(R (R Z5818 u103 103) u106 106),Z2147,Z2147⟩,⟨Z3124,(R Z6824 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z517 15),(R Z4534 u96 96),(R (R Z7721 u54 54) u118 118),(R u15 Z517 15)⟩,⟨(R u90 Z1424 90),(R Z5340 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2318 u47 47),Z6066,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z6944 u54 54) u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z713,Z4826,Z713,Z713⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u113 Z2535 113),(R (R Z6342 u54 54) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3531,(R (R Z7116 u54 54) u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,Z7339,(R u65 Z128 65)⟩,⟨Z1023,(R Z4982 u76 76),Z1023,Z1023⟩,⟨Z1959,(R (R Z5733 u96 96) u106 106),Z1959,Z1959⟩,⟨(R Z2990 u26 26),(R (R (R Z6702 u54 54) u116 116) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4162 u106 106),Z7638,(R u79 Z343 79)⟩,⟨(R u90 Z1319 90),Z5092,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2204,(R Z5851 u106 106),Z2204,Z2204⟩,⟨Z3175,(R (R Z6845 u68 68) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z581,(R Z4646 u103 103),(R Z7756 u116 116),Z581⟩,⟨Z1482,(R Z5361 u86 86),Z1482,Z1482⟩,⟨(R u48 Z2349 48),Z6118,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,Z6995,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z738 15),(R Z4854 u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1788,(R (R Z5601 u96 96) u106 106),Z1788,Z1788⟩,⟨Z2594,Z6460,Z2594,Z2594⟩,⟨Z3585,Z7159,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7191,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z4880 u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1831 40),Z5650,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2712 49),Z6540,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R Z7389 u116 116),(R u65 Z226 65)⟩,⟨Z1093,(R (R Z5009 u76 76) u96 96),Z1093,Z1093⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5769 u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3061 127),(R Z6738 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4322,Z7674,(R u1 Z426 1)⟩,⟨(R u90 Z1340 90),(R Z5146 u96 96),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2245,(R Z5986 u68 68),Z2245,Z2245⟩,⟨(R Z3228 u118 118),(R (R (R Z6883 u54 54) u68 68) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z669,(R Z4750 u76 76),(R Z7809 u116 116),Z669⟩,⟨(R Z1525 u26 26),(R Z5387 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2394,Z6194,Z2394,Z2394⟩,⟨Z3420,(R Z7035 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3703,Z7252,Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4912 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z5679,Z1873,Z1873⟩,⟨(R u127 Z2847 127),Z6600,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z269,(R Z4006 u96 96),(R Z7441 u116 116),Z269⟩,⟨(R u88 Z1162 88),(R Z5027 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2134 u106 106),(R Z5794 u103 103),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3101,(R (R (R Z6777 u54 54) u68 68) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z472,(R Z4482 u103 103),Z7693,Z472⟩,⟨Z1388,(R Z5167 u103 103),Z1388,Z1388⟩,⟨Z2276,Z6030,Z2276,Z2276⟩,⟨(R u127 Z3259 127),Z6906,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,(R (R Z4791 u86 86) u103 103),(R (R (R Z7846 u54 54) u116 116) u118 118),Z697⟩,⟨(R Z1628 u24 24),(R Z5416 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2520 49),Z6264,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3489,(R Z7065 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7284 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R (R Z4949 u76 76) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1925 40),(R Z5715 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2953 113),(R Z6678 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4096 u76 76) u106 106),Z7584,(R Z298 u86 86)⟩,⟨(R u90 Z1264 90),(R Z5054 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2151,(R Z5829 u103 103),Z2151,Z2151⟩,⟨(R u63 Z3138 63),(R Z6829 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4560 u103 103),(R (R Z7725 u54 54) u118 118),(R u15 Z525 15)⟩,⟨Z1452,(R (R Z5344 u86 86) u103 103),Z1452,Z1452⟩,⟨Z2328,Z6078,Z2328,Z2328⟩,⟨(R u127 Z3292 127),Z6971,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z717,(R Z4831 u106 106),Z717,Z717⟩,⟨Z1736,(R Z5488 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2540 113),Z6418,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3540,Z7124,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z146,Z3842,Z7347,Z146⟩,⟨Z1037,(R Z4988 u76 76),Z1037,Z1037⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5744 u96 96),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u90 Z2998 90),(R (R Z6712 u54 54) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u40 Z357 40),Z4186,Z7643,(R u40 Z357 40)⟩,⟨(R u90 Z1323 90),Z5124,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2214 u47 47),Z5882,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3196,(R (R Z6853 u68 68) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z589,(R Z4668 u106 106),(R Z7760 u116 116),Z589⟩,⟨Z1494,(R (R (R Z5365 u86 86) u96 96) u103 103),Z1494,Z1494⟩,⟨Z2354,Z6132,Z2354,Z2354⟩,⟨Z3353,(R Z7006 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z744 79),Z4859,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1801,Z5612,Z1801,Z1801⟩,⟨(R u49 Z2598 49),Z6474,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,Z7163,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z7218,(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4886 u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1835 40),(R Z5654 u96 96),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2739 113),(R (R Z6562 u54 54) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R Z7396 u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5013 u76 76) u103 103),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5776,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3071,(R (R (R Z6746 u54 54) u68 68) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R Z4342 u106 106),(R Z7679 u116 116),(R u65 Z441 65)⟩,⟨Z1356,(R Z5150 u106 106),Z1356,Z1356⟩,⟨(R u48 Z2249 48),(R Z5998 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6888,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z680,Z4759,(R (R Z7817 u54 54) u118 118),Z680⟩,⟨Z1536,(R (R Z5394 u86 86) u103 103),Z1536,Z1536⟩,⟨(R Z2398 u112 112),Z6212,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3439,Z7041,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7257,(R u1 Z39 1)⟩,⟨Z883,(R Z4918 u76 76),Z883,Z883⟩,⟨Z1893,(R Z5687 u106 106),Z1893,Z1893⟩,⟨(R (R Z2881 u24 24) u54 54),Z6616,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z273,(R Z4018 u103 103),(R (R Z7459 u54 54) u118 118),Z273⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5033 u76 76) u103 103),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2139,(R Z5800 u106 106),Z2139,Z2139⟩,⟨Z3113,(R (R (R Z6791 u54 54) u68 68) u118 118),Z3113,Z3113⟩⟩,⟨⟨(R Z483 u26 26),Z4502,Z7697,(R Z483 u26 26)⟩,⟨Z1393,(R Z5175 u106 106),Z1393,Z1393⟩,⟨(R (R Z2293 u76 76) u112 112),Z6040,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3264,(R Z6914 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z705,(R Z4797 u86 86),(R Z7850 u116 116),Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5434,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R (R Z6286 u54 54) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,Z7072,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R Z7291 u116 116),(R u1 Z90 1)⟩,⟨(R u84 Z952 84),(R (R Z4955 u76 76) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,(R Z5722 u96 96),Z1931,Z1931⟩,⟨Z2961,Z6686,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z314 15),(R Z4116 u76 76),(R (R Z7603 u54 54) u118 118),(R u15 Z314 15)⟩,⟨(R u90 Z1271 90),(R Z5078 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2155,(R Z5837 u103 103),Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R Z6835 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4578,(R (R (R Z7730 u54 54) u116 116) u118 118),(R u79 Z555 79)⟩,⟨Z1468,(R Z5350 u86 86),Z1468,Z1468⟩,⟨Z2339,(R Z6090 u116 116),Z2339,Z2339⟩,⟨Z3318,Z6978,Z3318,Z3318⟩⟩,⟨⟨Z721,(R Z4838 u96 96),Z721,Z721⟩,⟨Z1754,Z5588,Z1754,Z1754⟩,⟨(R u49 Z2545 49),(R Z6438 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3555,Z7132,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3854,Z7356,(R Z165 u20 20)⟩,⟨Z1063,(R Z4992 u76 76),Z1063,Z1063⟩,⟨Z1989,(R Z5752 u96 96),Z1989,Z1989⟩,⟨(R u90 Z3009 90),(R Z6718 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4270 u86 86) u96 96),(R Z7649 u116 116),(R u40 Z368 40)⟩,⟨(R u90 Z1328 90),Z5128,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2223,Z5934,Z2223,Z2223⟩,⟨(R Z3203 u54 54),(R (R (R Z6861 u54 54) u68 68) u118 118),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),Z4730,(R (R Z7764 u54 54) u118 118),(R u15 Z621 15)⟩,⟨Z1499,(R (R Z5371 u86 86) u96 96),Z1499,Z1499⟩,⟨(R u48 Z2360 48),Z6146,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3366,(R Z7013 u116 116),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z748 79),Z4865,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1817 u103 103),(R Z5617 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2634 113),(R Z6482 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3602,(R (R Z7168 u54 54) u118 118),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z7177,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4870,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1824 40),(R Z5629 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2658,Z6494,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3864,Z7365,(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R Z5001 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z5761 u103 103) u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z3037 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4286 u86 86) u106 106),(R Z7657 u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1333 90),Z5137,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2236,(R Z5964 u68 68),Z2236,Z2236⟩,⟨Z3216,(R (R Z6875 u68 68) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z647 79),(R Z4741 u76 76),Z7771,(R u79 Z647 79)⟩,⟨Z1508,(R Z5376 u86 86),Z1508,Z1508⟩,⟨Z2366,(R Z6158 u116 116),Z2366,Z2366⟩,⟨Z3380,Z7026,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z7233,(R u65 Z27 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4897,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5661 u96 96),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2806,Z6572,Z2806,Z2806⟩⟩,⟨⟨Z250,(R Z3911 u86 86),Z7423,Z250⟩,⟨(R Z1151 u24 24),(R Z5019 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2108,Z5786,Z2108,Z2108⟩,⟨Z3086,(R Z6754 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R Z4426 u96 96),Z7684,(R u65 Z452 65)⟩,⟨Z1366,(R Z5157 u103 103),Z1366,Z1366⟩,⟨(R u48 Z2255 48),(R Z6014 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3252 127),(R Z6898 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,Z4766,Z7839,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5400 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R (R Z6225 u54 54) u118 118),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3458,Z7048,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R Z7269 u116 116),(R u1 Z44 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1907,Z5706,Z1907,Z1907⟩,⟨(R u49 Z2929 49),Z6656,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z286,(R (R Z4058 u76 76) u86 86),(R (R Z7484 u54 54) u118 118),Z286⟩,⟨Z1247,(R (R Z5039 u76 76) u106 106),Z1247,Z1247⟩,⟨Z2144,Z5810,Z2144,Z2144⟩,⟨(R Z3121 u116 116),(R (R (R Z6816 u54 54) u68 68) u118 118),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4522 u96 96) u103 103),Z7708,(R (R Z507 u76 76) u106 106)⟩,⟨Z1413,Z5190,Z1413,Z1413⟩,⟨Z2303,Z6056,Z2303,Z2303⟩,⟨(R u63 Z3269 63),(R Z6929 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,(R Z4806 u106 106),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5456 u96 96) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6326,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,Z7108,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,Z7322,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4965 u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1942,(R (R Z5729 u96 96) u103 103),Z1942,Z1942⟩,⟨Z2986,Z6698,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),(R Z4146 u96 96),Z7633,(R u79 Z331 79)⟩,⟨(R u90 Z1316 90),(R Z5085 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2162,(R Z5845 u106 106),Z2162,Z2162⟩,⟨(R u127 Z3164 127),(R Z6842 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z577,(R Z4630 u103 103),(R (R Z7746 u54 54) u118 118),Z577⟩,⟨Z1479,(R (R Z5355 u86 86) u103 103),Z1479,Z1479⟩,⟨Z2345,Z6102,Z2345,Z2345⟩,⟨Z3324,Z6988,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),(R Z4850 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1763 u106 106),(R Z5598 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2576 113),Z6452,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3575,(R Z7142 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R (R Z7186 u54 54) u118 118),(R u1 Z10 1)⟩,⟨Z758,(R (R Z4876 u103 103) u106 106),Z758,Z758⟩,⟨Z1828,(R Z5635 u106 106),Z1828,Z1828⟩,⟨(R Z2672 u20 20),Z6530,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z218,Z3874,(R (R Z7375 u54 54) u118 118),Z218⟩,⟨Z1081,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1081,Z1081⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5766 u103 103),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3051 127),(R Z6733 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4306 u86 86),(R Z7664 u116 116),(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),(R (R Z5141 u96 96) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2242,(R Z5980 u68 68),Z2242,Z2242⟩,⟨(R Z3225 u118 118),(R Z6880 u68 68),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4745 u76 76),(R (R Z7792 u54 54) u118 118),(R u79 Z658 79)⟩,⟨Z1515,(R Z5381 u86 86),Z1515,Z1515⟩,⟨Z2382,Z6168,Z2382,Z2382⟩,⟨Z3413,Z7030,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7244,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4908 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5669,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2834 127),Z6584,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z263,(R Z3986 u86 86),Z7434,Z263⟩,⟨(R u88 Z1158 88),(R Z5023 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2130 u106 106),(R Z5790 u103 103),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3094,(R Z6768 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z463,(R Z4470 u96 96),Z7689,Z463⟩,⟨Z1382,Z5164,Z1382,Z1382⟩,⟨(R u48 Z2260 48),(R (R (R Z6024 u54 54) u68 68) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3256 127),Z6902,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,(R (R Z4788 u86 86) u96 96),(R Z7843 u116 116),Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5409 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z6232,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3464,Z7058,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R (R Z7281 u54 54) u118 118),(R u65 Z68 65)⟩,⟨Z935,(R (R (R Z4945 u76 76) u86 86) u106 106),Z935,Z935⟩,⟨Z1922,(R Z5711 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2946 113),Z6670,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z295,(R (R Z4078 u76 76) u96 96),(R (R Z7576 u54 54) u118 118),Z295⟩,⟨(R Z1259 u26 26),(R Z5045 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2148,(R (R Z5820 u103 103) u106 106),Z2148,Z2148⟩,⟨(R u63 Z3127 63),(R Z6825 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4542 u96 96),Z7722,(R u15 Z518 15)⟩,⟨(R u84 Z1429 84),(R (R Z5341 u86 86) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2319 u47 47),Z6068,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3273 63),Z6959,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R Z4827 u96 96),Z714,Z714⟩,⟨Z1733,(R Z5473 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2536 113),(R (R Z6344 u54 54) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3533,Z7117,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R (R Z7341 u54 54) u118 118),(R u65 Z129 65)⟩,⟨Z1025,(R (R Z4983 u76 76) u103 103),Z1025,Z1025⟩,⟨Z1968,(R (R Z5735 u96 96) u106 106),Z1968,Z1968⟩,⟨(R Z2991 u26 26),(R (R (R Z6704 u54 54) u116 116) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z349 u103 103),Z4170,Z7639,(R Z349 u103 103)⟩,⟨(R u90 Z1320 90),(R Z5116 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2210 u47 47),(R Z5852 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3177,(R (R (R Z6846 u54 54) u68 68) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z585,(R Z4652 u106 106),(R (R Z7757 u54 54) u118 118),Z585⟩,⟨Z1490,(R Z5362 u86 86),Z1490,Z1490⟩,⟨(R u48 Z2350 48),Z6120,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z6996,Z3328,Z3328⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4856 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1789,(R Z5605 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2595 49),Z6464,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3586,(R Z7160 u116 116),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7193,(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4881 u103 103),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1832,Z5651,Z1832,Z1832⟩,⟨(R u49 Z2717 49),Z6548,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R (R Z7390 u54 54) u118 118),(R u65 Z227 65)⟩,⟨(R Z1097 u24 24),(R (R Z5010 u76 76) u96 96),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u40 Z2046 40),(R Z5771 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3062 127),(R Z6742 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4326 u96 96),(R (R Z7676 u54 54) u118 118),(R u65 Z434 65)⟩,⟨Z1341,(R Z5147 u96 96),Z1341,Z1341⟩,⟨Z2246,(R Z5990 u68 68),Z2246,Z2246⟩,⟨(R Z3229 u118 118),Z6884,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z671,(R Z4752 u86 86),(R (R Z7810 u54 54) u118 118),Z671⟩,⟨(R Z1526 u26 26),(R Z5388 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6196,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3432,(R (R Z7036 u54 54) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,Z7253,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4913 u76 76) u103 103),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1881,(R (R Z5680 u103 103) u106 106),Z1881,Z1881⟩,⟨(R u127 Z2850 127),Z6606,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z270,(R Z4008 u96 96),(R (R Z7442 u54 54) u118 118),Z270⟩,⟨Z1167,(R Z5028 u76 76),Z1167,Z1167⟩,⟨Z2135,(R Z5796 u106 106),Z2135,Z2135⟩,⟨Z3107,(R Z6782 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R Z480 u26 26),(R Z4486 u106 106),(R Z7694 u116 116),(R Z480 u26 26)⟩,⟨Z1389,(R Z5169 u103 103),Z1389,Z1389⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6032,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3260 127),Z6907,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R (R Z4792 u86 86) u106 106),(R Z7847 u116 116),Z702⟩,⟨Z1629,(R Z5417 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z6272,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R Z7066 u54 54) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3763,(R (R Z7285 u54 54) u118 118),(R Z87 u68 68)⟩,⟨(R u84 Z949 84),(R (R Z4950 u76 76) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z1926 40),(R Z5716 u96 96),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2955 113),(R Z6680 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4098 u76 76),(R (R Z7586 u54 54) u118 118),(R Z299 u86 86)⟩,⟨(R u90 Z1265 90),(R Z5055 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2152,(R Z5831 u103 103),Z2152,Z2152⟩,⟨(R u63 Z3139 63),(R Z6830 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4562 u106 106),(R Z7727 u116 116),(R u15 Z531 15)⟩,⟨Z1455,(R (R Z5345 u86 86) u106 106),Z1455,Z1455⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨(R u127 Z3295 127),Z6972,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z718,Z4835,Z718,Z718⟩,⟨Z1737,(R Z5491 u106 106),Z1737,Z1737⟩,⟨Z2541,Z6420,Z2541,Z2541⟩,⟨Z3542,(R (R Z7126 u54 54) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z159,Z3843,Z7349,Z159⟩,⟨Z1045,(R Z4989 u76 76),Z1045,Z1045⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5746 u96 96),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3002,(R Z6713 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u40 Z360 40),(R Z4254 u86 86),Z7646,(R u40 Z360 40)⟩,⟨(R u90 Z1324 90),Z5125,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2217,Z5914,Z2217,Z2217⟩,⟨(R Z3199 u54 54),(R (R (R Z6854 u54 54) u68 68) u118 118),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z590,(R Z4670 u106 106),(R (R Z7761 u54 54) u118 118),Z590⟩,⟨Z1495,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1495,Z1495⟩,⟨Z2355,Z6136,Z2355,Z2355⟩,⟨Z3355,(R (R Z7007 u54 54) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R Z4860 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u103 103),Z5614,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2610 49),Z6476,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R (R Z7165 u54 54) u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R (R Z7225 u54 54) u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z4887 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1836 40),(R (R Z5655 u96 96) u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2743 113),(R (R Z6564 u54 54) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3883,(R (R Z7397 u54 54) u118 118),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5014 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨Z3073,(R Z6747 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R (R Z7680 u54 54) u118 118),(R u65 Z446 65)⟩,⟨Z1361,Z5152,Z1361,Z1361⟩,⟨Z2251,(R Z6000 u68 68),Z2251,Z2251⟩,⟨(R u127 Z3248 127),Z6889,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z683,(R Z4760 u103 103),Z7833,Z683⟩,⟨(R u90 Z1545 90),(R (R Z5395 u86 86) u103 103),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6214,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3452,Z7042,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7260,(R u1 Z40 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4919 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1894,(R Z5690 u106 106),Z1894,Z1894⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z6622 u54 54) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z275,Z4030,(R (R Z7466 u54 54) u118 118),Z275⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5034 u76 76) u103 103),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2140,(R Z5801 u106 106),Z2140,Z2140⟩,⟨Z3116,(R Z6807 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R Z484 u26 26),Z4506,Z7701,(R Z484 u26 26)⟩,⟨Z1394,(R Z5176 u106 106),Z1394,Z1394⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6042,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z6915 u54 54) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,(R Z4798 u86 86),(R (R Z7851 u54 54) u118 118),Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5441,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),(R (R Z6288 u54 54) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,(R (R Z7080 u54 54) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R (R Z7292 u54 54) u118 118),(R u1 Z91 1)⟩,⟨(R u84 Z953 84),(R Z4956 u76 76),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1933,(R Z5723 u96 96),Z1933,Z1933⟩,⟨Z2965,Z6688,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),(R Z4118 u76 76),(R (R Z7621 u54 54) u118 118),(R u15 Z315 15)⟩,⟨Z1274,(R Z5079 u86 86),Z1274,Z1274⟩,⟨Z2156,(R Z5838 u106 106),Z2156,Z2156⟩,⟨(R u127 Z3153 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4580,(R (R Z7732 u54 54) u118 118),(R u79 Z556 79)⟩,⟨Z1469,(R Z5351 u86 86),Z1469,Z1469⟩,⟨Z2340,(R (R Z6094 u54 54) u118 118),Z2340,Z2340⟩,⟨Z3319,(R Z6979 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z722,Z4839,Z722,Z722⟩,⟨(R Z1759 u106 106),Z5589,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2549 49),(R (R Z6442 u54 54) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,Z7133,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3858,Z7357,(R Z166 u20 20)⟩,⟨Z1064,(R (R Z4994 u76 76) u103 103),Z1064,Z1064⟩,⟨(R Z2003 u47 47),(R Z5753 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z3012 u106 106),(R Z6719 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4274 u86 86),(R (R Z7650 u54 54) u118 118),(R u40 Z371 40)⟩,⟨(R u90 Z1329 90),Z5129,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2224,(R Z5954 u68 68),Z2224,Z2224⟩,⟨Z3209,(R Z6870 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),(R Z4733 u76 76),Z7765,(R u15 Z622 15)⟩,⟨Z1500,(R (R Z5372 u86 86) u96 96),Z1500,Z1500⟩,⟨(R u48 Z2361 48),Z6148,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,(R (R Z7014 u54 54) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),Z4866,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z5622,Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R (R Z6486 u54 54) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,Z7169,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7180,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z4871,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1825 40),(R Z5630 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2669 u20 20),Z6516,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R (R Z7368 u54 54) u118 118),(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),(R (R Z5002 u76 76) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5762 u103 103),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3045 127),(R (R (R Z6729 u54 54) u68 68) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R Z4290 u86 86),(R (R Z7658 u54 54) u118 118),Z406⟩,⟨(R u90 Z1334 90),(R Z5138 u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2238,(R Z5968 u68 68),Z2238,Z2238⟩,⟨Z3219,(R (R (R Z6876 u54 54) u68 68) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z648 79),(R Z4742 u76 76),(R (R Z7774 u54 54) u118 118),(R u79 Z648 79)⟩,⟨Z1509,(R Z5377 u86 86),Z1509,Z1509⟩,⟨Z2367,(R (R Z6162 u54 54) u118 118),Z2367,Z2367⟩,⟨Z3395,Z7027,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R (R Z7236 u54 54) u118 118),(R u65 Z28 65)⟩,⟨Z811,Z4901,Z811,Z811⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5662 u96 96),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z2815 63),Z6578,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z251,Z3971,Z7424,Z251⟩,⟨(R Z1153 u24 24),(R Z5020 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,Z5787,Z2121,Z2121⟩,⟨Z3087,(R Z6755 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z455,Z4432,(R (R (R Z7685 u54 54) u116 116) u118 118),Z455⟩,⟨Z1370,(R Z5158 u106 106),Z1370,Z1370⟩,⟨Z2257,(R Z6016 u68 68),Z2257,Z2257⟩,⟨(R u127 Z3253 127),(R (R Z6899 u54 54) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,Z4767,(R (R (R Z7840 u54 54) u116 116) u118 118),Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5401 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6226 u54 54) u118 118),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3460,Z7049,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R (R Z7270 u54 54) u118 118),(R u1 Z45 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z4942 u76 76) u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z1918 u103 103),(R Z5708 u96 96),(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u49 Z2932 49),Z6660,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z288,(R (R Z4060 u76 76) u86 86),(R (R (R Z7486 u54 54) u116 116) u118 118),Z288⟩,⟨Z1248,(R (R Z5040 u76 76) u106 106),Z1248,Z1248⟩,⟨Z2145,Z5814,Z2145,Z2145⟩,⟨(R Z3122 u116 116),(R Z6818 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z512,(R (R Z4524 u96 96) u103 103),(R (R Z7710 u54 54) u118 118),Z512⟩,⟨(R (R Z1418 u20 20) u26 26),Z5191,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2304,Z6062,Z2304,Z2304⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z6930 u54 54) u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z711,Z4808,Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5457 u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6334,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3527,Z7112,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R (R Z7330 u54 54) u118 118),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4979 u76 76),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1955,(R (R Z5730 u96 96) u103 103),Z1955,Z1955⟩,⟨(R Z2987 u26 26),Z6700,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4150,Z7634,(R u79 Z334 79)⟩,⟨(R u90 Z1317 90),(R Z5086 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,(R Z5846 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z6843 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,(R Z4638 u103 103),Z7754,Z579⟩,⟨Z1480,(R (R Z5356 u86 86) u106 106),Z1480,Z1480⟩,⟨Z2347,Z6108,Z2347,Z2347⟩,⟨Z3325,(R Z6989 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4851 u96 96) u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5599 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2577 113),Z6454,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3578,(R (R Z7143 u54 54) u118 118),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z7187,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4877 u103 103),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1829 40),(R Z5636 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2673 u20 20),Z6532,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R (R Z7386 u54 54) u118 118),(R u65 Z221 65)⟩,⟨Z1082,(R (R Z5006 u76 76) u96 96),Z1082,Z1082⟩,⟨(R u40 Z2042 40),(R Z5767 u103 103),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u127 Z3056 127),(R Z6736 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4308 u86 86),(R (R Z7665 u54 54) u118 118),(R u1 Z415 1)⟩,⟨(R u90 Z1338 90),(R Z5143 u96 96),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u48 Z2243 48),(R Z5982 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3226,(R (R (R (R Z6881 u54 54) u68 68) u116 116) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z659 79),(R Z4748 u76 76),(R (R (R Z7794 u54 54) u116 116) u118 118),(R u79 Z659 79)⟩,⟨Z1516,(R (R Z5382 u86 86) u103 103),Z1516,Z1516⟩,⟨Z2383,Z6184,Z2383,Z2383⟩,⟨Z3417,(R (R Z7032 u54 54) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R (R Z7246 u54 54) u118 118),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4910 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5670,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R (R Z6594 u54 54) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z267,Z3990,Z7438,Z267⟩,⟨(R u88 Z1159 88),(R Z5024 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2131 u106 106),(R Z5791 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3096,(R Z6774 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z466,Z4475,Z7691,Z466⟩,⟨Z1383,(R (R Z5165 u103 103) u106 106),Z1383,Z1383⟩,⟨(R u48 Z2261 48),(R Z6026 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3257 127),Z6904,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R Z4789 u86 86),(R (R Z7844 u54 54) u118 118),Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5411 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z6248,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,Z7062,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7282,(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R (R Z4946 u76 76) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1923 u103 103),(R Z5712 u96 96),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2947 113),Z6672,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4082 u76 76),Z7578,(R Z296 u86 86)⟩,⟨(R Z1260 u26 26),(R Z5048 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2149,(R (R Z5821 u103 103) u106 106),Z2149,Z2149⟩,⟨(R u63 Z3128 63),(R (R Z6826 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4544 u96 96),Z7723,(R u15 Z519 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5342 u86 86),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2326,Z6070,Z2326,Z2326⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6960,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z715,Z4828,Z715,Z715⟩,⟨Z1734,(R (R Z5481 u103 103) u106 106),Z1734,Z1734⟩,⟨(R u113 Z2537 113),Z6346,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,Z7118,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,Z7343,(R u65 Z130 65)⟩,⟨Z1026,(R (R Z4984 u76 76) u106 106),Z1026,Z1026⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5736 u96 96) u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2992,(R Z6706 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z353,Z4178,(R Z7640 u116 116),Z353⟩,⟨(R u90 Z1321 90),(R Z5120 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2211 u47 47),Z5868,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3183,(R Z6847 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z586,(R Z4654 u106 106),Z7758,Z586⟩,⟨Z1491,(R (R Z5363 u86 86) u96 96),Z1491,Z1491⟩,⟨(R u48 Z2351 48),Z6122,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R (R Z6999 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),(R Z4857 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,(R Z5607 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2596 49),Z6470,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3587,(R (R Z7161 u54 54) u118 118),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R (R Z7200 u54 54) u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4882 u103 103),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1833,Z5652,Z1833,Z1833⟩,⟨(R u49 Z2719 49),Z6552,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R (R Z7393 u54 54) u118 118),(R u65 Z232 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z5011 u76 76) u96 96),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5772 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3063 127),(R Z6743 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4334,Z7677,(R u65 Z437 65)⟩,⟨Z1343,Z5148,Z1343,Z1343⟩,⟨(R u48 Z2247 48),(R Z5992 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3237 63),Z6885,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z677,(R Z4757 u96 96),(R (R Z7813 u54 54) u118 118),Z677⟩,⟨(R u90 Z1532 90),(R Z5389 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6202,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3434,Z7037,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R (R Z7255 u54 54) u118 118),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4914 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5685 u103 103),Z1885,Z1885⟩,⟨(R Z2855 u103 103),Z6608,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z271,Z4012,(R Z7450 u116 116),Z271⟩,⟨Z1168,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1168,Z1168⟩,⟨Z2137,(R Z5797 u106 106),Z2137,Z2137⟩,⟨Z3109,(R Z6783 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z481,Z4490,(R (R Z7695 u54 54) u118 118),Z481⟩,⟨Z1390,(R Z5171 u103 103),Z1390,Z1390⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6034,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3261 127),Z6908,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z703,(R Z4793 u86 86),(R (R Z7848 u54 54) u118 118),Z703⟩,⟨(R Z1630 u24 24),(R Z5432 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2525 113),Z6276,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,Z7067,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R (R Z7288 u54 54) u118 118),Z88⟩,⟨(R u84 Z950 84),(R (R Z4951 u76 76) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1928 40),(R (R Z5717 u96 96) u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2956 113),(R (R Z6682 u54 54) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R Z4100 u76 76),(R Z7594 u116 116),Z300⟩,⟨(R u90 Z1267 90),(R Z5056 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2153,(R Z5835 u103 103),Z2153,Z2153⟩,⟨(R u63 Z3140 63),(R Z6833 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4564 u106 106),(R (R Z7728 u54 54) u118 118),(R u79 Z550 79)⟩,⟨Z1464,(R Z5346 u86 86),Z1464,Z1464⟩,⟨Z2330,Z6084,Z2330,Z2330⟩,⟨(R (R Z3316 u96 96) u112 112),Z6976,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z719,Z4836,Z719,Z719⟩,⟨Z1750,Z5506,Z1750,Z1750⟩,⟨(R u49 Z2543 49),Z6434,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3543,Z7127,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3847,(R (R Z7351 u54 54) u118 118),(R Z162 u20 20)⟩,⟨Z1046,(R Z4990 u76 76),Z1046,Z1046⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5750 u96 96),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u90 Z3004 90),(R Z6714 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z364,(R Z4262 u86 86),Z7647,Z364⟩,⟨(R u90 Z1326 90),Z5126,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2218,Z5922,Z2218,Z2218⟩,⟨Z3200,(R Z6857 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z591,Z4698,Z7762,Z591⟩,⟨Z1496,(R (R Z5367 u86 86) u96 96),Z1496,Z1496⟩,⟨Z2358,Z6138,Z2358,Z2358⟩,⟨Z3357,Z7008,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),(R Z4861 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u103 103),Z5615,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2632 113),Z6478,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3594,Z7166,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7227,(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4888 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1837 40),(R (R Z5656 u96 96) u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2744 113),Z6566,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,Z7412,(R u65 Z239 65)⟩,⟨Z1141,(R Z5015 u76 76),Z1141,Z1141⟩,⟨Z2084,Z5780,Z2084,Z2084⟩,⟨Z3080,(R Z6748 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z447 65),Z4358,Z7681,(R u65 Z447 65)⟩,⟨Z1362,Z5154,Z1362,Z1362⟩,⟨Z2252,(R Z6006 u68 68),Z2252,Z2252⟩,⟨(R u127 Z3249 127),Z6891,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z686,(R Z4761 u106 106),(R (R Z7835 u54 54) u118 118),Z686⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5396 u86 86) u103 103),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6216,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3454,Z7043,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R (R Z7263 u54 54) u118 118),(R u1 Z41 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4920 u76 76),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1896,(R Z5691 u106 106),Z1896,Z1896⟩,⟨Z2912,(R (R Z6624 u54 54) u118 118),Z2912,Z2912⟩⟩,⟨⟨Z277,Z4038,(R Z7480 u116 116),Z277⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5035 u76 76) u103 103),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2141,Z5804,Z2141,Z2141⟩,⟨(R Z3118 u116 116),(R Z6808 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z485 u26 26),Z4510,(R Z7702 u116 116),(R Z485 u26 26)⟩,⟨Z1400,(R Z5177 u106 106),Z1400,Z1400⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨(R u63 Z3266 63),Z6921,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z707,(R Z4802 u96 96),(R (R (R Z7852 u54 54) u116 116) u118 118),Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6292,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3500,(R Z7104 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,Z7296,(R u1 Z92 1)⟩,⟨Z969,(R (R Z4958 u76 76) u103 103),Z969,Z969⟩,⟨(R u40 Z1935 40),(R Z5724 u96 96),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2977,(R Z6690 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z317 15),(R Z4126 u86 86),(R (R Z7625 u54 54) u118 118),(R u15 Z317 15)⟩,⟨Z1280,(R (R Z5080 u86 86) u103 103),Z1280,Z1280⟩,⟨Z2157,(R Z5840 u106 106),Z2157,Z2157⟩,⟨(R u127 Z3154 127),(R (R (R Z6837 u54 54) u68 68) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4584,Z7736,(R u79 Z557 79)⟩,⟨Z1470,(R (R Z5352 u86 86) u96 96),Z1470,Z1470⟩,⟨Z2342,(R (R Z6096 u54 54) u118 118),Z2342,Z2342⟩,⟨Z3320,(R (R Z6980 u54 54) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z723,Z4847,Z723,Z723⟩,⟨(R Z1760 u106 106),(R Z5591 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2550 49),(R (R Z6444 u54 54) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3560,(R Z7134 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3860,(R Z7359 u116 116),(R Z167 u20 20)⟩,⟨Z1065,(R (R Z4995 u76 76) u106 106),Z1065,Z1065⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5754 u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z3018,(R Z6720 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z374 u24 24),(R Z4276 u86 86),Z7651,(R Z374 u24 24)⟩,⟨(R u90 Z1330 90),(R Z5130 u103 103),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2225,(R Z5958 u68 68),Z2225,Z2225⟩,⟨Z3210,(R (R (R Z6872 u54 54) u68 68) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4735 u76 76) u86 86),(R (R (R Z7766 u54 54) u116 116) u118 118),(R u15 Z634 15)⟩,⟨Z1502,(R Z5373 u86 86),Z1502,Z1502⟩,⟨(R u48 Z2362 48),Z6152,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3373,Z7015,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z750 79),Z4867,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1819 40),Z5623,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2636 113),(R (R Z6488 u54 54) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R (R (R Z7170 u54 54) u116 116) u118 118),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,Z7182,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4873,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1826,(R Z5631 u103 103),Z1826,Z1826⟩,⟨(R Z2670 u20 20),(R (R Z6526 u54 54) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3868,Z7369,(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),(R (R Z5003 u76 76) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5763 u103 103),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3049 127),(R Z6730 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4294 u86 86),Z7662,(R u1 Z408 1)⟩,⟨(R u90 Z1335 90),(R Z5139 u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2240,(R Z5970 u68 68),Z2240,Z2240⟩,⟨Z3222,(R Z6877 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4743 u76 76) u103 103),(R Z7788 u116 116),(R u79 Z656 79)⟩,⟨Z1510,(R Z5379 u86 86),Z1510,Z1510⟩,⟨Z2368,(R (R Z6164 u54 54) u118 118),Z2368,Z2368⟩,⟨Z3397,(R Z7028 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,Z7239,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4902,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5663,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2820 63),Z6580,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z261,(R Z3974 u76 76),Z7430,Z261⟩,⟨(R Z1154 u24 24),(R (R Z5021 u76 76) u103 103),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,Z5788,Z2122,Z2122⟩,⟨Z3089,(R Z6759 u68 68),Z3089,Z3089⟩⟩,⟨⟨Z459,Z4460,(R (R Z7687 u54 54) u118 118),Z459⟩,⟨Z1375,Z5160,Z1375,Z1375⟩,⟨Z2258,(R (R Z6018 u68 68) u116 116),Z2258,Z2258⟩,⟨(R u127 Z3254 127),Z6900,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R Z4786 u86 86),(R Z7841 u116 116),Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5402 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R (R Z6228 u54 54) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3462,(R (R Z7051 u54 54) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7271,(R u65 Z66 65)⟩,⟨Z917,(R (R Z4943 u76 76) u86 86),Z917,Z917⟩,⟨(R Z1919 u103 103),(R (R Z5709 u96 96) u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u113 Z2940 113),(R (R Z6666 u54 54) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z291,(R Z4062 u76 76),(R (R Z7488 u54 54) u118 118),Z291⟩,⟨(R Z1256 u26 26),(R (R Z5041 u76 76) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2146,(R (R Z5817 u103 103) u106 106),Z2146,Z2146⟩,⟨(R Z3123 u116 116),(R Z6819 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4526 u96 96) u106 106),(R Z7720 u116 116),(R u15 Z513 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5192,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2313,Z6064,Z2313,Z2313⟩,⟨(R u63 Z3271 63),Z6931,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z712,Z4811,Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5462 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6338 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3528,Z7114,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,Z7332,(R u65 Z127 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z4981 u76 76),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1957,(R (R Z5731 u96 96) u103 103),Z1957,Z1957⟩,⟨(R Z2989 u26 26),(R (R (R Z6701 u54 54) u116 116) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4158 u103 103),Z7635,(R u79 Z340 79)⟩,⟨(R u90 Z1318 90),(R Z5087 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2191,(R Z5850 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3166 127),(R Z6844 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z580,(R Z4642 u103 103),Z7755,Z580⟩,⟨Z1481,(R Z5360 u86 86),Z1481,Z1481⟩,⟨Z2348,Z6110,Z2348,Z2348⟩,⟨Z3326,(R (R Z6990 u54 54) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4852 u96 96) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1787,(R (R Z5600 u96 96) u103 103),Z1787,Z1787⟩,⟨(R (R Z2593 u116 116) u118 118),Z6456,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3581,Z7158,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,Z7190,(R u1 Z15 1)⟩,⟨(R u15 Z760 15),(R Z4878 u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1830 40),(R Z5637 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2700,Z6536,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3877,Z7387,(R u65 Z225 65)⟩,⟨Z1084,(R (R Z5007 u76 76) u96 96),Z1084,Z1084⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5768 u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3057 127),(R Z6737 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4310 u86 86),Z7673,(R u1 Z424 1)⟩,⟨(R u90 Z1339 90),(R Z5145 u96 96),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2244,(R Z5984 u68 68),Z2244,Z2244⟩,⟨(R Z3227 u118 118),(R (R Z6882 u68 68) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4749 u76 76),(R (R Z7796 u54 54) u118 118),(R u79 Z660 79)⟩,⟨Z1520,(R (R Z5383 u86 86) u106 106),Z1520,Z1520⟩,⟨Z2384,Z6188,Z2384,Z2384⟩,⟨Z3418,(R (R (R Z7034 u54 54) u116 116) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,Z7251,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4911 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z5671,Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R (R Z6596 u54 54) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z268,Z4002,Z7440,Z268⟩,⟨(R u88 Z1161 88),(R Z5026 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2133 u106 106),(R Z5793 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3100,(R (R Z6776 u68 68) u116 116),Z3100,Z3100⟩⟩,⟨⟨Z470,Z4478,Z7692,Z470⟩,⟨Z1387,(R Z5166 u103 103),Z1387,Z1387⟩,⟨Z2262,(R Z6028 u68 68),Z2262,Z2262⟩,⟨(R u127 Z3258 127),Z6905,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z696,(R Z4790 u86 86),Z7845,Z696⟩,⟨(R Z1627 u24 24),(R Z5415 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),Z6256,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,Z7064,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7283,(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R (R Z4947 u76 76) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1924,(R Z5714 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2952 113),Z6676,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4084 u76 76),Z7582,(R Z297 u86 86)⟩,⟨(R u90 Z1262 90),(R Z5050 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2150,(R (R Z5822 u103 103) u106 106),Z2150,Z2150⟩,⟨(R u63 Z3137 63),(R (R (R Z6827 u54 54) u68 68) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4550 u96 96),(R Z7724 u116 116),(R u15 Z524 15)⟩,⟨Z1447,(R Z5343 u86 86),Z1447,Z1447⟩,⟨Z2327,Z6072,Z2327,Z2327⟩,⟨(R u127 Z3291 127),(R (R Z6969 u54 54) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z716,Z4829,Z716,Z716⟩,⟨Z1735,(R Z5486 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2538 113),Z6412,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3538,Z7123,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3830,Z7344,(R Z139 u68 68)⟩,⟨Z1027,(R Z4986 u76 76),Z1027,Z1027⟩,⟨(R Z1972 u104 104),(R (R Z5737 u96 96) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u90 Z2995 90),(R (R Z6710 u54 54) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z354,Z4182,(R (R Z7641 u54 54) u118 118),Z354⟩,⟨(R u90 Z1322 90),Z5122,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2212 u47 47),Z5872,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3189,(R Z6851 u68 68),Z3189,Z3189⟩⟩,⟨⟨Z588,(R Z4662 u106 106),Z7759,Z588⟩,⟨Z1493,(R (R Z5364 u86 86) u96 96),Z1493,Z1493⟩,⟨(R u48 Z2352 48),Z6130,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,Z7000,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R Z4858 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1800,(R Z5609 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2597 49),Z6472,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,Z7162,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7216,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z4884 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1834,(R Z5653 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2738 113),(R Z6558 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R (R (R Z7395 u54 54) u116 116) u118 118),(R u65 Z233 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5012 u76 76),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5773 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3068,(R Z6744 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),(R Z4338 u103 103),Z7678,(R u65 Z440 65)⟩,⟨Z1355,(R Z5149 u103 103),Z1355,Z1355⟩,⟨(R u48 Z2248 48),(R Z5994 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3238 63),Z6886,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z678,Z4758,(R (R (R Z7815 u54 54) u116 116) u118 118),Z678⟩,⟨(R u90 Z1533 90),(R (R (R Z5390 u86 86) u103 103) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6204,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3437,Z7038,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,Z7256,(R u1 Z38 1)⟩,⟨Z864,(R Z4916 u76 76),Z864,Z864⟩,⟨Z1887,(R Z5686 u103 103),Z1887,Z1887⟩,⟨Z2859,Z6612,Z2859,Z2859⟩⟩,⟨⟨Z272,(R Z4017 u103 103),(R (R Z7451 u54 54) u118 118),Z272⟩,⟨Z1181,(R (R Z5030 u76 76) u103 103),Z1181,Z1181⟩,⟨Z2138,(R Z5799 u106 106),Z2138,Z2138⟩,⟨Z3110,(R (R Z6790 u68 68) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z482 u26 26),Z4494,Z7696,(R Z482 u26 26)⟩,⟨Z1392,(R Z5173 u106 106),Z1392,Z1392⟩,⟨(R (R Z2292 u76 76) u106 106),Z6036,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3263 127),Z6912,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z704,(R Z4796 u86 86),(R (R (R Z7849 u54 54) u116 116) u118 118),Z704⟩,⟨(R Z1631 u24 24),Z5433,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),Z6280,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,Z7071,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R (R (R Z7290 u54 54) u116 116) u118 118),(R u1 Z89 1)⟩,⟨(R u84 Z951 84),(R Z4953 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1929,(R (R Z5718 u96 96) u106 106),Z1929,Z1929⟩,⟨(R u113 Z2958 113),(R (R Z6684 u54 54) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4102 u76 76),(R (R Z7595 u54 54) u118 118),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),(R (R Z5077 u86 86) u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2154,(R Z5836 u103 103),Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R Z6834 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4568,Z7729,(R u79 Z551 79)⟩,⟨Z1465,(R Z5349 u86 86),Z1465,Z1465⟩,⟨Z2338,Z6088,Z2338,Z2338⟩,⟨Z3317,Z6977,Z3317,Z3317⟩⟩,⟨⟨Z720,Z4837,Z720,Z720⟩,⟨Z1751,(R Z5587 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2544 49),Z6436,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,Z7131,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3848,Z7352,(R Z164 u20 20)⟩,⟨Z1048,(R (R Z4991 u76 76) u96 96),Z1048,Z1048⟩,⟨(R u40 Z1978 40),(R Z5751 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u90 Z3006 90),(R Z6715 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4266 u86 86),Z7648,(R u40 Z366 40)⟩,⟨(R u90 Z1327 90),(R Z5127 u96 96),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2219,Z5930,Z2219,Z2219⟩,⟨(R Z3201 u54 54),(R Z6858 u68 68),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z618,Z4702,(R Z7763 u116 116),Z618⟩,⟨Z1497,(R (R Z5370 u86 86) u96 96),Z1497,Z1497⟩,⟨(R u48 Z2359 48),Z6140,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3359,Z7011,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),Z4863,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u103 103),Z5616,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2633 113),Z6480,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7167 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,Z7228,(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4892,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1838,(R Z5658 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2745 113),Z6568,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3886,Z7418,Z244⟩,⟨Z1142,(R Z5016 u76 76),Z1142,Z1142⟩,⟨Z2104,Z5781,Z2104,Z2104⟩,⟨Z3082,(R Z6749 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),Z4366,(R Z7682 u116 116),(R u65 Z449 65)⟩,⟨Z1363,Z5155,Z1363,Z1363⟩,⟨(R u48 Z2253 48),(R Z6008 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3250 127),Z6895,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,Z4763,Z7836,Z688⟩,⟨Z1553,(R (R Z5397 u86 86) u106 106),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6220,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,Z7044,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7264,(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R Z4939 u76 76) u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1905,Z5700,Z1905,Z1905⟩,⟨(R u49 Z2920 49),Z6626,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z282,Z4046,(R (R Z7481 u54 54) u118 118),Z282⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5036 u76 76) u106 106),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2142,Z5805,Z2142,Z2142⟩,⟨(R Z3119 u116 116),(R Z6813 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4514 u96 96),(R (R Z7703 u54 54) u118 118),(R u90 Z491 90)⟩,⟨Z1401,Z5180,Z1401,Z1401⟩,⟨Z2300,Z6052,Z2300,Z2300⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6926,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z708,Z4804,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5454 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6310,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,(R (R Z7105 u54 54) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,Z7302,(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4963 u76 76),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z1937 40),(R (R (R Z5725 u96 96) u103 103) u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2979,(R (R Z6694 u54 54) u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z320 15),Z4130,(R (R (R Z7630 u54 54) u116 116) u118 118),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5081 u86 86) u106 106),Z1287,Z1287⟩,⟨Z2158,(R Z5841 u106 106),Z2158,Z2158⟩,⟨(R u127 Z3162 127),(R Z6838 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4590 u103 103),(R Z7738 u116 116),(R Z562 u76 76)⟩,⟨Z1471,(R Z5353 u86 86),Z1471,Z1471⟩,⟨Z2343,Z6098,Z2343,Z2343⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),Z4848,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1761,Z5595,Z1761,Z1761⟩,⟨(R u49 Z2551 49),Z6446,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,(R (R Z7135 u54 54) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z194,Z3861,(R (R Z7360 u54 54) u118 118),Z194⟩,⟨Z1069,(R Z4999 u76 76),Z1069,Z1069⟩,⟨(R u40 Z2033 40),Z5758,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3024 63),(R Z6721 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4278 u86 86),Z7655,(R u88 Z382 88)⟩,⟨(R u90 Z1331 90),Z5135,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2229,(R Z5960 u68 68),Z2229,Z2229⟩,⟨Z3213,(R Z6873 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z645 79),(R Z4738 u76 76),(R Z7767 u116 116),(R u79 Z645 79)⟩,⟨Z1503,(R (R Z5374 u86 86) u103 103),Z1503,Z1503⟩,⟨(R u48 Z2363 48),Z6154,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,Z7022,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R Z4868 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,Z5624,Z1821,Z1821⟩,⟨(R Z2645 u116 116),Z6490,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3615,(R Z7171 u116 116),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35697 ok35697)
